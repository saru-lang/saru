package verify

import (
	"slices"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/kernel"
)

// candidates are claims about the head of a loop that others ask for. They are in an order that
// depends on where things stand in the function and not on their names, since only the first
// ones are tried.
type candidates struct {
	*ranging
	heads  map[string]string // the name in the program of each value at the head
	before map[string]bool   // the values that were there before the loop
	given  map[string]bool   // those of the function, which no call gave
	ends   []reach
	seen   map[int]bool
	out    []guess
}

func (r *ranging) candidates(changed map[string]bool) *candidates {
	c := &candidates{ranging: r, heads: map[string]string{}, before: map[string]bool{}, given: map[string]bool{}, seen: map[int]bool{}}
	for _, v := range r.start.env {
		for n := range v.Free() {
			c.before[n] = true
		}
	}
	for _, v := range r.entry {
		for n := range v.Free() {
			c.given[n] = true
		}
	}
	for _, n := range r.names {
		v := r.at[n]
		if v == nil {
			continue
		}
		if v.Op == kernel.OpVar {
			c.heads[v.Name] = n
		}
		if v.Sort == kernel.Int { // which the ranges ask
			c.seen[kernel.Le(kernel.Num(0), v).Key()] = true
		}
	}
	for _, says := range r.conds {
		c.seen[says(r.at).Key()] = true
	}
	c.ends = r.reaches(r.loop.Expr, r.at, changed)
	facts := settledBy(r.start.hyps, c.speaks)
	for _, e := range c.ends {
		if end := facts.plainly(e.end); end.Key() != e.end.Key() {
			c.ends = append(c.ends, reach{e.name, e.i, end})
		}
	}
	return c
}

// speaks says that a value has a name that a claim about the head can use.
func (c *candidates) speaks(name string) bool { return c.given[name] || c.heads[name] != "" }

// add takes a claim if it is about what the loop changes and only about what is known there.
func (c *candidates) add(f *kernel.Term) {
	if len(c.out) == mostFollows || howLong(f, mostWritten) > mostWritten {
		return
	}
	f = tidy(f)
	if c.seen[f.Key()] || f.Op == kernel.OpTrue || chooses(f) || howLong(f, mostParts) > mostParts {
		return
	}
	about := false
	for n := range f.Free() {
		if c.heads[n] != "" {
			about = true
		} else if !c.before[n] {
			return
		}
	}
	if !about {
		return
	}
	c.seen[f.Key()] = true
	if f.Op == kernel.OpEq && f.Args[0].Op != kernel.OpApp && f.Args[1].Op == kernel.OpApp {
		f = kernel.Eq(f.Args[1], f.Args[0]) // what a function gives is written out sooner there
	}
	c.out = append(c.out, guess{Kind: follows, At: len(c.conds)})
	c.conds = append(c.conds, func(now env) *kernel.Term {
		m := map[string]*kernel.Term{}
		for v, n := range c.heads {
			m[v] = now[n]
		}
		return f.Subst(m)
	})
}

// goals gives the claims and their parts, those last for which a function had to be written out.
func (c *candidates) goals(asked []question) (out []*kernel.Term) {
	g := c.gen
	enough := g.loops.effort.Left - listingLimit
	var later []*kernel.Term
	for _, q := range asked {
		by := settledBy(q.hyps, c.speaks)
		if !g.loops.brief() {
			by.holds = func(f *kernel.Term) bool { return g.loops.effort.Left > enough && g.holds(q.hyps, f) }
		}
		for _, goal := range truths(by.plainly(q.goal)) {
			if howLong(goal, mostWritten) > mostWritten {
				continue
			}
			parts := equations(goal)
			out = append(append(out, parts...), eachSaid(goal)...)
			if f := g.writtenOut(goal); f != nil && len(parts) == 1 && howLong(f, mostWritten) <= mostWritten { // else its parts say more
				for _, f := range truths(by.plainly(f)) {
					later = append(later, equations(f)...)
				}
			}
			if f := g.stepped(goal); f != nil && howLong(f, mostWritten) <= mostWritten {
				for _, f := range truths(by.plainly(kernel.Reduce(tidy(f)))) {
					out = append(out, equations(f)...)
				}
			}
		}
	}
	return append(out, later...)
}

// ofCounters asks what most numbers in a loop do: they only grow or only get smaller, and stop
// at the end, if the loop begins at all.
func (c *candidates) ofCounters() {
	for _, n := range c.names {
		if from := c.start.env[n]; from != nil && from.Sort == kernel.Int && c.at[n] != nil {
			c.add(kernel.Le(from, c.at[n]))
			c.add(kernel.Le(c.at[n], from))
		}
	}
	for _, e := range c.ends {
		if from := c.start.env[e.name]; from != nil && !c.holds(c.start.hyps, kernel.Le(from, e.end)) {
			c.add(kernel.Or(kernel.Le(e.i, e.end), kernel.Eq(e.i, from)))
		}
	}
}

// of asks for what a claim says of the part that is done, or of the part that is left.
func (c *candidates) of(goal *kernel.Term) {
	add := func(some []*kernel.Term) {
		for _, f := range some {
			c.add(f)
		}
	}
	for _, e := range c.ends {
		add(e.soFar(c.ranging, goal))
		add(e.gathered(c.ranging, c.at, goal))
	}
	for _, n := range c.names {
		from := c.start.env[n]
		if from == nil || from.Sort != kernel.Int || c.at[n] == nil {
			continue
		}
		add(whole(goal, func(a *kernel.Term) *kernel.Term {
			if a.Key() == from.Key() {
				return c.at[n]
			}
			return nil
		}))
	}
	add(c.remains(c.at, c.ends, goal))
	add(sooner(goal, func(t *kernel.Term) bool { return t.Op == kernel.OpVar && c.heads[t.Name] != "" }))
	c.add(goal)
}

// stepped writes out what a claim says of one round more, or gives nil: a function that calls
// itself and is given x + 1 is what it says of x and of that round, and all up to x + 1 are all
// up to x and the last one.
func (g *gen) stepped(f *kernel.Term) *kernel.Term {
	next := func(t *kernel.Term) *kernel.Term { // x, if t is x + 1
		if t.Sort != kernel.Int {
			return nil
		}
		if p := t.Poly(); len(p.Parts) <= 1 && p.Const.IsInt64() && p.Const.Int64() == 1 {
			return kernel.Reduce(kernel.Sub(t, kernel.Num(1)))
		}
		return nil
	}
	changed := false
	var in func(t *kernel.Term) *kernel.Term
	in = func(t *kernel.Term) *kernel.Term {
		if t.Op == kernel.OpApp && slices.ContainsFunc(t.Args, func(a *kernel.Term) bool { return next(a) != nil }) {
			if d := g.env.Defs[t.Name]; d != nil && d.Body != nil && d.Body.Op == kernel.OpIte && howLong(d.Body, mostWritten) <= mostWritten {
				m := map[string]*kernel.Term{}
				for i, p := range d.Params {
					m[p.Name] = t.Args[i]
				}
				for _, way := range d.Body.Args[1:] {
					itself := false
					way.Calls(func(name string) { itself = itself || name == t.Name })
					if itself {
						changed = true
						return kernel.Reduce(way.Subst(m))
					}
				}
			}
			return t
		}
		if t.Op == kernel.OpForall && t.Args[1].Op == kernel.OpOr {
			v := t.Args[0]
			for _, p := range t.Args[1].Args {
				// not v + 1 <= x + 1, or x + 1 <= v
				var most *kernel.Term
				if p.Op == kernel.OpNot && p.Args[0].Op == kernel.OpLe && p.Args[0].Args[0].Free()[v.Name] {
					if by := kernel.Sub(p.Args[0].Args[0], v).Poly(); len(by.Parts) == 0 {
						most = kernel.Sub(p.Args[0].Args[1], kernel.BigNum(by.Const))
					}
				} else if p.Op == kernel.OpLe && p.Args[1].Key() == v.Key() {
					most = kernel.Sub(p.Args[0], kernel.Num(1))
				}
				if most != nil && !most.Free()[v.Name] && next(kernel.Reduce(kernel.Add(most, kernel.Num(1)))) != nil {
					changed = true
					return kernel.Reduce(t.Args[1].Subst(map[string]*kernel.Term{v.Name: kernel.Reduce(most)}))
				}
			}
		}
		args := make([]*kernel.Term, len(t.Args))
		same := true
		for i, a := range t.Args {
			args[i] = in(a)
			same = same && args[i] == a
		}
		if same {
			return t
		}
		return &kernel.Term{Op: t.Op, Sort: t.Sort, Name: t.Name, Num: t.Num, Variant: t.Variant, Index: t.Index, Args: args}
	}
	if out := in(f); changed {
		return out
	}
	return nil
}

// replaces puts one term in the place of another one.
func replaces(t *kernel.Term, by map[int]*kernel.Term) *kernel.Term {
	if to := by[t.Key()]; to != nil {
		return to
	}
	changed := false
	args := make([]*kernel.Term, len(t.Args))
	for i, a := range t.Args {
		args[i] = replaces(a, by)
		changed = changed || args[i] != a
	}
	if !changed {
		return t
	}
	return &kernel.Term{Op: t.Op, Sort: t.Sort, Name: t.Name, Num: t.Num, Variant: t.Variant, Index: t.Index, Args: args}
}

// sooner says a claim about a list to which something is added of the list ahead of that. If it
// is about the place of what is added, the list is as long as that says.
func sooner(goal *kernel.Term, head func(*kernel.Term) bool) (out []*kernel.Term) {
	by := map[int]*kernel.Term{}
	seen := map[int]bool{}
	var in func(t *kernel.Term)
	in = func(t *kernel.Term) {
		if seen[t.Key()] {
			return
		}
		seen[t.Key()] = true
		if t.Op == kernel.OpAt && (t.Args[0].Op == kernel.OpPush || t.Args[0].Op == kernel.OpConcat) && head(t.Args[0].Args[0]) {
			out = append(out, kernel.Eq(kernel.Len(t.Args[0].Args[0]), t.Args[1]))
		}
		if (t.Op == kernel.OpPush || t.Op == kernel.OpConcat) && head(t.Args[0]) {
			by[t.Key()] = t.Args[0]
		}
		for _, a := range t.Args {
			in(a)
		}
	}
	in(goal)
	if len(by) > 0 {
		out = append(out, replaces(goal, by))
	}
	return out
}

// writtenOut writes out the functions in a claim that do not call themselves, so that those show
// that do.
func (g *gen) writtenOut(f *kernel.Term) *kernel.Term {
	changed := false
	var in func(t *kernel.Term, deep int) *kernel.Term
	in = func(t *kernel.Term, deep int) *kernel.Term {
		if deep > 0 && t.Op == kernel.OpApp {
			if d := g.env.Defs[t.Name]; d != nil && d.Body != nil && len(d.Params) == len(t.Args) && howLong(d.Body, mostWritten) <= mostWritten {
				itself := false
				d.Body.Calls(func(name string) { itself = itself || name == t.Name })
				if !itself {
					m := map[string]*kernel.Term{}
					for i, p := range d.Params {
						m[p.Name] = t.Args[i]
					}
					if out := kernel.Reduce(d.Body.Subst(m)); howLong(out, mostWritten) <= mostWritten {
						changed = true
						return in(out, deep-1)
					}
				}
			}
		}
		args := make([]*kernel.Term, len(t.Args))
		same := true
		for i, a := range t.Args {
			args[i] = in(a, deep)
			same = same && args[i] == a
		}
		if same {
			return t
		}
		return remade(t, args)
	}
	if out := in(f, 2); changed {
		return kernel.Reduce(out)
	}
	return nil
}

// chooses says that something is written out with its cases. What has a name is asked by that.
func chooses(t *kernel.Term) bool {
	return t.Op == kernel.OpIte || slices.ContainsFunc(t.Args, chooses)
}

// eachSaid gives what a claim says of each element of something, wherever that stands in it.
func eachSaid(f *kernel.Term) (out []*kernel.Term) {
	seen := map[*kernel.Term]bool{}
	var in func(t *kernel.Term)
	in = func(t *kernel.Term) {
		for _, a := range t.Args {
			if seen[a] {
				continue
			}
			if seen[a] = true; a.Op == kernel.OpForall {
				out = append(out, a)
			} else {
				in(a)
			}
		}
	}
	in(f)
	return out
}

// trite says that a claim is of no use at the head of a loop: it holds anyway, or only says that
// a number fits in memory, for which there are ranges.
func (g *gen) trite(f *kernel.Term) bool {
	if f.Op == kernel.OpLe {
		if n := kernel.Constant(f.Args[0]); n != nil && n.BitLen() > 62 {
			return true
		}
		if n := kernel.Constant(f.Args[1]); n != nil && n.BitLen() > 62 {
			return true
		}
	}
	return g.holds(nil, f)
}

// reach is a variable that counts up to an end.
type reach struct {
	name   string
	i, end *kernel.Term
}

func (r *ranging) reaches(e *core.Expr, at env, changed map[string]bool) (out []reach) {
	switch e.Kind {
	case core.And:
		return append(r.reaches(e.Args[0], at, changed), r.reaches(e.Args[1], at, changed)...)
	case core.Lt, core.Ne:
		if v := e.Args[0]; v.Kind == core.Var && changed[v.Name] {
			out = append(out, reach{v.Name, at[v.Name], r.meaning(e.Args[1], at)})
		}
	}
	return out
}

// soFar says a claim about the end of the part that is done.
func (e reach) soFar(r *ranging, goal *kernel.Term) (out []*kernel.Term) {
	by := map[int]*kernel.Term{e.end.Key(): e.i}
	all, from := e.end, r.start.env[e.name]
	out = append(out, e.places(goal, from)...)
	if f := onlyEnds(goal, e.end, e.i); f != goal {
		out = append(out, f)
	}
	if all.Op == kernel.OpLen { // all of the list becomes its beginning
		by[all.Args[0].Key()] = kernel.Slice(all.Args[0], kernel.Num(0), e.i)
		if f := replaces(goal, by); f != goal {
			out = append(out, f)
		}
	}
	if all.Op == kernel.OpLen {
		out = append(out, whole(goal, func(a *kernel.Term) *kernel.Term {
			if a.Key() == all.Args[0].Key() {
				return kernel.Slice(a, e.i, all)
			}
			return nil
		})...)
	}
	return out
}

// whole says that what is done and what is left is the whole. rest gives what is left of
// something that a function is given.
func whole(goal *kernel.Term, rest func(*kernel.Term) *kernel.Term) (out []*kernel.Term) {
	if goal.Op != kernel.OpEq {
		return nil
	}
	for k, w := range goal.Args {
		v := goal.Args[1-k]
		if w.Op != kernel.OpApp {
			continue
		}
		for i, a := range w.Args {
			left := rest(a)
			if left == nil {
				continue
			}
			args := slices.Clone(w.Args)
			args[i] = left
			part := kernel.App(w.Name, w.Sort, args...)
			switch {
			case v.Op == kernel.OpCon && len(v.Args) == 1 && v.Args[0].Sort.Elem() != "": // Some or Ok of what is done
				is := kernel.Eq(kernel.Tag(part), kernel.Num(int64(v.Variant)))
				all := kernel.Concat(v.Args[0], kernel.Field(part, v.Variant, 0, v.Args[0].Sort))
				out = append(out, kernel.Or(kernel.Not(is), kernel.Eq(w, kernel.Con(v.Sort, v.Variant, all))), kernel.Or(is, kernel.Eq(w, part)))
			case v.Sort == kernel.Int:
				out = append(out, kernel.Eq(kernel.Add(v, part), w))
			case v.Sort.Elem() != "":
				out = append(out, kernel.Eq(kernel.Concat(v, part), w))
			}
		}
	}
	return out
}

// gathered says that a variable has what a function gives for the part that is done, or what it
// gives if there is a result.
func (e reach) gathered(r *ranging, at env, goal *kernel.Term) (out []*kernel.Term) {
	from := r.start.env[e.name]
	seen := map[int]bool{}
	var in func(t *kernel.Term)
	in = func(t *kernel.Term) {
		if seen[t.Key()] || t.Op == kernel.OpForall {
			return
		}
		seen[t.Key()] = true
		if t.Op == kernel.OpApp {
			if part := e.counted(t, from); part != t {
				for _, n := range r.names {
					v := at[n]
					if v == nil || n == e.name {
						continue
					}
					if v.Sort == t.Sort {
						out = append(out, same(v, part))
					} else if d := r.gen.env.Data[t.Sort]; d != nil {
						for k, w := range d.Variants {
							if len(w.Fields) == 1 && w.Fields[0] == v.Sort {
								out = append(out, kernel.Eq(kernel.Con(t.Sort, k, v), part))
							}
						}
					}
				}
			}
		}
		for _, a := range t.Args {
			in(a)
		}
	}
	in(goal)
	return out
}

// counted puts the counter in the place of the end, and of how many rounds there are, also
// where a claim has one more or less than that.
func (e reach) counted(t, from *kernel.Term) *kernel.Term {
	f, _ := e.counts(t, from, func(_ int, by *kernel.Term) *kernel.Term { return by })
	return f
}

// counts puts the counter in those places of the end that choose gives a term for. It is asked
// with the number of the place and with what stands there if all of them change.
func (e reach) counts(t, from *kernel.Term, choose func(int, *kernel.Term) *kernel.Term) (*kernel.Term, int) {
	n := 0
	is := func(t *kernel.Term) *kernel.Term {
		if end := kernel.Constant(e.end); end != nil {
			if t.Op == kernel.OpNum && end.BitLen() > 1 && t.Num.Cmp(end) == 0 {
				return e.i
			}
		} else if by := kernel.Sub(t, e.end).Poly(); t.Op != kernel.OpNum && len(by.Parts) == 0 {
			if by.Const.Sign() == 0 {
				return e.i
			}
			return kernel.Add(e.i, kernel.BigNum(by.Const))
		}
		if from != nil && t.Op != kernel.OpNum && kernel.Constant(from) == nil {
			if by := kernel.Sub(t, kernel.Sub(e.end, from)).Poly(); len(by.Parts) == 0 && by.Const.Sign() == 0 {
				return kernel.Sub(e.i, from)
			}
		}
		return nil
	}
	var in func(t *kernel.Term) *kernel.Term
	in = func(t *kernel.Term) *kernel.Term {
		if t.Sort == kernel.Int {
			if by := is(t); by != nil {
				n++
				if by = choose(n-1, by); by != nil {
					return by
				}
				return t
			}
		}
		if len(t.Args) == 0 {
			return t
		}
		if t.Op == kernel.OpForall {
			if body := in(t.Args[1]); body != t.Args[1] {
				return kernel.Forall(t.Args[0], body)
			}
			return t
		}
		args := make([]*kernel.Term, len(t.Args))
		changed := false
		for k, a := range t.Args {
			args[k] = in(a)
			changed = changed || args[k] != a
		}
		if !changed {
			return t
		}
		return remade(t, args)
	}
	return in(t), n
}

// mostPlaces is in how many places of a claim the end may stand if each is looked at alone.
const mostPlaces = 4

// places says a claim with the counter in all places of the end, without what stands beside it
// there, and in one place alone.
func (e reach) places(goal, from *kernel.Term) (out []*kernel.Term) {
	all, n := e.counts(goal, from, func(_ int, by *kernel.Term) *kernel.Term { return by })
	if n == 0 {
		return nil
	}
	out = append(out, all)
	if f, _ := e.counts(goal, from, func(int, *kernel.Term) *kernel.Term { return e.i }); f.Key() != all.Key() {
		out = append(out, f)
	}
	if n > 1 && n <= mostPlaces {
		for k := range n {
			f, _ := e.counts(goal, from, func(place int, by *kernel.Term) *kernel.Term {
				if place == k {
					return by
				}
				return nil
			})
			out = append(out, f)
		}
	}
	return out
}

// onlyEnds puts i in the place of an end only where that limits what a claim about each goes over.
func onlyEnds(t, end, i *kernel.Term) *kernel.Term {
	if t.Op == kernel.OpForall && t.Args[1].Op == kernel.OpOr {
		body := t.Args[1]
		parts := slices.Clone(body.Args)
		changed := false
		for k, p := range parts {
			if p.Op == kernel.OpNot {
				if f := replaces(p, map[int]*kernel.Term{end.Key(): i}); f != p && p.Args[0].Op == kernel.OpLe {
					parts[k], changed = f, true
				}
			} else if f := replaces(p, map[int]*kernel.Term{end.Key(): i}); p.Op == kernel.OpLe && f != p && k < len(parts)-1 {
				parts[k], changed = f, true
			}
		}
		if changed {
			return kernel.Forall(t.Args[0], kernel.Or(parts...))
		}
		return t
	}
	args := slices.Clone(t.Args)
	changed := false
	for k, a := range args {
		args[k] = onlyEnds(a, end, i)
		changed = changed || args[k] != a
	}
	if !changed {
		return t
	}
	return &kernel.Term{Op: t.Op, Sort: t.Sort, Name: t.Name, Num: t.Num, Variant: t.Variant, Index: t.Index, Args: args}
}

// remains says that what is left has the same answer as all of it.
func (r *ranging) remains(at env, ends []reach, goal *kernel.Term) (out []*kernel.Term) {
	by, lists := map[int]*kernel.Term{}, map[int]*kernel.Term{}
	for _, n := range r.names {
		if from := r.start.env[n]; from != nil && at[n] != nil && from.Op != kernel.OpTrue && from.Op != kernel.OpFalse {
			by[from.Key()] = at[n]
		}
	}
	for _, e := range ends {
		if e.end.Op == kernel.OpLen {
			lists[e.end.Args[0].Key()] = kernel.Slice(e.end.Args[0], e.i, e.end)
		}
	}
	var in func(t *kernel.Term)
	seen := map[int]bool{}
	in = func(t *kernel.Term) {
		if seen[t.Key()] {
			return
		}
		seen[t.Key()] = true
		if t.Op == kernel.OpApp {
			for _, by := range []map[int]*kernel.Term{by, lists} {
				args := slices.Clone(t.Args)
				moved := false
				for i, a := range t.Args {
					if to := by[a.Key()]; to != nil {
						args[i], moved = to, true
					}
				}
				if moved {
					out = append(out, same(kernel.App(t.Name, t.Sort, args...), t))
				}
			}
		}
		if t.Op != kernel.OpForall {
			for _, a := range t.Args {
				in(a)
			}
		}
	}
	in(goal)
	return out
}
