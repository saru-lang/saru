package frontend

import (
	"fmt"
	"math/big"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// A sum or a list made with for becomes a call of a def that the checker
// writes. Its first parameter says how many rounds to go, and the others hold
// what the expression reads. Expressions that do the same share one def, so
// that code and specification speak of one thing.
type gathered struct {
	c     *checker
	bound string
	// item stands for the variable of the for; a nil one is the round itself.
	item   *core.Expr
	params []core.Param
	args   []*core.Expr
	keys   []string
	// perhaps says that what is looked at is read in some rounds alone, for what they go through.
	perhaps bool
	// reads counts how often each name is read in what is looked at.
	reads map[string]int
}

const (
	rounds = "n'0" // no program text can spell these names
	round  = "i'0"
)

func built(k core.Kind, like *core.Expr, t *core.Type, args ...*core.Expr) *core.Expr {
	e := node(k, like.Pos, args...)
	e.Type = t
	return e
}

func variable(like *core.Expr, name string, t *core.Type) *core.Expr {
	e := built(core.Var, like, t)
	e.Name = name
	return e
}

func whole(like *core.Expr, n int64) *core.Expr {
	e := number(like.Pos, n)
	e.Type = integer
	return e
}

// gather checks a sum or a list made with for.
func (c *checker) gather(e *core.Expr, want *core.Type) *core.Expr {
	last := len(e.Args) - 1
	body, cond, of := e.Args[last], (*core.Expr)(nil), e.Args[:last]
	if e.Index == core.Filtered {
		cond, of = e.Args[last-1], e.Args[:last-1]
	}
	if len(of) == 0 {
		core.Fail(e.Pos, "syntax", "a sum or a list goes over a range or a list")
	}
	g := &gathered{c: c}
	var from, count *core.Expr
	elem := integer
	if len(of) == 1 {
		list := c.ghost(of[0], nil)
		if want != nil && cond == nil && body.Kind == core.Var && body.Name == e.Name && numbers(want) && numbers(list.Type) && !core.Same(want, list.Type) {
			return taken(list, want)
		}
		if !list.Type.IsSeq() {
			notListed(list)
		}
		elem = list.Type.Elem
		count = built(core.Len, e, integer, list)
		// The start of a list is read as so many rounds over all of it.
		if list.Kind == core.SliceOf && list.Args[1].Kind == core.Num && list.Args[1].Num.Sign() == 0 {
			to := list.Args[2]
			list = list.Args[0]
			count = built(core.Len, e, integer, list)
			if to.Kind != core.Len || render(to) != render(count) {
				count = built(core.Cond, e, integer, built(core.Le, e, boolean, to, count), to, count)
			}
		}
		g.item = list
	} else {
		from, count = c.ghost(of[0], integer), c.ghost(of[1], integer)
		if from.Kind == core.Num && from.Num.Sign() == 0 {
			from = nil
		}
	}
	var item *core.Type
	if e.Kind == core.Total {
		item = nil // whole numbers or floats
	} else if want != nil && want.Kind == core.List {
		item = want.Elem
	}
	c.within(e.Name, elem, func(id string) {
		g.bound = id
		var known []*fact
		if cond != nil {
			cond = c.ghost(cond, boolean)
			known = factsOf(cond, true)
		}
		c.knowing(known, func() { body = c.ghost(body, item) })
	})
	out := e.Type
	if e.Kind == core.Total {
		if out = body.Type; out.Kind != core.Float && !out.IsInt() {
			core.Fail(body.Pos, "type", "a sum adds up numbers, found %s", out)
		}
	} else {
		if item == nil {
			item = body.Type
		}
		out = &core.Type{Kind: core.List, Elem: item}
	}
	if body = c.spelledOut(body); cond != nil {
		cond = c.spelledOut(cond)
	}
	g.reads = readsIn(body, cond)
	g.perhaps = cond != nil
	body = g.lift(body, nil)
	g.perhaps = false
	if cond != nil {
		cond = g.lift(cond, nil)
	}
	d := c.gatherer(e, g, body, cond, out, from != nil)
	call := built(core.Call, e, out, count)
	call.Name, call.Index = d.Name, resolved
	if from != nil {
		call.Args = append(call.Args, from)
	}
	call.Args = append(call.Args, g.args...)
	if c.fnc == nil {
		c.called = append(c.called, d.Name)
	}
	return call
}

// spelledOut puts what a nameless function says in place of its calls, so that a
// list that slices.filter(xs, fn(x) = x < n) gives is [x for x in xs if x < n].
func (c *checker) spelledOut(e *core.Expr) *core.Expr {
	out := *e
	out.Args = make([]*core.Expr, len(e.Args))
	for i, a := range e.Args {
		out.Args[i] = c.spelledOut(a)
	}
	out.Arms = nil
	for _, a := range e.Arms {
		arm := *a
		arm.Result = c.spelledOut(a.Result)
		out.Arms = append(out.Arms, &arm)
	}
	if e.Kind != core.Call || !c.brief[e.Name] {
		return &out
	}
	d := c.prog.Def(e.Name)
	if d == nil || d.Body == nil || len(d.Params) != len(e.Args) {
		return &out
	}
	by := map[string]*core.Expr{}
	for i, p := range d.Params {
		by[p.Name] = out.Args[i]
	}
	c.spelled++
	return replaced(rebound(c.spelledOut(d.Body), fmt.Sprintf("~%d", c.spelled)), by)
}

// rebound gives new names to all that is bound within e, so that none of them
// is that of something that is put into it.
func rebound(e *core.Expr, mark string) *core.Expr {
	var within func(e *core.Expr, local []string) *core.Expr
	within = func(e *core.Expr, local []string) *core.Expr {
		out := *e
		out.Args = make([]*core.Expr, len(e.Args))
		last := -1
		switch e.Kind {
		case core.All, core.Any, core.LetIn:
			last = len(e.Args) - 1
			out.Name += mark
		case core.Var:
			if slices.Contains(local, e.Name) {
				out.Name += mark
			}
		}
		for i, a := range e.Args {
			in := local
			if i == last {
				in = append(local[:len(local):len(local)], e.Name)
			}
			out.Args[i] = within(a, in)
		}
		out.Arms = nil
		for _, a := range e.Arms {
			arm := *a
			arm.Binds = slices.Clone(a.Binds)
			for i, b := range a.Binds {
				if b != "_" {
					arm.Binds[i] += mark
				}
			}
			arm.Result = within(a.Result, append(local[:len(local):len(local)], a.Binds...))
			out.Arms = append(out.Arms, &arm)
		}
		return &out
	}
	return within(e, nil)
}

// lift gives e with parameters for all that it reads. local holds the names
// that are bound inside of it. They become names that only say how deep they
// are bound, so that a list that is written twice is one.
func (g *gathered) lift(e *core.Expr, local []string) *core.Expr {
	if e.Kind == core.Var {
		for i := len(local) - 1; i >= 0; i-- {
			if local[i] == e.Name {
				return variable(e, deep(i), e.Type)
			}
		}
	}
	if e.Kind == core.Var && e.Name == g.bound {
		at := variable(e, round, integer)
		if g.item == nil {
			return at
		}
		return built(core.Index, e, e.Type, g.param(g.item), at)
	}
	if g.whole(e, local) || g.apart(e, local) {
		return g.param(e)
	}
	out := *e
	out.Args = make([]*core.Expr, len(e.Args))
	switch e.Kind {
	case core.And, core.Or, core.Cond, core.Case:
		// What stands ahead decides whether the rest is read.
		defer func(before bool) { g.perhaps = before }(g.perhaps)
		out.Args[0], g.perhaps = g.lift(e.Args[0], local), true
	case core.All, core.Any, core.LetIn:
		last := len(e.Args) - 1
		for i, a := range e.Args[:last] {
			out.Args[i] = g.lift(a, local)
		}
		out.Name = deep(len(local))
		out.Args[last] = g.lift(e.Args[last], append(local[:len(local):len(local)], e.Name))
		return &out
	}
	for i, a := range e.Args {
		if out.Args[i] == nil {
			out.Args[i] = g.lift(a, local)
		}
	}
	out.Arms = nil
	for _, a := range e.Arms {
		arm := *a
		arm.Binds = slices.Clone(a.Binds)
		for i, b := range a.Binds {
			if b != "_" {
				arm.Binds[i] = deep(len(local) + i)
			}
		}
		arm.Result = g.lift(a.Result, append(local[:len(local):len(local)], a.Binds...))
		out.Arms = append(out.Arms, &arm)
	}
	return &out
}

// deep names what is bound within so many others.
func deep(n int) string { return fmt.Sprintf("each%d'0", n+1) }

// whole says that e is a variable or a field of one, from outside, or what one stands for: a list in
// code then takes the same as the one that a promise makes of it.
func (g *gathered) whole(e *core.Expr, local []string) bool {
	switch e.Kind {
	case core.Var:
		return e.Name != g.bound && !slices.Contains(local, e.Name)
	case core.Old:
		return true
	case core.Model:
		return g.whole(e.Args[0], local)
	case core.Field:
		return len(g.c.prog.Type(e.Args[0].Type.Name).Logic) == 1 && g.whole(e.Args[0], local)
	case core.Call:
		if of := e.Args; strings.HasPrefix(e.Name, "["+core.Meaning) && len(of) == 2 && of[0].Kind == core.Len {
			return render(of[0].Args[0]) == render(of[1]) && g.whole(of[1], local)
		}
	}
	return false
}

// apart says that e is put together from outside alone, so that it is one value whatever the round
// is. The def takes that value, and does not take apart what it is made of: the sum of f(a + [x], n)
// over all n is that of f(b, n) where b is a + [x]. A number that is written out stays, as sums and
// products of it are easier to follow. So does a number whose parts are read elsewhere too, as 2 * d
// beside d, since the def would not know what they have to do with each other. So does what a round may leave out if there is no value for
// it in some cases, since the def is given its value ahead of all rounds.
func (g *gathered) apart(e *core.Expr, local []string) bool {
	if e.Type == nil || e.Type.Kind == core.Unit || isNameless(e.Type) || g.c.functional(e.Type) {
		return false
	}
	reads := false
	var is func(e *core.Expr, own []string) bool
	is = func(e *core.Expr, own []string) bool {
		last := -1
		switch e.Kind {
		case core.Var:
			if slices.Contains(own, e.Name) {
				return true
			}
			reads = true
			return e.Name != g.bound && !slices.Contains(local, e.Name)
		case core.Old:
			reads = true
			return true
		case core.All, core.Any, core.LetIn:
			last = len(e.Args) - 1
		case core.Num, core.Truth, core.Text, core.Real, core.Not, core.Neg, core.And, core.Or, core.Cond, core.Is,
			core.Eq, core.Ne, core.Lt, core.Le, core.Add, core.Sub, core.Mul, core.Len, core.Concat, core.ListOf, core.Make:
		case core.Field, core.Index, core.SliceOf, core.Div, core.Mod, core.Set, core.Call:
			if g.perhaps {
				return false
			}
		default:
			return false
		}
		if e.Type == nil || isNameless(e.Type) || strings.HasPrefix(e.Name, "["+core.Meaning) || strings.HasPrefix(e.Name, core.Meaning) {
			return false
		}
		for i, a := range e.Args {
			in := own
			if i == last {
				in = append(own[:len(own):len(own)], e.Name)
			}
			if !is(a, in) {
				return false
			}
		}
		return len(e.Arms) == 0
	}
	if !is(e, nil) || !reads {
		return false
	}
	if e.Type.IsInt() {
		for name, n := range readsIn(e) {
			if n < g.reads[name] {
				return false
			}
		}
	}
	return true
}

func readsIn(es ...*core.Expr) map[string]int {
	out := map[string]int{}
	for _, e := range es {
		if e != nil {
			visit(e, func(x *core.Expr) {
				if x.Kind == core.Var {
					out[x.Name]++
				}
			})
		}
	}
	return out
}

func (g *gathered) param(e *core.Expr) *core.Expr {
	key := render(e)
	i := slices.Index(g.keys, key)
	if i < 0 {
		i = len(g.keys)
		g.keys, g.args = append(g.keys, key), append(g.args, e)
		g.params = append(g.params, core.Param{Name: fmt.Sprintf("%c'0", 'a'+rune(i)), Type: e.Type, Mode: core.Own})
	}
	return variable(e, g.params[i].Name, e.Type)
}

// gatherer gives the def for one way to sum or to list.
func (c *checker) gatherer(e *core.Expr, g *gathered, body, cond *core.Expr, out *core.Type, starts bool) *core.Def {
	name := gatheredAs(body, cond, e.Kind == core.Total, starts)
	over := ""
	if g.item != nil && !starts {
		over = g.param(g.item).Name // also if no element says anything of it
	}
	key := name
	for _, p := range g.params {
		key += " " + p.Type.String()
	}
	if n, ok := c.gathers[key]; ok {
		return c.prog.Def(n)
	}
	for c.prog.Def(name) != nil {
		name += "'"
	}
	c.gathers[key] = name
	if over != "" {
		c.over[name] = over
	}

	n := variable(e, rounds, integer)
	d := &core.Def{Pos: e.Pos, Name: name, Result: out, ResultName: "result", Gathers: true, Params: []core.Param{{Name: rounds, Type: integer}}}
	low, left := whole(e, 0), n
	before := built(core.Sub, e, integer, n, whole(e, 1))
	rest := built(core.Call, e, out, before)
	rest.Name = name
	if starts {
		d.Params = append(d.Params, core.Param{Name: "from'0", Type: integer})
		low = variable(e, "from'0", integer)
		left = built(core.Sub, e, integer, n, low)
		rest.Args = append(rest.Args, low)
	}
	if e.Kind == core.Each && heavy(body) {
		body = c.apart(e, g, body, name)
	}
	d.Params = append(d.Params, g.params...)
	for _, p := range g.params {
		rest.Args = append(rest.Args, variable(e, p.Name, p.Type))
	}
	w := &writer{e: e, d: d, body: body, cond: cond, sum: e.Kind == core.Total, prog: c.prog}
	empty := built(core.ListOf, e, out)
	switch {
	case w.sum && out.Kind == core.Float:
		empty = built(core.Real, e, out)
		empty.Name, empty.Num = "0.0", new(big.Int)
	case w.sum:
		empty = whole(e, 0)
	}
	more := w.after(rest, at(round, before))
	d.Decreases = []*core.Expr{left}
	d.Body = built(core.Cond, e, out, built(core.Le, e, boolean, n, low), empty, more)
	if !w.sum {
		w.shape(low, left)
	}
	c.calls[name] = append(callees(d.Body), name)
	for _, x := range d.Checks {
		c.promised[name] = append(c.promised[name], callees(x)...)
	}
	c.calls[name] = append(c.calls[name], c.promised[name]...)
	c.prog.AddDef(d)
	if !starts {
		w.properties()
		c.writers[name] = w
	}
	return d
}

// gatheredAs gives the name of what sums or lists body in this way.
func gatheredAs(body, cond *core.Expr, sum, starts bool) string {
	name := render(body)
	if cond != nil {
		name += " if " + render(cond)
	}
	if starts {
		name += " from"
	}
	if name = strings.ReplaceAll(name, "'0", ""); sum {
		return "sum(" + name + ")"
	}
	return "[" + name + "]"
}

// meanings writes lemmas on lists of code whose elements stand for others, as one that holds
// a Set does. Something may be made from what each element stands for, or from the list of
// all that they stand for, and that is the same.
func (c *checker) meanings() {
	there := map[string]bool{}
	var writers []*writer
	for _, d := range c.prog.Defs {
		there[d.Name] = true
		if w := c.writers[d.Name]; w != nil {
			writers = append(writers, w)
		}
	}
	// Where together put an element back into its list, the writer still has the old body.
	writers = slices.DeleteFunc(writers, func(w *writer) bool {
		return slices.ContainsFunc(callees(w.body), func(n string) bool { return c.elements[n] != "" && !there[n] })
	})
	named := map[string][]*writer{}
	for _, w := range writers {
		named[w.name()] = append(named[w.name()], w)
	}
	in := circles{lent: c.lentDefs()}
	for _, w := range writers {
		for arg, p := range w.d.Params {
			if arg == 0 || !p.Type.IsSeq() {
				continue
			}
			means := c.prog.Meaning(p.Type)
			if means == nil {
				continue
			}
			of := &writer{e: w.e, sum: w.sum, body: overMeanings(w.body, p.Name, means.Type)}
			if w.cond != nil {
				of.cond = overMeanings(w.cond, p.Name, means.Type)
			}
			if of.body == nil || w.cond != nil && of.cond == nil {
				continue
			}
			for _, x := range named[of.name()] {
				if x.over(w.d, arg, means.Type) {
					of.d = x.d
					c.throughMeanings(in, w, of, arg, c.prog.Def(means.Name))
				}
			}
		}
	}
}

func (w *writer) name() string { return gatheredAs(w.body, w.cond, w.sum, false) }

// over says that w takes a list of type t for the parameter arg of the def d and all else as d
// has it.
func (w *writer) over(d *core.Def, arg int, t *core.Type) bool {
	if len(w.d.Params) != len(d.Params) || !core.Same(w.d.Result, d.Result) {
		return false
	}
	for i, p := range w.d.Params {
		wanted := d.Params[i].Type.Logic()
		if i == arg {
			wanted = t.Logic()
		}
		if !core.Same(p.Type.Logic(), wanted) {
			return false
		}
	}
	return true
}

// overMeanings gives e with the elements of the list of all that those of a list stand for in
// place of what each of them stands for, or nil if it reads the list in another way.
func overMeanings(e *core.Expr, list string, t *core.Type) *core.Expr {
	stands := e.Kind == core.Model || e.Kind == core.Call && strings.HasPrefix(e.Name, core.Meaning)
	if x := e; stands && len(e.Args) == 1 {
		if x = e.Args[0]; x.Kind == core.Index && x.Args[0].Kind == core.Var && x.Args[0].Name == list && x.Args[1].Kind == core.Var && x.Args[1].Name == round {
			return built(core.Index, e, e.Type, variable(e, list, t), x.Args[1])
		}
	}
	if e.Kind == core.Var && e.Name == list {
		return nil
	}
	out := *e
	out.Args, out.Arms = nil, nil
	for _, a := range e.Args {
		if a = overMeanings(a, list, t); a == nil {
			return nil
		}
		out.Args = append(out.Args, a)
	}
	for _, a := range e.Arms {
		arm := *a
		if arm.Result = overMeanings(a.Result, list, t); arm.Result == nil {
			return nil
		}
		out.Arms = append(out.Arms, &arm)
	}
	return &out
}

// throughMeanings writes such a lemma: of goes through the list that all gives, and w through
// the list of code. The last of the three defs has it.
func (c *checker) throughMeanings(in circles, w, of *writer, arg int, all *core.Def) {
	three := []*core.Def{of.d, w.d, all}
	home := slices.IndexFunc(three, func(d *core.Def) bool {
		return !slices.ContainsFunc(three, func(o *core.Def) bool { return o != d && c.needs(in, o.Name, d.Name) })
	})
	if home < 0 {
		return
	}
	last, e, list := three[home], w.e, w.d.Params[arg]
	n, k := variable(e, rounds, integer), variable(e, "k'0", integer)
	a := variable(e, list.Name, list.Type)
	bool2 := func(k core.Kind, a, b *core.Expr) *core.Expr { return built(k, e, boolean, a, b) }
	before := built(core.Sub, e, integer, n, whole(e, 1))
	call := func(d *core.Def, args ...*core.Expr) *core.Expr {
		out := built(core.Call, e, d.Result, args...)
		out.Name = d.Name
		return out
	}
	means := call(all, k, a)
	run := func(d *core.Def, count, of *core.Expr) *core.Expr {
		args := []*core.Expr{count}
		for i, p := range w.d.Params[1:] {
			if i+1 == arg {
				args = append(args, of)
			} else {
				args = append(args, variable(e, p.Name, p.Type))
			}
		}
		return call(d, args...)
	}
	f := &core.Fn{Pos: e.Pos, Name: of.d.Name + " and " + w.d.Name, Proof: true, Group: -1, Result: nothing, Locals: map[string]core.Param{},
		Requires:  []*core.Expr{bool2(core.Le, n, k), bool2(core.Le, k, built(core.Len, e, integer, a))},
		Ensures:   []*core.Expr{bool2(core.Eq, run(of.d, n, means), run(w.d, n, a))},
		Decreases: []*core.Expr{n}}
	again := built(core.Call, e, nothing, before)
	again.Name = f.Name
	for i, p := range append(w.d.Params[:len(w.d.Params):len(w.d.Params)], core.Param{Name: k.Name, Type: integer}) {
		p.Mode = core.Own
		f.Params = append(f.Params, p)
		if i > 0 {
			again.Args = append(again.Args, variable(e, p.Name, p.Type))
		}
	}
	same := func(a, b *core.Expr) *core.Stmt {
		return &core.Stmt{Kind: core.Assert, Pos: e.Pos, Ghost: true, Expr: bool2(core.Eq, a, b)}
	}
	f.Body = []*core.Stmt{{Kind: core.If, Pos: e.Pos, Ghost: true, Expr: bool2(core.Lt, whole(e, 0), n), Then: []*core.Stmt{
		{Kind: core.Do, Pos: e.Pos, Ghost: true, Expr: again},
		same(run(of.d, n, means), of.after(run(of.d, before, means), map[string]*core.Expr{round: before, list.Name: means})),
		same(run(w.d, n, a), w.after(run(w.d, before, a), at(round, before))),
	}}}
	last.Lemmas = append(last.Lemmas, &core.Lemma{Fn: f, Arg: arg, Form: core.Call, About: of.d.Name, List: all.Name, Through: w.d.Name})
	for _, d := range three {
		if d != last {
			c.calls[last.Name] = append(c.calls[last.Name], d.Name)
		}
	}
	c.prog.Lemma(f)
}

// needs says whether a def is another one or calls it, itself or through others. Whoever makes
// a nameless function counts as one that calls it.
func (c *checker) needs(in circles, from, to string) bool {
	seen := map[string]bool{}
	var leads func(n string) bool
	leads = func(n string) bool {
		if n == to || seen[n] {
			return n == to
		}
		seen[n] = true
		return slices.ContainsFunc(in.made(c.calls[n]), leads)
	}
	return leads(from)
}

// mostCalls is how many calls a small element may have, such as those that write numbers.
const mostCalls = 4

// heavy says that an element of a list takes a lot of room to describe.
func heavy(body *core.Expr) bool {
	nodes, calls, cases := 0, 0, false
	visit(body, func(x *core.Expr) {
		if nodes++; x.Kind == core.Call {
			calls++
		}
		cases = cases || x.Kind == core.Cond || x.Kind == core.Case
	})
	return nodes > 40 && (cases || calls > mostCalls)
}

// apart gives such an element a def of its own, so that what is known of the
// list, such as its length, does not depend on what the elements are. The def
// takes the elements of other lists that are read at the round, and not those
// lists, so that the properties of the list can be found as ever.
func (c *checker) apart(e *core.Expr, g *gathered, body *core.Expr, of string) *core.Expr {
	d := &core.Def{Pos: e.Pos, Name: "element of " + of, Result: body.Type, ResultName: "result"}
	call := built(core.Call, body, body.Type)
	call.Name, call.Index = d.Name, resolved
	take := func(name string, x *core.Expr) *core.Expr {
		if !slices.ContainsFunc(d.Params, func(p core.Param) bool { return p.Name == name }) {
			d.Params = append(d.Params, core.Param{Name: name, Type: x.Type})
			call.Args = append(call.Args, x)
		}
		return variable(x, name, x.Type)
	}
	params := map[string]bool{round: true}
	for _, p := range g.params {
		params[p.Name] = true
	}
	var taken func(x *core.Expr) *core.Expr
	taken = func(x *core.Expr) *core.Expr {
		if x.Kind == core.Var && params[x.Name] {
			return take(x.Name, x)
		}
		if x.Kind == core.Index && x.Args[0].Kind == core.Var && params[x.Args[0].Name] && x.Args[1].Kind == core.Var && x.Args[1].Name == round {
			return take(x.Args[0].Name+"[i]", x)
		}
		out := *x
		out.Args, out.Arms = nil, nil
		for _, a := range x.Args {
			out.Args = append(out.Args, taken(a))
		}
		for _, a := range x.Arms {
			arm := *a
			arm.Result = taken(a.Result)
			out.Arms = append(out.Arms, &arm)
		}
		return &out
	}
	d.Body = taken(body)
	c.calls[d.Name] = callees(d.Body)
	c.prog.AddDef(d)
	c.elements[d.Name] = of
	return call
}

// together puts elements back into their lists where a def calls itself through
// one, so that only the list has to show that this ends. It says whether there
// were any.
func (c *checker) together(group map[string]int) (some bool) {
	for name, of := range c.elements {
		if g, ok := group[of]; !ok || g != group[name] {
			continue
		}
		some = true
		element, list := c.prog.Def(name), c.prog.Def(of)
		var in func(e *core.Expr) *core.Expr
		in = func(e *core.Expr) *core.Expr {
			out := *e
			out.Args = nil
			for _, a := range e.Args {
				out.Args = append(out.Args, in(a))
			}
			if e.Kind != core.Call || e.Name != name {
				return &out
			}
			by := map[string]*core.Expr{}
			for i, p := range element.Params {
				by[p.Name] = out.Args[i]
			}
			return replaced(element.Body, by)
		}
		all := func(es []*core.Expr) {
			for i, e := range es {
				es[i] = in(e)
			}
		}
		list.Body = in(list.Body)
		all(list.Checks)
		for _, l := range list.Lemmas {
			all(l.Fn.Requires)
			all(l.Fn.Ensures)
		}
		c.promised[of] = nil
		for _, x := range list.Checks {
			c.promised[of] = append(c.promised[of], callees(x)...)
		}
		c.calls[of] = append(append(callees(list.Body), of), c.promised[of]...)
		c.prog.Defs = slices.DeleteFunc(c.prog.Defs, func(d *core.Def) bool { return d == element })
	}
	return some
}

// nested lets defs call themselves from a sum or a list made with for, as one
// that adds up a tree does. Such a def gets smaller by the size of its
// argument. The sum over a list is measured by the size of that list, then by
// the rounds to go, and it stops at once if asked for more rounds than the
// list has elements. What the def is measured by ahead of anything that rests on
// the element comes first for the sum as well.
func (c *checker) nested(in circles) {
	group := in.group
	most := map[int]int{}
	for name := range c.over {
		for _, n := range in.calls[name] {
			if g, ok := group[n]; ok && n != name && g == group[name] {
				most[g] = 0
			}
		}
	}
	if len(most) == 0 {
		return
	}
	circular := func(d *core.Def) bool { _, ok := most[group[d.Name]]; return ok }
	measured := map[string][]*core.Expr{}
	for _, d := range c.prog.Defs {
		if circular(d) && c.over[d.Name] == "" {
			measured[d.Name] = d.Decreases
			most[group[d.Name]] = max(most[group[d.Name]], len(d.Decreases))
		}
	}
	for _, d := range c.prog.Defs {
		if !circular(d) {
			continue
		}
		like := &core.Expr{Pos: d.Pos}
		pad := func(xs []*core.Expr, n int) []*core.Expr {
			for len(xs) < n {
				xs = append(xs, whole(like, 0))
			}
			return xs
		}
		n := most[group[d.Name]]
		over := c.over[d.Name]
		if over == "" {
			if d.Decreases != nil {
				d.Decreases = pad(d.Decreases[:len(d.Decreases):len(d.Decreases)], n+1)
			}
			continue
		}
		at := slices.IndexFunc(d.Params, func(p core.Param) bool { return p.Name == over })
		list := variable(like, over, d.Params[at].Type)
		first := c.beforeElement(d, func(name string) []*core.Expr {
			if group[name] != group[d.Name] {
				return nil
			}
			return measured[name]
		})
		if len(first) < max(n, 1) {
			first = append(first, built(core.Size, like, integer, list))
		}
		d.Decreases = append(pad(first, n), d.Decreases...)
		beyond := built(core.Lt, like, boolean, built(core.Len, like, integer, list), variable(like, rounds, integer))
		stop := built(core.Or, like, boolean, d.Body.Args[0], beyond)
		d.Body = built(core.Cond, d.Body, d.Result, append([]*core.Expr{stop}, d.Body.Args[1:]...)...)
		if len(d.Checks) > 0 {
			d.Checks[0] = built(core.Or, like, boolean, beyond, d.Checks[0])
		}
	}
}

// beforeElement gives what the first call in d of one of its circle is measured by, up to the part
// that rests on the element or on anything else that is not the same in all rounds.
func (c *checker) beforeElement(d *core.Def, measure func(name string) []*core.Expr) (out []*core.Expr) {
	var to *core.Expr
	visit(d.Body, func(x *core.Expr) {
		if to == nil && x.Kind == core.Call && measure(x.Name) != nil {
			to = x
		}
	})
	if to == nil {
		return nil
	}
	by := map[string]*core.Expr{}
	for i, p := range c.prog.Def(to.Name).Params {
		by[p.Name] = to.Args[i]
	}
	still := func(e *core.Expr) (same bool) {
		same = true
		visit(e, func(x *core.Expr) {
			if x.Kind == core.Var {
				same = same && x.Name != rounds && slices.ContainsFunc(d.Params, func(p core.Param) bool { return p.Name == x.Name })
			}
		})
		return same
	}
	for _, e := range measure(to.Name) {
		if e = replaced(e, by); !still(e) {
			break
		}
		out = append(out, e)
	}
	return out
}

func at(name string, e *core.Expr) map[string]*core.Expr { return map[string]*core.Expr{name: e} }

// replaced puts expressions in place of variables.
func replaced(e *core.Expr, by map[string]*core.Expr) *core.Expr {
	if e.Kind == core.Var && by[e.Name] != nil {
		return by[e.Name]
	}
	out := *e
	out.Args = nil
	for _, a := range e.Args {
		out.Args = append(out.Args, replaced(a, by))
	}
	out.Arms = nil
	for _, a := range e.Arms {
		arm := *a
		arm.Result = replaced(a.Result, by)
		out.Arms = append(out.Arms, &arm)
	}
	return &out
}

func visit(e *core.Expr, see func(*core.Expr)) {
	see(e)
	for _, a := range e.Args {
		visit(a, see)
	}
	for _, a := range e.Arms {
		visit(a.Result, see)
	}
}

func callees(e *core.Expr) (out []string) {
	visit(e, func(x *core.Expr) {
		if x.Kind == core.Call {
			out = append(out, x.Name)
		} else if x.Kind == core.Make && isNameless(x.Type) {
			out = append(out, making+x.Type.Name)
		}
	})
	return out
}

// writer adds to a def for a sum or a list what is known of it.
type writer struct {
	e          *core.Expr
	d          *core.Def
	body, cond *core.Expr
	sum        bool
	prog       *core.Program
}

// adds gives what one round adds.
func (w *writer) adds(by map[string]*core.Expr) *core.Expr {
	b := replaced(w.body, by)
	if !w.sum {
		return built(core.ListOf, w.e, w.d.Result, b)
	}
	if w.cond != nil {
		return built(core.Cond, w.e, integer, replaced(w.cond, by), b, whole(w.e, 0))
	}
	return b
}

// after gives the result with one round more than had rest.
func (w *writer) after(rest *core.Expr, by map[string]*core.Expr) *core.Expr {
	out := w.d.Result
	join := core.Concat
	if w.sum {
		join = core.Add
	}
	switch {
	case w.cond == nil || w.sum && out.Kind != core.Float:
		return built(join, w.e, out, rest, w.adds(by))
	case w.sum: // floats are added one by one from the left, as a loop does it
		return built(core.Cond, w.e, out, replaced(w.cond, by), built(join, w.e, out, rest, replaced(w.body, by)), rest)
	}
	return built(core.Cond, w.e, out, replaced(w.cond, by), built(join, w.e, out, rest, w.adds(by)), rest)
}

// shape promises how long the list is and what it holds.
func (w *writer) shape(low, left *core.Expr) {
	d, e := w.d, w.e
	n := variable(e, rounds, integer)
	result := variable(e, d.ResultName, d.Result)
	size := built(core.Len, e, integer, result)
	most := built(core.Cond, e, integer, built(core.Le, e, boolean, n, low), whole(e, 0), left)
	j := variable(e, "j'0", integer)
	got := built(core.Index, e, d.Result.Elem, result, j)
	each := func(claim *core.Expr) *core.Expr {
		all := built(core.All, e, boolean, whole(e, 0), size, claim)
		all.Name = j.Name
		return all
	}
	if w.cond == nil {
		in := j
		if low.Kind != core.Num {
			in = built(core.Add, e, integer, low, j)
		}
		d.Checks = append(d.Checks, built(core.Eq, e, boolean, size, most),
			each(built(core.Eq, e, boolean, got, replaced(w.body, at(round, in)))))
		return
	}
	d.Checks = append(d.Checks, built(core.Le, e, boolean, size, most))
	// A list of the elements themselves holds only those that passed.
	if w.body.Kind == core.Index && w.body.Args[0].Kind == core.Var && w.body.Args[1].Kind == core.Var && w.body.Args[1].Name == round {
		if passed := instead(w.cond, render(w.body), got); !names(passed, round) {
			d.Checks = append(d.Checks, each(passed))
		}
	}
	// The numbers of a range that passed are in the range.
	if w.body.Kind == core.Var && w.body.Name == round {
		d.Checks = append(d.Checks, each(built(core.And, e, boolean, built(core.Le, e, boolean, low, got), built(core.Lt, e, boolean, got, n))))
	}
}

// instead puts an expression in place of each one that reads like old.
func instead(e *core.Expr, old string, by *core.Expr) *core.Expr {
	if render(e) == old {
		return by
	}
	out := *e
	out.Args = nil
	for _, a := range e.Args {
		out.Args = append(out.Args, instead(a, old, by))
	}
	out.Arms = nil
	for _, a := range e.Arms {
		arm := *a
		arm.Result = instead(a.Result, old, by)
		out.Arms = append(out.Arms, &arm)
	}
	return &out
}

func names(e *core.Expr, name string) (found bool) {
	visit(e, func(x *core.Expr) { found = found || x.Kind == core.Var && x.Name == name })
	return found
}

// properties writes lemmas on how the result changes with a list that is read
// at the round only: when it grows, when an element is replaced and when it is
// cut. Each is proved like any other.
func (w *writer) properties() {
	parts := []*core.Expr{w.body}
	if w.cond != nil {
		parts = append(parts, w.cond)
	}
	for at, p := range w.d.Params {
		if at == 0 || !p.Type.IsSeq() {
			continue
		}
		reads, uses, bare := 0, 0, 0
		for _, x := range parts {
			visit(x, func(x *core.Expr) {
				switch {
				case x.Kind == core.Var && x.Name == p.Name:
					uses++
				case x.Kind == core.Var && x.Name == round:
					bare++
				case x.Kind == core.Index && x.Args[0].Kind == core.Var && x.Args[0].Name == p.Name && x.Args[1].Kind == core.Var && x.Args[1].Name == round:
					reads++
				}
			})
		}
		if reads > 0 && uses == reads {
			w.property(at, p, bare == reads)
		}
	}
}

func (w *writer) property(arg int, list core.Param, alone bool) {
	d, e := w.d, w.e
	n, xs := variable(e, rounds, integer), variable(e, list.Name, list.Type)
	size := built(core.Len, e, integer, xs)
	bool2 := func(k core.Kind, a, b *core.Expr) *core.Expr { return built(k, e, boolean, a, b) }
	sub1 := func(x *core.Expr) *core.Expr { return built(core.Sub, e, integer, x, whole(e, 1)) }
	run := func(count, of *core.Expr) *core.Expr {
		c := built(core.Call, e, d.Result, count)
		c.Name = d.Name
		for _, p := range d.Params[1:] {
			if p.Name == list.Name {
				c.Args = append(c.Args, of)
			} else {
				c.Args = append(c.Args, variable(e, p.Name, p.Type))
			}
		}
		return c
	}
	add := func(form core.Kind, extra []core.Param, requires []*core.Expr, ensures *core.Expr, steps ...*core.Stmt) {
		ps := append(d.Params[:len(d.Params):len(d.Params)], extra...)
		f := &core.Fn{Pos: e.Pos, Name: fmt.Sprintf("%s %d", d.Name, len(d.Lemmas)+1), Proof: true, Group: -1, Result: nothing,
			Requires: requires, Ensures: []*core.Expr{ensures}, Decreases: []*core.Expr{n}, Locals: map[string]core.Param{}}
		again := built(core.Call, e, nothing, sub1(n))
		again.Name = f.Name
		for i, p := range ps {
			p.Mode = core.Own
			f.Params = append(f.Params, p)
			if i > 0 {
				again.Args = append(again.Args, variable(e, p.Name, p.Type))
			}
		}
		f.Body = []*core.Stmt{{Kind: core.If, Pos: e.Pos, Ghost: true, Expr: bool2(core.Lt, whole(e, 0), n),
			Then: append([]*core.Stmt{{Kind: core.Do, Pos: e.Pos, Ghost: true, Expr: again}}, steps...)}}
		d.Lemmas = append(d.Lemmas, &core.Lemma{Fn: f, Arg: arg, Form: form})
		w.prog.Lemma(f)
	}
	seq := func(k core.Kind, args ...*core.Expr) *core.Expr { return built(k, e, list.Type, args...) }
	elem, more := core.Param{Name: "x'0", Type: list.Type.Elem}, core.Param{Name: "more'0", Type: list.Type}
	k := core.Param{Name: "k'0", Type: integer}
	x, m, j := variable(e, elem.Name, elem.Type), variable(e, more.Name, more.Type), variable(e, k.Name, integer)
	inside := bool2(core.Le, n, size)

	add(core.ListOf, []core.Param{elem}, []*core.Expr{inside},
		bool2(core.Eq, run(n, seq(core.Concat, xs, seq(core.ListOf, x))), run(n, xs)))
	add(core.Concat, []core.Param{more}, []*core.Expr{inside},
		bool2(core.Eq, run(n, seq(core.Concat, xs, m)), run(n, xs)))
	add(core.SliceOf, []core.Param{k}, []*core.Expr{inside, bool2(core.Le, n, j), bool2(core.Le, j, size)},
		bool2(core.Eq, run(n, seq(core.SliceOf, xs, whole(e, 0), j)), run(n, xs)))

	last := func(of, count *core.Expr) *core.Expr { return built(core.Index, e, list.Type.Elem, of, sub1(count)) }
	same := func(a, b *core.Expr) *core.Stmt {
		return &core.Stmt{Kind: core.Assert, Pos: e.Pos, Ghost: true, Expr: bool2(core.Eq, a, b)}
	}
	// grows says what the last of so many rounds adds, which is about the last element of a list.
	grows := func(count, of, about *core.Expr) *core.Stmt {
		return same(run(count, of), w.after(run(sub1(count), of), map[string]*core.Expr{round: sub1(n), list.Name: about}))
	}
	set := seq(core.Set, xs, j, x)
	// replacesLast has the steps for the last round, if that is the one of the element. Both lists
	// read it at the place j there, so that what is made of it is written the same.
	replacesLast := func(of ...*core.Expr) *core.Stmt {
		var steps []*core.Stmt
		for _, l := range of {
			through := built(core.Add, e, integer, j, whole(e, 1))
			steps = append(steps, same(run(through, l), w.after(run(j, l), map[string]*core.Expr{round: j, list.Name: l})), same(run(n, l), run(through, l)))
		}
		return &core.Stmt{Kind: core.If, Pos: e.Pos, Ghost: true, Expr: bool2(core.Eq, j, sub1(n)), Then: steps}
	}
	old, now := map[string]*core.Expr{round: j}, map[string]*core.Expr{round: j, list.Name: set}
	early := bool2(core.Lt, j, n)
	within := []*core.Expr{inside, bool2(core.Le, whole(e, 0), j), bool2(core.Lt, j, size)}
	next, was := run(n, set), run(n, xs)
	switch {
	case w.sum && d.Result.Kind == core.Float:
		return // the order of the sum matters, so no part of it stands alone
	case w.sum:
		change := built(core.Sub, e, integer, w.adds(now), w.adds(old))
		add(core.Set, []core.Param{k, elem}, within,
			bool2(core.Eq, next, built(core.Add, e, integer, was, built(core.Cond, e, integer, early, change, whole(e, 0)))))
	case w.cond == nil:
		there := built(core.Set, e, d.Result, was, j, replaced(w.body, now))
		ahead := []*core.Stmt{same(next, there)}
		steps := []*core.Stmt{
			same(last(set, n), built(core.Cond, e, list.Type.Elem, bool2(core.Eq, j, sub1(n)), x, last(xs, n))),
			grows(n, set, set), grows(n, xs, xs),
			{Kind: core.If, Pos: e.Pos, Ghost: true, Expr: bool2(core.Lt, j, sub1(n)), Then: ahead},
		}
		if claims(w.body) {
			steps[len(steps)-1].Then = append([]*core.Stmt{grows(n, set, xs)}, ahead...)
			steps = append(steps, replacesLast(set, xs))
		}
		add(core.Set, []core.Param{k, elem}, within, bool2(core.Eq, next, built(core.Cond, e, d.Result, early, there, was)), steps...)
	default:
		passed := bool2(core.Or, replaced(w.cond, old), replaced(w.cond, now))
		add(core.Set, []core.Param{k, elem}, within, bool2(core.Or, bool2(core.Eq, next, was), bool2(core.And, early, passed)),
			grows(n, set, set), grows(n, xs, xs))
	}
	if !alone {
		return
	}
	join := core.Add
	if !w.sum {
		join = core.Concat
	}
	both, count := seq(core.Concat, xs, m), built(core.Add, e, integer, size, n)
	add(core.Add, []core.Param{more}, []*core.Expr{bool2(core.Le, whole(e, 0), n), bool2(core.Le, n, built(core.Len, e, integer, m))},
		bool2(core.Eq, run(count, both), built(join, e, d.Result, run(size, xs), run(n, m))),
		same(last(both, count), last(m, n)),
		grows(count, both, m), grows(n, m, m))
}

// claims says that an element is made of claims joined together, or of what is said of all or some of
// something. Equals do not take each other's place in these, so a step has to write them the same.
func claims(body *core.Expr) (found bool) {
	visit(body, func(x *core.Expr) {
		found = found || x.Kind == core.All || x.Kind == core.Any || x.Kind == core.And || x.Kind == core.Or
	})
	return found
}

// render writes a checked expression so that no two different ones read the
// same.
func render(e *core.Expr) string {
	arg := func(i int) string { return render(e.Args[i]) }
	infix := map[core.Kind]string{core.Add: " + ", core.Sub: " - ", core.Mul: " * ", core.Div: " // ", core.Mod: " % ",
		core.BitAnd: " & ", core.BitOr: " | ", core.BitXor: " ^ ", core.Shl: " << ", core.Shr: " >> ", core.Eq: " == ",
		core.Ne: " != ", core.Lt: " < ", core.Le: " <= ", core.And: " and ", core.Or: " or ", core.Concat: " ++ "}
	if op := infix[e.Kind]; op != "" {
		return "(" + arg(0) + op + arg(1) + ")"
	}
	switch e.Kind {
	case core.Num:
		return e.Num.String()
	case core.Var, core.Truth:
		return e.Name
	case core.Model:
		return core.Meaning + arg(0)
	case core.Text:
		return fmt.Sprintf("%q", e.Name)
	case core.Old:
		return "old(" + e.Name + ")"
	case core.Field:
		out := arg(0) + "." + e.Name
		if e.Variant > 0 {
			out += fmt.Sprintf("/%d", e.Variant)
		}
		return out
	case core.Index:
		return arg(0) + "[" + arg(1) + "]"
	case core.Len:
		return "len(" + arg(0) + ")"
	case core.Not:
		return "not " + arg(0)
	case core.Is:
		return fmt.Sprintf("(%s is %s/%d)", arg(0), e.Name, e.Variant)
	}
	name := e.Name
	if e.Kind != core.Call {
		name = fmt.Sprintf("%d %s/%d.%d", e.Kind, name, e.Variant, e.Index)
	}
	switch e.Kind {
	case core.ListOf:
		name = e.Type.String()
	case core.Make:
		name = e.Type.String()
		if e.Name != "" && !strings.HasPrefix(name, e.Name) {
			name += "." + e.Name
		}
	}
	parts := make([]string, 0, len(e.Args)+len(e.Arms))
	for i := range e.Args {
		parts = append(parts, arg(i))
	}
	for _, a := range e.Arms {
		parts = append(parts, fmt.Sprintf("%d %s: %s", a.Variant, a.Binds, render(a.Result)))
	}
	return name + "(" + strings.Join(parts, ", ") + ")"
}
