package verify

import (
	"fmt"
	"maps"
	"math"
	"slices"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/kernel"
)

// spot is a place in memory: a variable and the way from it to a part.
type spot struct {
	root string
	path []hop
	term *kernel.Term
}

type hop struct {
	field int
	index *kernel.Term
}

// place evaluates the indexes of a place and shows that they are in range.
func (g *gen) place(st *state, e *core.Expr) spot {
	switch e.Kind {
	case core.Var:
		return spot{e.Name, nil, st.env[e.Name]}
	case core.Call, core.Make:
		return spot{term: g.run(st, e)}
	case core.Shown:
		return g.place(st, e.Args[0])
	case core.Field:
		p := g.place(st, e.Args[0])
		d := g.prog.Type(e.Args[0].Type.Name)
		if !d.Struct {
			is := g.is(p.term, e.Args[0].Type, e.Variant)
			g.prove(st, e.Pos, "the value is "+core.Plain(d.Logic[e.Variant].Name), is)
			st.assume(is)
		}
		t := g.part(p.term, e.Args[0].Type, e.Variant, e.Index, e.Type)
		if d.Machine == nil || !d.Machine[e.Variant].Fields[e.Index].Ghost {
			g.learn(st, t, e.Type, g.stored)
		}
		if g.thin(e.Args[0].Type) {
			return spot{p.root, p.path, t}
		}
		return spot{p.root, append(p.path[:len(p.path):len(p.path)], hop{field: e.Index}), t}
	}
	p := g.place(st, e.Args[0])
	i := g.run(st, e.Args[1])
	g.prove(st, e.Pos, "the index is in range", inRange(p.term, i))
	t := kernel.At(p.term, i)
	g.learn(st, t, e.Type, g.stored)
	return spot{p.root, append(p.path[:len(p.path):len(p.path)], hop{index: i}), t}
}

func (g *gen) write(st *state, p spot, v *kernel.Term) {
	st.env[p.root] = g.updated(st.env[p.root], p.path, v)
}

func (g *gen) updated(t *kernel.Term, path []hop, v *kernel.Term) *kernel.Term {
	if len(path) == 0 {
		return v
	}
	h := path[0]
	if h.index != nil {
		return kernel.Set(t, h.index, g.updated(kernel.At(t, h.index), path[1:], v))
	}
	fields := g.env.Data[t.Sort].Variants[0].Fields
	args := make([]*kernel.Term, len(fields))
	for i, s := range fields {
		args[i] = field(t, 0, i, s)
	}
	args[h.field] = g.updated(args[h.field], path[1:], v)
	return kernel.Con(t.Sort, 0, args...)
}

func inRange(list, i *kernel.Term) *kernel.Term {
	return kernel.And(kernel.Le(kernel.Num(0), i), kernel.Lt(i, kernel.Len(list)))
}

// run gives an expression that executes its meaning, in the order the machine
// follows, and claims whatever keeps it from going wrong.
func (g *gen) run(st *state, e *core.Expr) *kernel.Term {
	if g.ghost {
		return g.meaning(e, st.env)
	}
	switch e.Kind {
	case core.Var, core.Field, core.Index:
		t := g.place(st, e).term
		if g.open(e) {
			g.finished(st, e.Pos, t, e.Type)
		}
		return t
	case core.Borrow, core.Shown:
		return g.run(st, e.Args[0])
	case core.SliceOf:
		l, from, to := g.run(st, e.Args[0]), g.run(st, e.Args[1]), g.run(st, e.Args[2])
		in := kernel.And(kernel.Le(kernel.Num(0), from), kernel.Le(from, to), kernel.Le(to, kernel.Len(l)))
		g.prove(st, e.Pos, "the bounds are in order and in range", in)
		st.assume(in)
		return kernel.Slice(l, from, to)
	case core.And, core.Or:
		a := g.run(st, e.Args[0])
		when := a
		if e.Kind == core.Or {
			when = kernel.Not(a)
		}
		side := st.fork()
		side.assume(when)
		b := g.run(side, e.Args[1])
		g.maybeDid(st, when, side)
		st.gains(when, side)
		if e.Kind == core.And {
			return kernel.And(a, b)
		}
		return kernel.Or(a, b)
	case core.Cond:
		c := g.run(st, e.Args[0])
		side := func(when *kernel.Term, a *core.Expr) *kernel.Term {
			to := st.fork()
			to.assume(when)
			out := g.run(to, a)
			g.maybeDid(st, when, to)
			st.gains(when, to)
			return out
		}
		yes := side(c, e.Args[1])
		return choose(c, yes, side(kernel.Not(c), e.Args[2]))
	case core.Call:
		return g.call(st, e)
	case core.Builtin:
		return g.builtin(st, e)
	case core.Publish:
		g.run(st, e.Args[0])
		return g.fresh("atomic", kernel.Int)
	case core.Channel:
		return g.channel(st, e)
	case core.All, core.Any, core.Each:
		return g.goesOver(st, e)
	case core.Start:
		out, _ := g.start(st, e)
		return out
	}
	args := make([]*kernel.Term, len(e.Args))
	for i, a := range e.Args {
		if g.prog.Unseen(e, i) {
			args[i] = g.meaning(a, st.env)
		} else {
			args[i] = g.run(st, a)
		}
	}
	switch e.Kind {
	case core.Eq, core.Ne:
		is := g.equal(st, e, args[0], args[1])
		if e.Kind == core.Ne {
			is = kernel.Not(is)
		}
		return is
	case core.Hash:
		if t := e.Args[0].Type; g.prog.Meaning(t) != nil && g.prog.Unclear(t) == nil {
			args[0] = g.modelled(args[0], t)
		} else if g.prog.Tells(t) || g.hidesComputed(t) {
			out := g.fresh("hash", kernel.Int) // of a part it takes only what this stands for
			st.assume(between(0, math.MaxInt64, out))
			return out
		}
	}
	out := g.apply(e, args, st.env)
	claim := func(what string, f *kernel.Term) {
		g.prove(st, e.Pos, what, f)
		st.assume(f)
	}
	within := func() {
		if !e.Wraps && e.Type.Kind != core.Float {
			claim("the result fits in "+e.Type.Shown(), ranged(out, e.Type))
		}
	}
	shift := func() {
		most := int64(62)
		if e.Type.Kind == core.U64 {
			most = 63
		}
		claim(fmt.Sprintf("the shift is by 0 to %d bits", most), between(0, most, args[1]))
	}
	switch e.Kind {
	case core.Math:
		if e.Type.IsInt() {
			st.assume(ranged(out, e.Type))
		}
	case core.BitAnd, core.BitOr, core.BitXor:
		// The bits above a word are all like the first one of an i64, or 0
		// for a u64, in the operands and so in the result.
		st.assume(ranged(out, e.Type))
	case core.Shl:
		shift()
		within()
	case core.Shr:
		shift()
	case core.Add, core.Sub, core.Mul:
		within()
	case core.Neg:
		if e.Args[0].Kind != core.Num {
			within()
		}
	case core.Div, core.Mod:
		if e.Type.Kind == core.Float {
			break
		}
		if e.Wraps {
			// The product of two words is below 2^128.
			st.assume(ranged(out, e.Type))
			break
		}
		if n := e.Args[1]; n.Kind != core.Num || n.Num.Sign() == 0 {
			claim("the divisor is positive", kernel.Lt(kernel.Num(0), args[1]))
		}
	case core.Fit:
		if n := e.Args[0]; n.Kind != core.Num || !e.Type.Has(n.Num) {
			claim("the value fits in "+e.Type.String(), ranged(out, e.Type))
		}
	case core.Hash:
		st.assume(between(0, math.MaxInt64, out))
	case core.Make:
		g.finished(st, e.Pos, out, e.Type)
		g.lend(st, e, out)
	}
	return out
}

// lend shows that the calls within a nameless function that is made here get smaller,
// if it leads back to the function at hand. All else about it is shown once, apart.
func (g *gen) lend(st *state, e *core.Expr, self *kernel.Term) {
	f := g.prog.Fn(g.prog.Type(e.Type.Name).Lends)
	if f == nil || f.Group != g.fn.Group || g.fn.Lent && !g.making {
		return
	}
	side := st.fork()
	side.env = env{}
	if did := st.env[core.EffectsName]; did != nil {
		side.env[core.EffectsName] = did
	}
	for i, p := range f.Params {
		v := self
		if i > 0 {
			v = g.fresh(p.Name, g.sortOf(p.Type))
		}
		side.env[p.Name], side.env["old "+p.Name] = v, v
		g.learn(side, v, p.Type, g.stored)
	}
	fn, entry, returns, making := g.fn, g.entry, g.returns, g.making
	g.fn, g.entry, g.making = f, maps.Clone(side.env), true
	g.block(f.Body, side, func(*state) {})
	g.fn, g.entry, g.returns, g.making = fn, entry, returns, making
}

// finished shows that what always holds of a type is true of v.
func (g *gen) finished(st *state, pos core.Pos, v *kernel.Term, t *core.Type) {
	for _, f := range g.always(v, t) {
		g.prove(st, pos, "what always holds of "+t.Shown()+" does", f)
		st.assume(f)
	}
}

func (g *gen) builtin(st *state, e *core.Expr) *kernel.Term {
	if g.prog.Leaves(e.Empties()) && e.Name != "send" {
		defer g.didSome(st)
	}
	if e.Name == "wait" {
		return g.wait(st, e)
	}
	if e.Args[0].Type.Kind == core.Coroutine && e.Name == "result" {
		return g.result(st, e)
	}
	if t := e.Args[0].Type; t.IsEnd() && e.Name != "replace" {
		return g.talk(st, e)
	} else if t.Kind == core.Atomic && e.Name != "replace" {
		return g.publish(st, e)
	}
	var v *kernel.Term
	if len(e.Args) > 1 {
		v = g.run(st, e.Args[1])
	}
	if e.Name == "clone" {
		return g.run(st, e.Args[0])
	}
	if e.Name == "swap" {
		w := g.run(st, e.Args[2])
		p := g.place(st, e.Args[0].Args[0])
		g.prove(st, e.Pos, "the index is in range", inRange(p.term, v))
		g.prove(st, e.Pos, "the index is in range", inRange(p.term, w))
		st.assume(inRange(p.term, v), inRange(p.term, w))
		g.write(st, p, kernel.Set(kernel.Set(p.term, v, kernel.At(p.term, w)), w, kernel.At(p.term, v)))
		return nil
	}
	p := g.place(st, e.Args[0].Args[0])
	switch e.Name {
	case core.Turned:
		return nil
	case core.Taken:
		g.prove(st, e.Pos, "the index is in range", inRange(p.term, v))
		out := kernel.At(p.term, v)
		g.learn(st, out, e.Type, g.stored)
		return out
	case "append":
		next := kernel.Concat(p.term, v)
		if v.Op == kernel.OpPush && v.Args[0].Op == kernel.OpEmpty {
			next = kernel.Push(p.term, v.Args[1])
		}
		st.assume(kernel.Le(kernel.Len(next), kernel.Num(maxLen)))
		g.write(st, p, next)
		return nil
	case "clear":
		g.write(st, p, kernel.Empty(p.term.Sort))
		return nil
	case "truncate":
		fits := kernel.And(kernel.Le(kernel.Num(0), v), kernel.Le(v, kernel.Len(p.term)))
		g.prove(st, e.Pos, "so many elements are there", fits)
		st.assume(fits)
		g.write(st, p, kernel.Slice(p.term, kernel.Num(0), v))
		return nil
	case "reserve":
		return nil
	case "push":
		next := kernel.Push(p.term, v)
		st.assume(kernel.Le(kernel.Len(next), kernel.Num(maxLen)))
		g.write(st, p, next)
		return nil
	case "pop":
		last := kernel.Sub(kernel.Len(p.term), kernel.Num(1))
		g.prove(st, e.Pos, "the Vec is not empty", kernel.Le(kernel.Num(0), last))
		out := kernel.At(p.term, last)
		st.assume(kernel.Le(kernel.Num(0), last))
		g.learn(st, out, e.Type, g.stored)
		g.write(st, p, kernel.Slice(p.term, kernel.Num(0), last))
		return out
	case "replace":
		if g.open(e.Args[0].Args[0]) {
			g.finished(st, e.Pos, p.term, e.Type)
		}
		g.write(st, p, v)
		delete(st.due, p.root)
	}
	return p.term
}

// goesOver gives what code finds out or makes by going over a list or a range.
// What it does with one element, whichever that is, is what a promise says of
// it. So the whole is what the promise says of the whole.
func (g *gen) goesOver(st *state, e *core.Expr) *kernel.Term {
	whole, means := e.Means[0], e.Means[1:]
	stored := e.Kind == core.Each && g.sortOf(whole.Type) != g.sortOf(e.Type) // the promise gives what the elements stand for
	bodies := len(e.Args) - 1
	side := st.fork()
	i := g.fresh(e.Name, kernel.Int)
	var x, meant *kernel.Term
	if e.Args[0].Type.IsSeq() {
		list := g.run(st, e.Args[0])
		side = st.fork()
		in := inRange(list, i)
		x, meant = kernel.At(list, i), kernel.At(g.meaning(means[0], st.env), i)
		means = means[1:]
		side.assume(in)
		g.learn(side, x, e.Args[0].Type.Elem, g.stored)
	} else {
		from, to := g.run(st, e.Args[0]), g.run(st, e.Args[1])
		side = st.fork()
		side.assume(kernel.Le(from, i), kernel.Lt(i, to))
		x, meant = i, i
		bodies--
	}
	side.env[e.Name], side.env[means[0].Name] = x, meant
	for k, a := range e.Args[len(e.Args)-bodies:] {
		does := g.run(side, a)
		stands := does
		if stored && k == bodies-1 {
			stands = g.modelled(does, a.Type)
		}
		says := g.meaning(means[k+1], side.env)
		if same := kernel.Eq(stands, says); stands.Key() != says.Key() {
			if does.Sort == kernel.Bool {
				same = kernel.Iff(does, says)
			}
			g.prove(side, a.Pos, "this gives for each element what a promise means by it, for which each function that it calls has to say its answer", same)
		}
		if k < bodies-1 {
			side.assume(does) // the last one is only there for those that pass
		}
	}
	if g.acts(e) {
		g.didSome(st)
	}
	out := g.meaning(whole, st.env)
	if e.Kind == core.Each {
		if stored {
			// The promise gives the list of what the elements stand for, and that says all there is
			// to know of those that the program has.
			made := g.fresh("list", g.sortOf(e.Type))
			st.assume(kernel.Eq(g.modelled(made, e.Type), out))
			out = made
		}
		g.learn(st, out, e.Type, g.stored)
		st.assume(kernel.Le(kernel.Len(out), kernel.Num(maxLen)))
	}
	return out
}

func (g *gen) call(st *state, e *core.Expr) *kernel.Term {
	f := g.prog.Fn(e.Name)
	in, final := g.calls(st, e)
	if g.canTell(f) {
		final[core.EffectsName] = kernel.Empty(g.sortOf(g.prog.Effects))
		if f.Acts != core.Quiet {
			final[core.EffectsName] = g.unknownEffects()
			g.did(st, final[core.EffectsName])
		}
	}
	var result *kernel.Term
	if f.Result.Kind != core.Unit {
		result = g.fresh(f.Name, g.sortOf(f.Result))
		if is := g.exactly(result, g.ensures(f, in, final, result, true)); is != nil && len(is.Free()) == 0 {
			result = is
		}
		g.learn(st, result, f.Result, g.stored)
	}
	for _, c := range g.ensures(f, in, final, result, true) {
		if !e.Spells || !repeats(c.f) {
			st.assume(c.f)
		}
	}
	return result
}

// calls shows that a call may be made. It gives what the parameters are before
// and after it.
func (g *gen) calls(st *state, e *core.Expr) (in, final env) {
	f := g.prog.Fn(e.Name)
	in, final = env{}, env{}
	spots := map[string]spot{}
	for i, p := range f.Params {
		a := e.Args[i]
		switch {
		case f.Proof || p.Ghost:
			in[p.Name] = g.meaning(a, st.env)
		case p.Mode == core.MutRef:
			s := g.place(st, a.Args[0])
			in[p.Name], spots[p.Name] = s.term, s
			if g.open(a.Args[0]) && !(f.Private && p.Name == "self") {
				g.finished(st, a.Pos, s.term, p.Type)
			}
		case f.Private && p.Name == "self" && p.Mode == core.Ref:
			in[p.Name] = g.place(st, a.Args[0]).term
		default:
			in[p.Name] = g.run(st, a)
		}
		final[p.Name] = in[p.Name]
	}
	for _, c := range g.requires(f, in) {
		if c.lasting {
			g.shows(st, e.Pos, c)
			continue
		}
		g.prove(st, e.Pos, fmt.Sprintf("%s (%s)", c.what, c.pos), c.f)
		st.assume(c.f)
	}
	if f.Group == g.fn.Group && f.Decreases != nil && (g.making || !g.fn.Lent) {
		next := g.meanings(f.Decreases, in)
		making := g.making
		g.making = false
		g.prove(st, e.Pos, "the recursion of "+f.Name+" ends"+g.asLarge(append(slices.Clip(g.fn.Params), f.Params...), next), smaller(next, g.rank))
		g.making = making
	}
	if g.anyType && !g.ghost && len(spots) > 0 {
		st.calls = &earlier{st.calls, e.Pos, maps.Clone(st.env)}
	}
	for i, p := range f.Params {
		if p.Mode != core.MutRef {
			continue
		}
		v := g.fresh(p.Name, in[p.Name].Sort)
		if place := called(e.Args[i].Args[0]); place != "" && g.places != nil {
			g.places[v.Name] = place
		}
		if e.Spells {
			if is := g.exactly(v, g.ensures(f, in, final.with(p.Name, v), nil, true)); is != nil {
				v = is
			}
		}
		final[p.Name] = v
		if f.Private && p.Name == "self" {
			g.learn(st, v, p.Type, g.held)
		} else {
			g.learn(st, v, p.Type, g.stored)
		}
		if p.Type.Kind == core.Slice {
			st.assume(kernel.Eq(kernel.Len(v), kernel.Len(in[p.Name])))
		}
		g.write(st, spots[p.Name], v)
	}
	return in, final
}
