package verify

import (
	"fmt"

	"github.com/saltbo/attest/pkg/core"
	"github.com/saltbo/attest/pkg/kernel"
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
	case core.Field:
		p := g.place(st, e.Args[0])
		t := field(p.term, 0, e.Index, sortOf(e.Type))
		st.assume(g.stored(t, e.Type)...)
		return spot{p.root, append(p.path[:len(p.path):len(p.path)], hop{field: e.Index}), t}
	}
	p := g.place(st, e.Args[0])
	i := g.run(st, e.Args[1])
	g.prove(st, e.Pos, "the index is in range", inRange(p.term, i))
	t := kernel.At(p.term, i)
	st.assume(g.stored(t, e.Type)...)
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
		return g.place(st, e).term
	case core.Len:
		return kernel.Len(g.place(st, e.Args[0]).term)
	case core.Is:
		return hasTag(g.place(st, e.Args[0]).term, e.Variant)
	case core.And, core.Or:
		a := g.run(st, e.Args[0])
		when := a
		if e.Kind == core.Or {
			when = kernel.Not(a)
		}
		side := st.fork()
		side.assume(when)
		from := len(side.hyps)
		b := g.run(side, e.Args[1])
		for _, h := range side.hyps[from:] {
			st.assume(kernel.Implies(when, h))
		}
		if e.Kind == core.And {
			return kernel.And(a, b)
		}
		return kernel.Or(a, b)
	case core.Call:
		return g.call(st, e)
	case core.Builtin:
		return g.builtin(st, e)
	}
	args := make([]*kernel.Term, len(e.Args))
	for i, a := range e.Args {
		args[i] = g.run(st, a)
	}
	out := g.apply(e, args, st.env)
	claim := func(what string, f *kernel.Term) {
		g.prove(st, e.Pos, what, f)
		st.assume(f)
	}
	switch e.Kind {
	case core.Add, core.Sub, core.Mul:
		claim("arithmetic stays within i64", machineInt(out))
	case core.Neg:
		if e.Args[0].Kind != core.Num {
			claim("arithmetic stays within i64", machineInt(out))
		}
	case core.Div, core.Mod:
		claim("the dividend is not negative", kernel.Le(kernel.Num(0), args[0]))
		if n := e.Args[1]; n.Kind != core.Num || n.Num.Sign() == 0 {
			claim("the divisor is positive", kernel.Lt(kernel.Num(0), args[1]))
		}
	case core.Fit:
		if n := e.Args[0]; n.Kind != core.Num || n.Num.BitLen() > 8 {
			claim("the value fits in u8", between(0, 255, out))
		}
	}
	return out
}

func (g *gen) builtin(st *state, e *core.Expr) *kernel.Term {
	var v *kernel.Term
	if len(e.Args) > 1 {
		v = g.run(st, e.Args[1])
	}
	p := g.place(st, e.Args[0].Args[0])
	switch e.Name {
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
		st.assume(g.stored(out, e.Type)...)
		g.write(st, p, kernel.Slice(p.term, kernel.Num(0), last))
		return out
	case "replace":
		g.write(st, p, v)
	}
	return p.term
}

func (g *gen) call(st *state, e *core.Expr) *kernel.Term {
	f := g.prog.Fn(e.Name)
	in, final := env{}, env{}
	spots := map[string]spot{}
	for i, p := range f.Params {
		a := e.Args[i]
		switch {
		case f.Proof:
			in[p.Name] = g.meaning(a, st.env)
		case a.Kind == core.Borrow:
			s := g.place(st, a.Args[0])
			in[p.Name] = s.term
			if p.Mode == core.MutRef {
				spots[p.Name] = s
			}
		default:
			in[p.Name] = g.run(st, a)
		}
		final[p.Name] = in[p.Name]
	}
	for _, c := range g.requires(f, in) {
		g.prove(st, e.Pos, fmt.Sprintf("%s (%s)", c.what, c.pos), c.f)
		st.assume(c.f)
	}
	if f.Group == g.fn.Group && f.Decreases != nil {
		next := g.meanings(f.Decreases, in)
		g.prove(st, e.Pos, "the recursion of "+f.Name+" ends", smaller(next, g.rank))
	}
	for _, p := range f.Params {
		if p.Mode != core.MutRef {
			continue
		}
		v := g.fresh(p.Name, in[p.Name].Sort)
		final[p.Name] = v
		st.assume(g.stored(v, p.Type)...)
		if p.Type.Kind == core.Slice {
			st.assume(kernel.Eq(kernel.Len(v), kernel.Len(in[p.Name])))
		}
		g.write(st, spots[p.Name], v)
	}
	var result *kernel.Term
	if f.Result.Kind != core.Unit {
		result = g.fresh(f.Name, sortOf(f.Result))
		st.assume(g.stored(result, f.Result)...)
	}
	for _, c := range g.ensures(f, in, final, result) {
		st.assume(c.f)
	}
	return result
}
