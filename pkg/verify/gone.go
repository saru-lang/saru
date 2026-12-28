package verify

import (
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/kernel"
)

// left adds what is done when these variables are given up.
func (g *gen) left(st *state, names []string) {
	for _, n := range names {
		root, fields, t := g.prog.Part(g.fn, n)
		if !g.prog.Leaves(t) {
			continue
		}
		v, of := st.env[root], g.fn.Locals[root].Type
		if v == nil {
			g.didSome(st)
			continue
		}
		for _, i := range fields {
			f := g.prog.Type(of.Name).Machine[0].Fields[i]
			if g.liftedAs(of) != nil {
				v, of = g.partGone(v, of, 0, i, f), f.Type
				continue
			}
			v, of = g.part(v, of, 0, i, f.Type), f.Type
		}
		g.gone(st, t, v, nil)
	}
}

// leavesTrace says that the function at hand has to know what giving up a value of type t does.
func (g *gen) leavesTrace(t *core.Type) bool {
	return !g.ghost && g.canTell(g.fn) && asksForEffects(g.fn) && g.prog.Leaves(t)
}

// gone adds what is done when v is given up: by its drop, and then for its parts in
// their order. Nothing is known where the number of parts is not, as with a list that may
// have some, or their type. The types in within are those that v is a part of.
func (g *gen) gone(st *state, t *core.Type, v *kernel.Term, within []string) {
	if !g.leavesTrace(t) {
		return
	}
	d := g.prog.Type(t.Name)
	if f := g.prog.Fn(t.Name + "." + core.GivenUp); f != nil && v != nil {
		// Those that implement the interface rest on their own drop, so within one it says nothing.
		knows := g.fn != f && !g.prog.InDrop(g.fn)
		if d.Opaque {
			g.leaving(st, f, v, v, knows)
			return
		}
		if knows && !slices.Contains(within, t.Name) {
			g.asPromised(st, f, t, v, within)
			return
		}
	}
	g.parted(st, t, v, within)
}

// parted adds what is done when v is given up by going through it.
func (g *gen) parted(st *state, t *core.Type, v *kernel.Term, within []string) {
	d := g.prog.Type(t.Name)
	if t.IsSeq() && v != nil { // what is empty gives up nothing
		g.perhaps(st, kernel.Not(kernel.Eq(kernel.Len(v), kernel.Num(0))), func(side *state) { g.did(side, g.unknownEffects()) })
		return
	}
	if t.Kind != core.Named || v == nil || d.Opaque || d.Machine == nil || slices.Contains(within, t.Name) {
		g.did(st, g.unknownEffects())
		return
	}
	within = append(slices.Clone(within), t.Name)
	if d.Shared { // the last owner gives up what is shared, and nobody knows which one that is
		g.perhaps(st, g.fresh("isLast", kernel.Bool), func(side *state) {
			g.gone(side, t.Args[0], g.part(v, t, 0, 0, t.Args[0]), within)
		})
		return
	}
	if f := g.prog.Fn(d.Drop); f != nil {
		self := f.Params[0]
		after := v
		if self.Mode == core.MutRef {
			after = g.fresh(self.Name, g.sortOf(t))
		}
		if f.Acts != core.Quiet {
			// What a drop promises rests on it when it gives up such a value itself.
			g.leaving(st, f, v, after, !g.prog.MayRun(t, g.fn))
		}
		v = after
	}
	for i, m := range d.Machine {
		if !slices.ContainsFunc(m.Fields, func(f core.Param) bool { return !f.Ghost && f.Mode != core.Ref && g.prog.Leaves(f.Type) }) {
			continue
		}
		parts := func(st *state) {
			for k, f := range m.Fields {
				if !f.Ghost && f.Mode != core.Ref {
					g.gone(st, f.Type, g.partGone(v, t, i, k, f), within)
				}
			}
		}
		switch {
		case d.Struct || v.Op == kernel.OpCon && v.Variant == i:
			parts(st)
		case v.Op != kernel.OpCon:
			g.perhaps(st, g.is(v, t, i), parts)
		}
	}
}

// asPromised adds what is done when v is given up, with what the interface promises of
// that. A type with many parts that may be there or not is known by it at once. It may be
// trusted because it rests on parts of the value alone: where two types hold each other, each
// takes for known what holds of a smaller value, and no drop takes its own promise for known.
func (g *gen) asPromised(st *state, f *core.Fn, t *core.Type, v *kernel.Term, within []string) {
	before := st.env[core.EffectsName]
	st.env[core.EffectsName] = kernel.Empty(g.sortOf(g.prog.Effects))
	g.parted(st, t, v, within)
	did := st.env[core.EffectsName]
	st.env[core.EffectsName] = before
	g.did(st, did)
	if did.Op == kernel.OpEmpty || did.Op == kernel.OpPush {
		return // that says it all
	}
	for _, c := range g.ensures(f, env{f.Params[0].Name: v}, env{f.Params[0].Name: v, core.EffectsName: did}, nil, true) {
		st.assume(c.f)
	}
}

// partGone gives a field of v, which ends with it. Of a veiled value only what it stands for is
// known. So a field that shows a part of that is this part, and of a list this has as many
// elements, which is all that is asked of one. Any other field may be whatever its type allows.
func (g *gen) partGone(v *kernel.Term, t *core.Type, variant, index int, f core.Param) *kernel.Term {
	if g.liftedAs(t) != nil { // a claim has the parts of its body in place of the fields
		return g.fresh(f.Name, g.sortOf(f.Type))
	}
	if !g.veiled(t) {
		return g.part(v, t, variant, index, f.Type)
	}
	for _, p := range g.showsOf(v, t) {
		if p.field == index && (f.Type.IsSeq() || p.v.Sort == g.sortOf(f.Type)) {
			return p.v
		}
	}
	return g.fresh(f.Name, g.sortOf(f.Type))
}

// perhaps adds what is done only when something holds. What was done before stands ahead of
// all cases, so that a claim about the whole list does not have to go through each case of
// each value.
func (g *gen) perhaps(st *state, when *kernel.Term, does func(*state)) {
	side := st.fork()
	side.assume(when)
	none := kernel.Empty(g.sortOf(g.prog.Effects))
	side.env[core.EffectsName] = none
	does(side)
	did := side.env[core.EffectsName]
	if did.Op == kernel.OpIte && did.Args[2].Op == kernel.OpEmpty { // one condition is less to go through than two
		did = kernel.Ite(kernel.And(when, did.Args[0]), did.Args[1], none)
	} else {
		did = choose(when, did, none)
	}
	g.did(st, did)
	st.gains(when, side)
}

// leaving adds the effects of f, which gives up v, with what f promises of them if that may
// be taken for true.
func (g *gen) leaving(st *state, f *core.Fn, v, after *kernel.Term, knows bool) {
	did, self := g.unknownEffects(), f.Params[0].Name
	if !knows {
		g.did(st, did)
		return
	}
	final := env{self: after, core.EffectsName: did}
	claims := g.ensures(f, env{self: v}, final, nil, true)
	if is := g.exactly(did, claims); is != nil {
		g.did(st, is)
		final[core.EffectsName] = is
		claims = g.ensures(f, env{self: v}, final, nil, true)
	} else {
		g.did(st, did)
	}
	for _, c := range claims {
		st.assume(c.f)
	}
}

// promiseOf names a promise of f. One about giving up a value rests on the fields that do
// something then, which whoever wrote the type does not see in any code.
func (g *gen) promiseOf(f *core.Fn) string {
	if !strings.HasSuffix(f.Name, "."+core.GivenUp) || f.Extern {
		return "a promise of " + f.Name
	}
	self := f.Params[0].Type
	var fields []string
	for _, v := range g.prog.Type(self.Name).Machine {
		for _, p := range v.Fields {
			if !p.Ghost && g.prog.Leaves(p.Type) {
				fields = append(fields, p.Name+": "+p.Type.Shown())
			}
		}
	}
	if len(fields) == 0 {
		return "a promise of " + f.Name
	}
	return "giving up a " + self.Shown() + " with its " + strings.Join(fields, " and its ") + " does what its interface promises of drop"
}

// asksForEffects says that f promises something of its effects, or that its proofs speak of
// them. In any other function they are unknown from the start, so what is done when values
// are given up need not be added.
func asksForEffects(f *core.Fn) bool {
	reads := func(e *core.Expr) bool { return e != nil && e.Reads(core.EffectsName) }
	var in func(b []*core.Stmt) bool
	in = func(b []*core.Stmt) bool {
		return slices.ContainsFunc(b, func(s *core.Stmt) bool {
			return reads(s.Expr) || reads(s.Place) || slices.ContainsFunc(s.Invariants, reads) || slices.ContainsFunc(s.Decreases, reads) ||
				in(s.Then) || in(s.Else) || in(s.Runs) || slices.ContainsFunc(s.Arms, func(a *core.Arm) bool { return in(a.Body) })
		})
	}
	return slices.ContainsFunc(f.Ensures, reads) || f.Implements != nil && slices.ContainsFunc(f.Implements.Checks, reads) || in(f.Body)
}
