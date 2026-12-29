package verify

import (
	"fmt"
	"slices"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/kernel"
)

// A lemma, a law and its proof speak of values that keep the invariants of their types. What
// that asks of whoever uses them is read in their heads: it is about the parameters and the
// elements of a list, whether the proof takes it or not. What they need of the fields of a
// parameter they ask for with require.

// The proof of a generic one is made once, for its type parameters, and whoever uses it for
// particular types has to show what was assumed there. So what is assumed is decided by the
// declared type alone, and the type at hand only says of which values.

// lastingOf says for the parameters of a law or a lemma what follows from their types. Of a
// type parameter it says nothing, since the proof was made for any type.
func (g *gen) lastingOf(ps []core.Param, at env, name string) (out []contract) {
	for _, p := range ps {
		declared := p.Known
		if declared == nil {
			declared = p.Type
		}
		for _, f := range g.lasting(at[p.Name], p.Type, declared, 0) {
			f.what = p.Name + " keeps what always holds of " + p.Type.Shown() + ", as " + name + " asks for"
			out = append(out, f)
		}
	}
	return out
}

func (g *gen) lasting(v *kernel.Term, t, declared *core.Type, depth int) []contract {
	switch {
	case declared.IsSeq():
		return ofEach(v, depth, func(x *kernel.Term) []contract { return g.lasting(x, t.Elem, declared.Elem, depth+1) })
	case declared.Kind == core.Lent:
		return g.lasting(v, t.Elem, declared.Elem, depth)
	case declared.Kind != core.Named || g.prog.Type(declared.Name).Opaque:
		return nil // a type parameter, or a type without invariants
	case t.Kind != core.Named:
		panic(fmt.Sprintf("%s is no %s", t, declared))
	}
	says, at := g.alwaysAt(v, t)
	closed := g.closed(declared)
	if len(says) != len(closed) {
		closed = make([]bool, len(says)) // the declared type is not at hand here, so nothing is left out
	}
	var out []contract
	for i, f := range says {
		if !closed[i] {
			out = append(out, contract{pos: at[i], f: f, lasting: true})
		}
	}
	return out
}

// meantOf says of a parameter that only proofs have what the spec of its type says of all values,
// where an impl stores these in another way. A call shows it of the value that it gives.
func (g *gen) meantOf(v *kernel.Term, p core.Param, name string) (out []contract) {
	t := unlent(p.Type)
	if t.Kind != core.Named || g.prog.Type(t.Name) == nil || g.sortOf(t) != v.Sort {
		return nil
	}
	for _, e := range g.prog.Type(t.Name).Meant {
		f, closed := g.meaning(e, env{"self": v}), false
		f.Calls(func(name string) {
			d := g.prog.Def(name)
			closed = closed || d != nil && d.Opaque
		})
		if !closed {
			out = append(out, contract{pos: e.Pos, f: f, lasting: true, what: p.Name + " keeps what always holds of " + p.Type.Shown() + ", as " + name + " asks for"})
		}
	}
	return out
}

// closed says of each invariant of a type if it is told with a def which other modules know by
// its laws alone, as that a string is text. No proof looks into that, so whoever needs it asks
// for it.
func (g *gen) closed(t *core.Type) (out []bool) {
	for _, f := range g.always(kernel.Var("self", g.sortOf(t)), t) {
		closed := false
		f.Calls(func(name string) {
			d := g.prog.Def(name)
			closed = closed || d != nil && d.Opaque
		})
		out = append(out, closed)
	}
	return out
}

// ofEach says something of all elements of a list.
func ofEach(v *kernel.Term, depth int, says func(*kernel.Term) []contract) (out []contract) {
	each := indexOf("lasting", depth, v)
	for _, c := range says(kernel.At(v, each)) {
		c.f = kernel.Forall(each, kernel.Or(kernel.Not(inRange(v, each)), c.f))
		out = append(out, c)
	}
	return out
}

// openly gives the invariants of a value that are not closed.
func (g *gen) openly(v *kernel.Term, t *core.Type) []contract {
	for t.Kind == core.Lent {
		t = t.Elem
	}
	if t.Kind != core.Named {
		return nil
	}
	return g.lasting(v, t, t, 0)
}

// inside says what the invariants of types say of all that is in a value of code, however deep.
// Of a field that only proofs have it says nothing, because nobody has to show it there, and
// neither of what only one case of a type has. A type that contains itself is looked into once.
func (g *gen) inside(v *kernel.Term, t *core.Type, depth int, within []string) (out []contract) {
	whole := func(v *kernel.Term, t *core.Type, depth int, within []string) []contract {
		return append(g.openly(v, t), g.inside(v, t, depth, within)...)
	}
	switch {
	case t.IsSeq():
		return ofEach(v, depth, func(x *kernel.Term) []contract { return whole(x, t.Elem, depth+1, within) })
	case t.Kind == core.Lent:
		return g.inside(v, t.Elem, depth, within)
	case t.Kind != core.Named || slices.Contains(within, t.Name):
		return nil
	}
	d := g.prog.Type(t.Name)
	if d.Mixed || d.Opaque {
		return nil // proofs do not know which of several types it is
	}
	if g.hides(v, t) {
		within = append(slices.Clip(within), t.Name)
		for _, p := range g.showsOf(v, t) {
			out = append(out, whole(p.v, p.t, depth, within)...)
		}
		return out
	}
	cases := d.Logic
	if t.Spec != "" && d.Machine != nil {
		cases = d.Machine
	}
	if len(cases) != 1 {
		return nil
	}
	within = append(slices.Clip(within), t.Name)
	for i, f := range cases[0].Fields {
		if !f.Ghost {
			out = append(out, whole(g.fieldOf(v, t, 0, i, f.Type), f.Type, depth, within)...)
		}
	}
	return out
}

// shows proves for a call what follows from the types of its parameters.
func (g *gen) shows(st *state, pos core.Pos, c contract) {
	if st.has(c.f) {
		return
	}
	at := st.fork()
	at.hyps, at.lasting = slices.Concat(st.hyps, st.lasting), nil
	g.prove(at, pos, fmt.Sprintf("%s (%s)", c.what, c.pos), c.f)
	st.lasting = append(st.lasting, c.f)
}
