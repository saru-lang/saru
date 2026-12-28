package verify

import (
	"slices"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/kernel"
)

// To the program, two values of a type that stands for something else are equal if what they
// stand for is. It finds that out by the fields that represents is made of. So what it finds
// is no news of the other fields, and a promise about what is equal is right of the types that
// it was not proved for. Where represents computes something, the program compares all that is
// stored, and from that follows what the values stand for, but not the other way round.

// equal says what is known if the program compares two values.
func (g *gen) equal(st *state, e *core.Expr, a, b *kernel.Term) *kernel.Term {
	t, u := e.Args[0].Type, e.Args[1].Type
	if !g.prog.Tells(t) && !g.prog.Tells(u) {
		return same(a, b) // all that is stored counts
	}
	if g.prog.Unclear(t) == nil && g.prog.Meaning(t) != nil && g.prog.Meaning(u) != nil {
		return same(g.modelled(a, t), g.modelled(b, u))
	}
	is := g.fresh("equal", kernel.Bool)
	st.assume(kernel.Implies(is, kernel.And(g.agree(a, b, t, u, nil)...)))
	if core.Same(t.Logic(), u.Logic()) {
		st.assume(kernel.Implies(same(a, b), is))
	}
	return is
}

// agree lists what is true of two values that the program finds equal. Of a type that only
// code has nothing says what it stands for, so this goes through its parts. It leaves out the
// parts of a value within one of the same type, and those of a list.
func (g *gen) agree(a, b *kernel.Term, t, u *core.Type, within []string) (out []*kernel.Term) {
	for t.Kind == core.Lent {
		t = t.Elem
	}
	for u.Kind == core.Lent {
		u = u.Elem
	}
	if !g.prog.Tells(t) && !g.prog.Tells(u) {
		return []*kernel.Term{same(a, b)}
	}
	if g.prog.Meaning(t) != nil && g.prog.Meaning(u) != nil {
		return []*kernel.Term{same(g.modelled(a, t), g.modelled(b, u))}
	}
	if t.IsSeq() {
		return []*kernel.Term{kernel.Eq(kernel.Len(a), kernel.Len(b))}
	}
	if t.Kind != core.Named || t.Name != u.Name || slices.Contains(within, t.Name) {
		return nil
	}
	within = append(slices.Clip(within), t.Name)
	d := g.prog.Type(t.Name)
	for i, v := range d.Machine {
		var parts []*kernel.Term
		for k, f := range v.Fields {
			if !f.Ghost {
				parts = append(parts, g.agree(g.part(a, t, i, k, f.Type), g.part(b, t, i, k, f.Type), f.Type, f.Type, within)...)
			}
		}
		if d.Struct {
			return parts
		}
		out = append(out, kernel.Iff(g.is(a, t, i), g.is(b, t, i)), kernel.Implies(g.is(a, t, i), kernel.And(parts...)))
	}
	return out
}
