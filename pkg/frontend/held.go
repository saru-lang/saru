package frontend

import (
	"maps"
	"slices"

	"github.com/saru-lang/saru/pkg/core"
)

// What a type says of its values is worth something only as far as code holds
// it. A struct may stand for what exists only in proofs, such as all that a hash
// has taken in, but nothing shows then that the code has done anything with it.
// So the type has to say which of its fields are of that kind, where those who
// rely on it read it.

// standing is a struct and the value that it says it stands for.
type standing struct {
	means *core.Expr
	of    *core.TypeDecl
}

// held refuses a struct if a field of the value that it stands for comes from
// what exists only in proofs and is not marked so.
func (c *checker) held() {
	for _, n := range slices.Sorted(maps.Keys(c.standing)) {
		s := c.standing[n]
		if s.means.Kind == core.Make {
			for i, f := range c.prog.Type(s.means.Type.Name).Logic[s.means.Variant].Fields {
				if !f.Ghost && c.fromProof(s.means.Args[i], nil) {
					unheld(s.of.Pos, f.Name, s.means.Type.Name)
				}
			}
		} else if c.fromProof(s.means, nil) {
			core.Fail(s.of.Pos, "proof-field", "%s stands for what exists only in proofs; let it stand for a type with a field for that, marked as in type NAME(proof items: List[int])", s.of.Name)
		}
	}
}

func unheld(pos core.Pos, field, name string) {
	core.Fail(pos, "proof-field", "the field %s of %s comes from what exists only in proofs, so no code needs to hold it; its type has to say so, as in proof %s: ..., or the struct has to store it", field, name, field)
}

// fromProof says whether the value of e depends on what exists only in proofs,
// beyond what the type of e itself marks. bound has the names in e that do.
func (c *checker) fromProof(e *core.Expr, bound map[string]bool) bool {
	switch e.Kind {
	case core.Var:
		return bound[e.Name]
	case core.Model:
		return c.fromProof(e.Args[0], bound)
	case core.Field:
		return c.marked(e.Args[0].Type, e.Variant, e.Index) || c.fromProof(e.Args[0], bound)
	case core.Index:
		return c.fromProof(e.Args[0], bound) || c.uses(e.Args[1], bound)
	case core.SliceOf:
		return c.fromProof(e.Args[0], bound) || slices.ContainsFunc(e.Args[1:], func(a *core.Expr) bool { return c.uses(a, bound) })
	case core.Make:
		for i, f := range c.prog.Type(e.Type.Name).Logic[e.Variant].Fields {
			if !f.Ghost && c.fromProof(e.Args[i], bound) {
				return true
			}
		}
		return false
	case core.Cond:
		return c.uses(e.Args[0], bound) || c.fromProof(e.Args[1], bound) || c.fromProof(e.Args[2], bound)
	case core.LetIn:
		in := copied(bound)
		in[e.Name] = c.fromProof(e.Args[0], bound)
		return c.fromProof(e.Args[1], in)
	case core.Case:
		if c.fromProof(e.Args[0], bound) {
			return true
		}
		return slices.ContainsFunc(e.Arms, func(a *core.Arm) bool {
			in := copied(bound)
			for i, n := range a.Binds {
				in[n] = c.marked(e.Args[0].Type, a.Variant, i)
			}
			return c.fromProof(a.Result, in)
		})
	}
	if e.Kind == core.Call {
		// What a list stands for is a call, where that of another value is a Model.
		list := e.Args[max(len(e.Args)-1, 0):]
		if len(list) > 0 && list[0].Type.IsSeq() {
			if means := c.prog.Meaning(list[0].Type); means != nil && means.Name == e.Name {
				return c.fromProof(list[0], bound)
			}
		}
	}
	return e.Kind == core.Call && c.asksProof(e.Name, map[string]bool{}) || slices.ContainsFunc(e.Args, func(a *core.Expr) bool { return c.uses(a, bound) })
}

// asksProof says whether a def rests on what an interface promises for proofs
// alone.
func (c *checker) asksProof(def string, seen map[string]bool) bool {
	if seen[def] {
		return false
	}
	seen[def] = true
	return c.proofOnly[def] || slices.ContainsFunc(c.calls[def], func(n string) bool { return c.asksProof(n, seen) })
}

func copied(bound map[string]bool) map[string]bool {
	out := map[string]bool{}
	maps.Copy(out, bound)
	return out
}

// uses says whether something that is made of all of e may depend on what
// exists only in proofs.
func (c *checker) uses(e *core.Expr, bound map[string]bool) bool {
	return c.fromProof(e, bound) || c.hides(e.Type, map[string]bool{})
}

// marked says whether a field of a type exists only in proofs.
func (c *checker) marked(t *core.Type, variant, field int) bool {
	d := c.prog.Type(t.Logic().Name)
	return d != nil && variant < len(d.Logic) && field < len(d.Logic[variant].Fields) && d.Logic[variant].Fields[field].Ghost
}

// hides says whether a value of type t has a part that exists only in proofs.
func (c *checker) hides(t *core.Type, seen map[string]bool) bool {
	if t == nil {
		return false
	}
	t = t.Logic()
	if t.Elem != nil {
		return c.hides(t.Elem, seen)
	}
	if t.Kind != core.Named || seen[t.Name] {
		return false
	}
	seen[t.Name] = true
	d := c.prog.Type(t.Name)
	if d == nil {
		return false
	}
	return slices.ContainsFunc(d.Logic, func(v core.Variant) bool {
		return slices.ContainsFunc(v.Fields, func(f core.Param) bool { return f.Ghost || c.hides(f.Type, seen) })
	})
}
