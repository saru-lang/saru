package verify

import (
	"maps"
	"math/big"
	"slices"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/kernel"
)

// narrow says that the elements of sequences such as bytes stay within their type, for those that
// the goal compares with something. Code that reads one learns it from the read, and this is for
// proofs. The sequence may be a variable, or anything that is stored in one: a field, an element of
// a list, what an Option holds. Of a part that is there only sometimes, such as an element behind
// the end of its list, it says nothing, since each claim has where it is there as its condition.
func (g *gen) narrow(st *state, goal *kernel.Term) []*kernel.Term {
	n := &narrowing{g: g, st: st, given: map[int]bool{}, been: map[int]bool{}, bound: map[string]*kernel.Term{}}
	n.within(goal, true)
	return n.out
}

type narrowing struct {
	g  *gen
	st *state
	// types has the types that the variables of code, and what they show, are stored with, once
	// somebody asked.
	types map[int]*core.Type
	given map[int]bool
	// bound has the variables of the quantifiers that the term at hand is in.
	bound map[string]*kernel.Term
	// been has the truths that within went through below the same quantifiers.
	been map[int]bool
	out  []*kernel.Term
}

// know finds the types of the variables.
func (n *narrowing) know() {
	if n.types != nil {
		return
	}
	n.types = map[int]*core.Type{}
	for _, name := range slices.Sorted(maps.Keys(n.st.env)) { // two names of one value may give it two types
		if t := n.g.fn.Locals[name].Type; t != nil {
			n.has(n.st.env[name], t)
		}
	}
}

func (n *narrowing) has(v *kernel.Term, t *core.Type) {
	for t.Kind == core.Lent {
		t = t.Elem
	}
	if n.types[v.Key()] == nil || narrowed(t) != nil {
		n.types[v.Key()] = t
	}
	if t.Kind != core.Named || n.g.liftedAs(t) != nil || n.g.prog.Type(t.Name).Mixed {
		return
	}
	if n.g.hides(v, t) {
		n.g.ofShown(v, t, func(part *kernel.Term, of *core.Type) []*kernel.Term {
			if part.Key() == v.Key() {
				delete(n.types, v.Key()) // a Map stands for the list that it stores
			}
			n.has(part, of)
			return nil
		})
	} else if d := n.g.prog.Type(t.Name); d.Struct && d.Machine != nil {
		for i, f := range d.Machine[0].Fields {
			if !f.Ghost {
				n.has(n.g.fieldOf(v, t, 0, i, f.Type), f.Type)
			}
		}
	}
}

// narrowed gives the largest element of a sequence with elements of so few bits, or nil.
func narrowed(t *core.Type) *big.Int {
	if t.IsSeq() && t.Elem.Unsigned() > 0 {
		return t.Elem.Most()
	}
	return nil
}

// typeOf gives the type that a part of a variable of code is stored with, and what has to be true for
// that part to be there. It gives nil for anything else.
func (n *narrowing) typeOf(v *kernel.Term) (t *core.Type, there []*kernel.Term) {
	if t := n.types[v.Key()]; t != nil {
		return t, nil
	}
	switch v.Op {
	case kernel.OpSlice:
		return n.typeOf(v.Args[0]) // its elements are some of that list, whatever its ends are
	case kernel.OpAt:
		if t, there = n.typeOf(v.Args[0]); t == nil || !t.IsSeq() {
			return nil, nil
		}
		t, there = t.Elem, append(there, inRange(v.Args[0], v.Args[1]))
	case kernel.OpField:
		of := v.Args[0]
		if x := n.givenBy(of, v); x != nil {
			t, there = n.typeOf(x)
			return t, append(there, hasTag(of, v.Variant))
		}
		if t, there = n.typeOf(of); t == nil || t.Kind != core.Named || n.g.liftedAs(t) != nil || n.g.hides(of, t) || n.g.meant(of, t) || n.g.thin(t) {
			return nil, nil
		}
		d := n.g.prog.Type(t.Name)
		if d.Mixed || d.Machine == nil || v.Variant >= len(d.Machine) || v.Index >= len(d.Machine[v.Variant].Fields) {
			return nil, nil
		}
		f := d.Machine[v.Variant].Fields[v.Index]
		if f.Ghost || n.g.sortOf(f.Type) != v.Sort {
			return nil, nil
		}
		if t = f.Type; len(d.Machine) > 1 {
			there = append(there, hasTag(of, v.Variant))
		}
	default:
		return nil, nil
	}
	for t.Kind == core.Lent {
		t = t.Elem
	}
	return t, there
}

// givenBy gives what a field of the result of a call is by what the function means, such as m[i].value
// for m.get(k).value, if only one way through it gives the case that has the field.
func (n *narrowing) givenBy(call, field *kernel.Term) *kernel.Term {
	d := n.g.env.Defs[call.Name]
	if call.Op != kernel.OpApp || d == nil || d.Body == nil || len(d.Params) != len(call.Args) {
		return nil
	}
	var made []*kernel.Term
	var ends func(t *kernel.Term) bool
	ends = func(t *kernel.Term) bool {
		if t.Op == kernel.OpIte {
			return ends(t.Args[1]) && ends(t.Args[2])
		}
		if t.Op == kernel.OpCon && t.Variant == field.Variant {
			made = append(made, t.Args[field.Index])
		}
		return t.Op == kernel.OpCon
	}
	if !ends(d.Body) || len(made) != 1 {
		return nil
	}
	in := map[string]*kernel.Term{}
	for i, p := range d.Params {
		in[p.Name] = call.Args[i]
	}
	return made[0].Subst(in)
}

// within looks for the elements that a truth compares, also in what a def says that only asks
// something of its arguments, as isText(b) does.
func (n *narrowing) within(f *kernel.Term, opens bool) {
	if len(f.Args) == 0 || n.been[f.Key()] {
		return
	}
	n.been[f.Key()] = true
	switch f.Op {
	case kernel.OpForall:
		v := f.Args[0]
		outer, been := n.bound[v.Name], n.been
		n.bound[v.Name], n.been = v, map[int]bool{}
		n.within(f.Args[1], opens)
		n.bound[v.Name], n.been = outer, been
	case kernel.OpAnd, kernel.OpOr, kernel.OpNot, kernel.OpLe, kernel.OpAdd:
		for _, a := range f.Args {
			n.within(a, opens)
		}
	case kernel.OpApp:
		d := n.g.env.Defs[f.Name]
		if !opens || f.Sort != kernel.Bool || d == nil || d.Body == nil || d.Body.Op != kernel.OpForall {
			return
		}
		at := map[string]*kernel.Term{}
		for i, p := range d.Params {
			at[p.Name] = f.Args[i]
		}
		n.within(d.Body.Subst(at), false)
	case kernel.OpAt:
		n.says(f)
	}
}

func (n *narrowing) says(at *kernel.Term) {
	if at.Sort != kernel.Int {
		return
	}
	n.know()
	list, i := at.Args[0], at.Args[1]
	t, there := n.typeOf(list)
	if t == nil {
		return
	}
	most := narrowed(t)
	if most == nil {
		return
	}
	any := n.isAny(at)
	if any {
		i = kernel.Var("#each", kernel.Int)
	}
	conditions := []*kernel.Term{kernel.Not(inRange(list, i))}
	for _, c := range there {
		conditions = append(conditions, kernel.Not(c))
	}
	f := kernel.Or(append(conditions, upTo(most, kernel.At(list, i)))...)
	if any {
		f = kernel.Forall(i, f)
	}
	for _, name := range slices.Sorted(maps.Keys(f.Free())) {
		if v := n.bound[name]; v != nil { // it is about any of a list too
			f = kernel.Forall(v, f)
		}
	}
	if !n.given[f.Key()] {
		n.given[f.Key()] = true
		n.out = append(n.out, f)
	}
}

// isAny says that a term speaks of any value of which a quantifier around it does.
func (n *narrowing) isAny(t *kernel.Term) bool {
	for name := range t.Free() {
		if n.bound[name] != nil {
			return true
		}
	}
	return false
}
