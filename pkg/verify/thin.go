package verify

import (
	"fmt"
	"maps"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/kernel"
)

// sameness says which types are one to proofs, although code stores a value of the one in
// another way than promises see it. What it finds is trusted, and this is why it holds.
//
// A type is thin if it has one case with one field, and that is all there is to say of it: no
// invariant, no drop, no field for proofs alone, and what it stands for is what is in that
// field, or in the field of that, and so on. A Shared is thin as well. For each value of the
// field there is one of the type and the other way round, so to call both by one name changes
// nothing that a proof can speak of: the parts, the cases, and what is equal, which the program
// finds out by comparing the parts. A method that a type has of its own is called by its name,
// so it stays that of the type.
//
// A type of code and the one that it stands for are the same if they have the same cases with
// the same fields, after the thin ones are left out. All are taken for that at first, and what
// turns out to differ is taken out until nothing changes, as a type may contain itself. What is
// left is one type written twice.
//
// Only size can tell a thin value from its field, as the first is larger by a step. So a type is
// neither if anything that a proof can go by speaks of the size of a value that has one of it
// within: see measured. The sizes that are spoken of are then what they would be if no type were
// thin, and all else that is said is true of the values themselves, whichever way they are seen.
// That matters where it was proved for all types at once or with the library, and so without
// knowing what is thin here. Only a decreases line may measure any value. It shows of a recursion
// that it ends, which it does or does not, whatever proofs take its values for.
type sameness struct {
	thin  map[string]*core.Type // the type of the only field
	model map[string]*core.Type // what the types stand for that are the same as that
	// unlike has those that are thin and whose field stands for a value of another type than it has itself.
	unlike map[string]bool
	// lists has the defs that say what each element of a list stands for.
	lists map[string]bool
	// concerned has the sorts of all these and of what they stand for.
	concerned map[kernel.Sort]bool
	// One def is enough for all that do the same now. names has one for each thing that defs
	// do, and other the one to take in place of another.
	names, other map[string]string
}

// sameIn finds these types, or gives nil if a program has none.
func sameIn(prog *core.Program) *sameness {
	s := &sameness{thin: map[string]*core.Type{}, model: map[string]*core.Type{}, unlike: map[string]bool{}, lists: map[string]bool{}, concerned: map[kernel.Sort]bool{}, names: map[string]string{}, other: map[string]string{}}
	for _, t := range prog.Types {
		of := &core.Type{Kind: core.Named, Name: t.Name}
		for { // of a list of these, of a list of such lists, and so on
			of = &core.Type{Kind: core.List, Elem: of}
			m := prog.Meaning(of)
			if m == nil {
				break
			}
			s.lists[m.Name] = true
		}
	}
	for _, t := range prog.Types {
		if !onlyParts(t) {
			continue
		}
		switch {
		case onlyField(t) && (t.Shared || t.Struct && t.Model != nil && s.standsForField(prog, t.Model)):
			s.thin[t.Name] = t.Logic[0].Fields[0].Type
		case !t.Shared && t.Model != nil && s.standsPartByPart(t):
			s.model[t.Name] = t.Model.Type
		}
	}
	if len(s.thin)+len(s.model) == 0 {
		return nil
	}
	for name := range measured(prog) {
		delete(s.thin, name)
		delete(s.model, name)
	}
	thin := maps.Clone(s.thin)
	maps.DeleteFunc(thin, func(name string, of *core.Type) bool { return s.endless(of, []string{name}) })
	s.thin = thin
	for again := true; again; {
		again = false
		for _, t := range prog.Types {
			if s.has(t.Name) && !s.agrees(prog, t) {
				delete(s.thin, t.Name)
				delete(s.model, t.Name)
				again = true
			}
		}
	}
	for _, t := range prog.Types {
		if s.thin[t.Name] != nil && t.Model != nil && s.sort(s.thin[t.Name]) != s.sort(t.Model.Type) {
			s.unlike[t.Name] = true
		} else if t.Model != nil && s.has(t.Name) {
			s.concerned[kernel.Sort(t.Name)], s.concerned[s.sort(t.Model.Type)] = true, true
		}
	}
	if len(s.concerned) == 0 {
		return nil
	}
	return s
}

// onlyParts says that there is nothing to know of a type but what its values are made of.
func onlyParts(t *core.TypeDecl) bool {
	return !t.Opaque && !t.Mixed && len(t.Always) == 0 && t.Drop == "" && len(t.Logic) > 0
}

// measured gives the types of the values whose size something speaks of, in what it promises or
// gives, and of all that such a value has within.
func measured(prog *core.Program) map[string]bool {
	out, seen := map[string]bool{}, map[string]bool{}
	var within func(t *core.Type)
	within = func(t *core.Type) {
		if t == nil || seen[t.String()] {
			return
		}
		seen[t.String()] = true
		if within(t.Elem); t.Kind != core.Named {
			return
		}
		out[t.Name] = true
		if d := prog.Type(t.Name); d != nil {
			for _, v := range d.Logic {
				for _, f := range v.Fields {
					within(f.Type)
				}
			}
		}
	}
	var read func(es ...*core.Expr)
	read = func(es ...*core.Expr) {
		for _, e := range es {
			if e == nil {
				continue
			}
			if e.Kind == core.Size {
				within(e.Args[0].Type)
			}
			read(e.Args...)
			for _, a := range e.Arms {
				read(a.Result)
			}
		}
	}
	spec := func(s *core.Spec) {
		read(slices.Concat(s.Requires, s.Checks, []*core.Expr{s.Returns})...)
	}
	fn := func(f *core.Fn) {
		if read(slices.Concat(f.Requires, f.Ensures)...); f.Implements != nil {
			spec(f.Implements)
		}
	}
	for _, t := range prog.Types {
		read(append(slices.Clip(t.Always), t.Model)...)
	}
	for _, d := range prog.Defs {
		read(slices.Concat(d.Requires, d.Checks, []*core.Expr{d.Body})...)
		for _, l := range d.Lemmas {
			fn(l.Fn)
		}
	}
	for _, f := range prog.Fns {
		fn(f)
	}
	for _, s := range prog.Specs {
		spec(s)
	}
	return out
}

func (s *sameness) has(name string) bool { return s.thin[name] != nil || s.model[name] != nil }

// endless says that there is nothing in a type but itself, however deep one looks.
func (s *sameness) endless(t *core.Type, within []string) bool {
	switch t = t.Logic(); {
	case t.IsSeq():
		return s.endless(t.Elem, within)
	case t.Kind != core.Named:
		return false
	case slices.Contains(within, t.Name):
		return true
	}
	of := s.thin[t.Name]
	if of == nil {
		of = s.model[t.Name]
	}
	return of != nil && s.endless(of, append(slices.Clip(within), t.Name))
}

// agrees says whether a type is what it was taken for if all others are.
func (s *sameness) agrees(prog *core.Program, t *core.TypeDecl) bool {
	if of := s.thin[t.Name]; of != nil {
		sort := s.sort(of)
		parts := sort.Elem() != "" || prog.Type(string(sort)) != nil && !prog.Type(string(sort)).Opaque
		return parts && (t.Shared || sort == s.sort(t.Model.Type))
	}
	of := s.model[t.Name]
	if of.Kind != core.Named || !onlyParts(prog.Type(of.Name)) {
		return false
	}
	return slices.EqualFunc(t.Logic, prog.Type(of.Name).Logic, func(v, w core.Variant) bool {
		return slices.EqualFunc(v.Fields, w.Fields, func(f, g core.Param) bool { return f.Ghost == g.Ghost && s.sort(f.Type) == s.sort(g.Type) })
	})
}

// sort gives the sort that a value of type t has in proofs.
func (s *sameness) sort(t *core.Type) kernel.Sort {
	t = t.Logic()
	if s != nil && t.Kind == core.Named {
		if of := s.thin[t.Name]; of != nil {
			return s.sort(of)
		}
		if of := s.model[t.Name]; of != nil {
			return s.sort(of)
		}
	}
	if t.Kind == core.List {
		return kernel.ListOf(s.sort(t.Elem))
	}
	return sortOf(t)
}

// one says that a value of type t is what it stands for.
func (s *sameness) one(t *core.Type) bool {
	if s == nil {
		return false
	}
	t = held(t)
	return t.Kind == core.Named && s.has(t.Logic().Name) && !s.unlike[t.Logic().Name]
}

// held gives the type of what is in a list, and of what is seen through a view.
func held(t *core.Type) *core.Type {
	for t.Kind == core.Lent || t.IsSeq() {
		t = t.Elem
	}
	return t
}

// standsForField says that e only goes from self through fields that are all there is of what
// they are in.
func (s *sameness) standsForField(prog *core.Program, e *core.Expr) bool {
	for e = s.unmeant(e); e.Kind == core.Field; e = s.unmeant(e.Args[0]) {
		of := e.Args[0].Type
		if of = of.Logic(); of.Kind != core.Named || !onlyField(prog.Type(of.Name)) {
			return false
		}
	}
	return e.Kind == core.Var && e.Name == "self"
}

// onlyField says that a type has one case with one field, which is not for proofs alone.
func onlyField(t *core.TypeDecl) bool {
	return len(t.Logic) == 1 && len(t.Logic[0].Fields) == 1 && !t.Logic[0].Fields[0].Ghost
}

// standsPartByPart says that a value of a type stands for one of the same case that holds what
// its parts stand for.
func (s *sameness) standsPartByPart(t *core.TypeDecl) bool {
	e := t.Model
	if e.Kind == core.Call && e.Name == core.Meaning+t.Name {
		return true // the checker made this one part by part, as t contains itself
	}
	if e.Kind != core.Case || e.Args[0].Kind != core.Var || e.Args[0].Name != "self" || len(e.Arms) != len(t.Logic) {
		return false
	}
	return !slices.ContainsFunc(e.Arms, func(a *core.Arm) bool {
		r := a.Result
		return r.Kind != core.Make || r.Variant != a.Variant || !slices.EqualFunc(r.Args, a.Binds, func(x *core.Expr, bound string) bool {
			x = s.unmeant(x)
			return x.Kind == core.Var && x.Name == bound
		})
	})
}

// unmeant gives the value itself for what it stands for.
func (s *sameness) unmeant(e *core.Expr) *core.Expr {
	for {
		switch {
		case e.Kind == core.Model, e.Kind == core.Call && len(e.Args) == 1 && strings.HasPrefix(e.Name, core.Meaning):
			e = e.Args[0]
		case s.ofAll(e) != nil:
			e = s.ofAll(e)
		default:
			return e
		}
	}
}

// ofAll gives the list of which a call says what each element stands for, or nil. The def for
// that takes how many elements to go over, and a list made with for over the start of another
// one is a call of it as well.
func (s *sameness) ofAll(e *core.Expr) *core.Expr {
	if e.Kind != core.Call || len(e.Args) != 2 || !s.lists[e.Name] {
		return nil
	}
	n, list := e.Args[0], e.Args[1]
	if n.Kind != core.Len || !sameWay(n.Args[0], list) {
		return nil
	}
	return list
}

// sameWay says that two expressions read the same field of the same field of a variable.
func sameWay(a, b *core.Expr) bool {
	for a.Kind == core.Field && b.Kind == core.Field && a.Variant == b.Variant && a.Index == b.Index && a.Name == b.Name {
		a, b = a.Args[0], b.Args[0]
	}
	return a.Kind == core.Var && b.Kind == core.Var && a.Name == b.Name
}

func (g *gen) sortOf(t *core.Type) kernel.Sort { return g.same.sort(t) }

func (g *gen) thin(t *core.Type) bool {
	for t.Kind == core.Lent {
		t = t.Elem
	}
	t = t.Logic()
	return g.same != nil && t.Kind == core.Named && g.same.thin[t.Name] != nil
}

// part gives a field of v, which has type t. That of a thin one is v itself.
func (g *gen) part(v *kernel.Term, t *core.Type, variant, index int, of *core.Type) *kernel.Term {
	if g.thin(t) {
		return v
	}
	return field(v, variant, index, g.sortOf(of))
}

// made gives the value of type t that is made of args.
func (g *gen) made(t *core.Type, variant int, args []*kernel.Term) *kernel.Term {
	if g.thin(t) {
		return args[0]
	}
	return kernel.Con(g.sortOf(t), variant, args...)
}

// is says that v, which has type t, is of a case.
func (g *gen) is(v *kernel.Term, t *core.Type, variant int) *kernel.Term {
	if g.thin(t) {
		return kernel.True()
	}
	return hasTag(v, variant)
}

// itself says that a def gives what a value stands for, and that this is the value.
func (g *gen) itself(d *core.Def) bool {
	return d != nil && g.same != nil && strings.HasPrefix(d.Name, core.Meaning) && len(d.Params) == 1 && g.same.one(d.Params[0].Type)
}

// listItself says of a call that it gives what each element of a list stands for, that this
// is the element, and that it does so for all of the list, whose length comes first.
func (g *gen) listItself(e *core.Expr, args []*kernel.Term) bool {
	return g.each(g.prog.Def(e.Name)) && args[0].Key() == kernel.Len(args[1]).Key()
}

// each says that a def gives, for so many elements of a list, what each stands for, and that
// this is the element.
func (g *gen) each(d *core.Def) bool {
	return d != nil && g.same != nil && g.same.lists[d.Name] && len(d.Params) == 2 && g.same.one(d.Params[1].Type)
}

// named gives the name of the def that stands for all that do the same.
func (g *gen) named(def string) string {
	if g.same != nil && g.same.other[def] != "" {
		return g.same.other[def]
	}
	return def
}

// merged says that there is a def that does what this one does, now that some types are one.
// What is promised of the one is then true of the other.
func (g *gen) merged(d *core.Def, def *kernel.Def) bool {
	if g.same == nil || def.Body == nil || !d.Gathers && !d.Instance || !g.concerns(append(slices.Clip(d.Params), core.Param{Type: d.Result})) {
		return false
	}
	seen := map[*kernel.Term]*kernel.Term{}
	var unnamed func(t *kernel.Term) *kernel.Term
	unnamed = func(t *kernel.Term) *kernel.Term {
		out := seen[t]
		if out == nil {
			u := *kernel.App("", t.Sort)
			u.Op, u.Name, u.Num, u.Variant, u.Index = t.Op, t.Name, t.Num, t.Variant, t.Index
			if t.Op == kernel.OpApp && t.Name == d.Name {
				u.Name = "itself"
			}
			for _, a := range t.Args {
				u.Args = append(u.Args, unnamed(a))
			}
			out = &u
			seen[t] = out
		}
		return out
	}
	key := fmt.Sprint(def.Sort, " ", unnamed(def.Body).Key())
	for _, p := range def.Params {
		key += fmt.Sprint(" ", p.Name, " ", p.Sort)
	}
	of := g.same.names[key]
	if of == "" {
		g.same.names[key] = d.Name
		return false
	}
	g.same.other[d.Name] = of
	return true
}

// concerns says that one of these is, or holds, a value whose type proofs may see as another.
func (g *gen) concerns(ps []core.Param) bool {
	return slices.ContainsFunc(ps, func(p core.Param) bool {
		t := held(p.Type)
		return t.Kind == core.Named && g.same.concerned[sortOf(t)]
	})
}

// asLarge says of a recursion that measures a thin value why the step to its field is none.
func (g *gen) asLarge(ps []core.Param, measure []*kernel.Term) string {
	i := slices.IndexFunc(ps, func(p core.Param) bool { return g.thin(p.Type) })
	if i < 0 || len(measure) == 0 {
		return ""
	}
	return ", where a " + ps[i].Type.Shown() + " is as large as what is in it, so that a step from the one to the other needs a number of its own in decreases, as in size(" + ps[i].Name + "), 1"
}
