package verify

import (
	"fmt"
	"path"
	"slices"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/kernel"
)

// A value of a type such as Map is stored in one way and stands for something else, its
// entries. Who only uses the type knows nothing but these. So where the module of the type
// was proved before, a value of it is to all claims what it stands for, and nothing says what
// it stores. Such a type is veiled. What is veiled is trusted, and this is why it is right.
//
// Read each variable of the type as what its value stands for, m(x). That is a function of
// what is stored, and all that a claim takes for given is true of it:
//
//   - The fields are private, so other modules call the functions of the type, whose promises
//     speak of m(x). What a call gives has a name of its own, of which the promise alone is
//     known. So nobody learns that a function gives the same for two values that stand for the
//     same and are stored differently, unless it promises that.
//   - Besides that the program moves such a value, copies it, gives it up, compares it and
//     hashes it. Where represents puts fields together, the latter two look at these and at no
//     others, so they give what they would give for m(x). Where it computes something, they
//     look at all that is stored. Then m(x) is the same for two that are equal, since represents
//     speaks of nothing but what is stored and of what each part of that stands for, a field
//     that only proofs have cannot be compared, and == of numbers compares their bits. The other
//     way round nothing holds: two heaps with the same elements may have them in another order.
//     So equal.go says the one and not the other, and of the hash it says nothing.
//   - Code for any type, such as that of a Map for its keys, was proved with an == that is that
//     of m(x). The checker refuses it for a type with a computed meaning.
//   - Of the invariants, those that the type promises speak of m(x) and are known. Any
//     other one is known if it happens to speak of the shown parts alone, as it is true of all
//     that is stored. The rest is left out, as edgesOk(self.items) of a Heap is, and nobody else
//     can break it.
//   - What tells m(x) is stored in fields of types of code, so of each part of m(x) all is known
//     that such a type says: how large numbers and lists are, and the invariants of a part. A
//     part that is computed is stored nowhere, so nothing is said of it but what is promised.
//     Whatever goes through a value to say something of all that is in it ends there, even if a
//     type such as the Node of a sorted Map, which contains itself, is behind the veil.
//   - A value that has such a one within stands for one of the same case with the same parts,
//     so cases, fields, lengths and places agree.
//   - What a caller has to show, a require or an invariant, speaks of m(x) as well.
//   - A recursion measures m(x), which is a value like any other and gets smaller each time.
//
// "Proved before" means that this run asks for no claim of the module: it is one of the standard
// library, which was proved with the toolchain, or in a run for that module alone. The module
// that a run is for, and those of the program, are not veiled there, to themselves or to each
// other. So whoever proves what a type promises sees all that it stores, and all others rest on
// what was promised, as they do for its functions.
//
// Some claims about defs of the library are asked for here all the same. If one looks
// behind the veil, the def is left out with its claims: nothing is known of it then, so nothing
// rests on them. Where such a def and one of the program call each other, or where a function
// looks behind the veil, the check fails with a fault.

// veiledIn finds these types.
func veiledIn(prog *core.Program, before func(*core.TypeDecl) bool) map[string]bool {
	out := map[string]bool{}
	for _, t := range prog.Types {
		if t.Model == nil || t.Drop != "" || t.Opaque || t.Mixed || !before(t) {
			continue
		}
		if _, how := prog.Telling(t); t.Struct && how != core.ByAll && !slices.ContainsFunc(t.Logic[0].Fields, func(f core.Param) bool { return !f.Private || f.Ghost }) {
			out[t.Name] = true
		}
	}
	return out
}

// condition is one that always holds of a veiled type. One that the type promises speaks of
// what is shown, and any other one may look behind the veil.
type condition struct {
	says     *core.Expr
	promised bool
}

// alwaysWithin gives what always holds of a veiled type, each condition apart, with what holds
// of the records in its fields, which may say something of a part that is shown.
func alwaysWithin(prog *core.Program, d *core.TypeDecl) (out []condition) {
	var of func(d *core.TypeDecl, value *core.Expr, within []string)
	of = func(d *core.TypeDecl, value *core.Expr, within []string) {
		if slices.Contains(within, d.Name) || !d.Struct {
			return
		}
		within = append(slices.Clip(within), d.Name)
		for _, e := range d.Always {
			parts := []*core.Expr{e}
			if !inSpec(e) {
				parts = singly(e)
			}
			for _, e := range parts {
				out = append(out, condition{ofValue(e, value), len(within) == 1 && inSpec(e)})
			}
		}
		fields := d.Logic[0].Fields
		if d.Machine != nil {
			fields = d.Machine[0].Fields
		}
		for i, f := range fields {
			if t := unlent(f.Type); !f.Ghost && t.Kind == core.Named {
				of(prog.Type(t.Name), &core.Expr{Kind: core.Field, Name: f.Name, Index: i, Args: []*core.Expr{value}, Type: f.Type}, within)
			}
		}
	}
	of(d, &core.Expr{Kind: core.Var, Name: "self", Type: &core.Type{Kind: core.Named, Name: d.Name}}, nil)
	return out
}

// ofValue says of a value what e says of self.
func ofValue(e, value *core.Expr) *core.Expr {
	if e == nil || value.Kind == core.Var {
		return e
	}
	if e.Kind == core.Var && e.Name == "self" {
		return value
	}
	out := *e
	out.Args, out.Arms = nil, nil
	for _, a := range e.Args {
		out.Args = append(out.Args, ofValue(a, value))
	}
	for _, a := range e.Arms {
		arm := *a
		arm.Result, arm.Guard = ofValue(a.Result, value), ofValue(a.Guard, value)
		out.Arms = append(out.Arms, &arm)
	}
	return &out
}

func (s *sameness) isVeiled(t *core.Type) bool {
	t = unlent(t)
	return s != nil && t.Kind == core.Named && s.veiled[t.Logic().Name]
}

func (g *gen) veiled(t *core.Type) bool { return g.same.isVeiled(t) }

// lifts gives a veiled value for an expression that says, word for word, what this stands for,
// and a part of that for one that says this part. The checker writes the entries of a Map and
// the raw of a Key, for example, as the fields that hold them, which are behind the veil.
func (g *gen) lifts(e *core.Expr) (out *core.Expr) {
	if g.same == nil || len(g.same.veiled) == 0 {
		return nil
	}
	for _, name := range g.same.computed[rootOf(e)] {
		if x, _ := g.liftsTo(e, name); x != nil {
			return x
		}
	}
	at := e
	for at.Kind == core.Model || at.Kind == core.Call && len(at.Args) == 2 && at.Args[0].Kind == core.Len {
		at = at.Args[len(at.Args)-1]
	}
	// Where a veiled value holds another, the outer one counts, as what it holds is hidden. What
	// it shows may be a part of what that one stands for.
	for ; at.Kind == core.Field; at = core.Unmeant(at.Args[0]) {
		of := at.Args[0].Type
		if !g.veiled(of) {
			continue
		}
		if x, _ := g.liftsTo(e, unlent(of).Logic().Name); x != nil {
			out = x
		}
	}
	return out
}

// root is what an expression begins with. Two that say the same begin alike.
type root struct {
	kind core.Kind
	name string
}

func rootOf(e *core.Expr) root { return root{e.Kind, e.Name} }

// computedBy finds the veiled types for which represents computes something, by the roots of what
// it computes, so that lifts does not have to compare each expression with each of them.
func computedBy(prog *core.Program, veiled map[string]bool) map[root][]string {
	out := map[root][]string{}
	for _, t := range prog.Types {
		if _, how := prog.Telling(t); !veiled[t.Name] || how != core.Unclear {
			continue
		}
		var in func(e *core.Expr)
		in = func(e *core.Expr) {
			if e.Kind == core.Make {
				for _, a := range e.Args {
					in(a)
				}
				return
			}
			if at := rootOf(e); !slices.Contains(out[at], t.Name) {
				out[at] = append(out[at], t.Name)
			}
		}
		in(t.Model)
	}
	return out
}

func unlent(t *core.Type) *core.Type {
	for t.Kind == core.Lent {
		t = t.Elem
	}
	return t
}

// liftsTo does so for a value of the type with this name, and gives this value as well.
func (g *gen) liftsTo(e *core.Expr, name string) (out, value *core.Expr) {
	filled := func(what *core.Expr) *core.Expr {
		x := e.Fills(what)
		if x == nil || x.Type == nil || unlent(x.Type).Kind != core.Named || unlent(x.Type).Logic().Name != name {
			return nil // a field of another type has the same name and place
		}
		return x
	}
	// of builds, from the value, the part that what tells.
	var within func(what *core.Expr, of func(x *core.Expr) *core.Expr) *core.Expr
	within = func(what *core.Expr, of func(x *core.Expr) *core.Expr) *core.Expr {
		if x := filled(what); x != nil {
			value = x
			return of(x)
		}
		if what.Kind != core.Make {
			return nil
		}
		for i, a := range what.Args {
			part := func(x *core.Expr) *core.Expr {
				whole := *of(x)
				whole.Type = what.Type // what it stands for, and not what is stored
				return &core.Expr{Kind: core.Field, Pos: e.Pos, Variant: what.Variant, Index: i, Args: []*core.Expr{&whole}, Type: a.Type}
			}
			if x := within(a, part); x != nil {
				return x
			}
		}
		return nil
	}
	out = within(g.prog.Type(name).Model, func(x *core.Expr) *core.Expr { return x })
	return out, value
}

// shownPart is a part of what a value stands for, with the type that it is stored with.
type shownPart struct {
	v *kernel.Term
	t *core.Type
	// field is the one that the part stands in, or -1 if it is further within or made from one.
	field int
}

// standing gives the type that says what a value of type t stands for. One with numbers of the
// machine has it from the same type with any numbers.
func (g *gen) standing(t *core.Type) *core.TypeDecl {
	return g.prog.Type(unlent(t).Logic().Name)
}

// mayStand says that terms of a sort are to proofs the values of type t, or what these stand
// for. Nothing is said of any other term as if it were one.
func (g *gen) mayStand(s kernel.Sort, t *core.Type) bool {
	switch t = unlent(t); {
	case g.sortOf(t) == s:
		return true
	case t.IsSeq():
		return s.Elem() != "" && g.mayStand(s.Elem(), t.Elem)
	case t.Kind != core.Named:
		return false
	}
	d := g.standing(t)
	return d.Model != nil && g.sortOf(d.Model.Type) == s
}

// showsOf lists the parts of v, which has type t, that tell what it stands for. A part is stored
// with a type of code, such as bytes or u32, and what this says of its values is true of the
// part, whatever hides the field.
func (g *gen) showsOf(v *kernel.Term, t *core.Type) (out []shownPart) {
	d := g.standing(t)
	if d.Model == nil || !d.Struct {
		return nil
	}
	var in func(e *core.Expr, x *kernel.Term)
	in = func(e *core.Expr, x *kernel.Term) {
		if e.Kind == core.Make {
			for i, a := range e.Args {
				in(a, g.part(x, e.Type, e.Variant, i, a.Type))
			}
		} else if of := g.prog.Shows(t, e); of != nil && g.mayStand(x.Sort, of) {
			field := -1
			if at := core.Unmeant(e); at.Kind == core.Field && at.Args[0].Kind == core.Var {
				field = at.Index
			}
			out = append(out, shownPart{x, of, field})
		}
	}
	in(d.Model, v)
	return out
}

// ofShown gives what says tells of each part that v shows.
func (g *gen) ofShown(v *kernel.Term, t *core.Type, says func(*kernel.Term, *core.Type) []*kernel.Term) (out []*kernel.Term) {
	for _, p := range g.showsOf(v, t) {
		out = append(out, says(p.v, p.t)...)
	}
	return out
}

// meant says that v is not a value of type t but what one stands for, since v is a part of what
// a veiled value stands for, and t the type that this part is stored with.
func (g *gen) meant(v *kernel.Term, t *core.Type) bool {
	return t.Kind == core.Named && g.sortOf(t) != v.Sort
}

// hides says that of a value of type t, for which v is given, only the parts are known that
// tell what it stands for, and not each field.
func (g *gen) hides(v *kernel.Term, t *core.Type) bool {
	if g.veiled(t) {
		return true
	}
	if !g.meant(v, t) {
		return false
	}
	d := g.standing(t)
	_, how := g.prog.Telling(d)
	return d.Model == nil || how != core.ByAll
}

// fieldOf gives a field of v, or what it stands for if v is what a value stands for.
func (g *gen) fieldOf(v *kernel.Term, t *core.Type, variant, index int, of *core.Type) *kernel.Term {
	if g.meant(v, t) {
		t = g.standing(t).Model.Type
		of = g.prog.Type(t.Name).Logic[variant].Fields[index].Type
	}
	return g.part(v, t, variant, index, of)
}

// ofMeaning turns what e says of a value of type t, self, into what it says of that for which
// this stands. It gives nil if e speaks of anything else in it.
func (g *gen) ofMeaning(e *core.Expr, t *core.Type) *core.Expr {
	d := g.standing(t)
	self := &core.Expr{Kind: core.Var, Name: "self", Type: d.Model.Type}
	same := func(e *core.Expr, of *core.Type) bool { return g.sortOf(e.Type) == g.sortOf(of) }
	whole := core.Unmeant(e)
	switch _, how := g.prog.Telling(d); {
	case whole.Kind == core.Var && whole.Name == "self":
		if whole != e && same(e, self.Type) {
			return self
		}
		return nil
	case how == core.ByAll && d.Struct && whole.Kind == core.Field && whole.Args[0].Kind == core.Var && whole.Args[0].Name == "self":
		of := g.prog.Type(self.Type.Name).Logic[0].Fields[whole.Index]
		if !same(e, of.Type) {
			return nil
		}
		return &core.Expr{Kind: core.Field, Pos: e.Pos, Name: of.Name, Index: whole.Index, Args: []*core.Expr{self}, Type: of.Type}
	case how == core.ByParts:
		switch x, value := g.liftsTo(e, t.Logic().Name); {
		case x == nil || value.Kind != core.Var || value.Name != "self":
		case x == value:
			return self
		default:
			return x
		}
	}
	out := *e
	out.Args, out.Arms = nil, nil
	for _, a := range e.Args {
		x := g.ofMeaning(a, t)
		if x == nil {
			return nil
		}
		out.Args = append(out.Args, x)
	}
	for _, a := range e.Arms {
		arm := *a
		if arm.Result = g.ofMeaning(a.Result, t); arm.Result == nil {
			return nil
		}
		if a.Guard != nil {
			if arm.Guard = g.ofMeaning(a.Guard, t); arm.Guard == nil {
				return nil
			}
		}
		out.Arms = append(out.Arms, &arm)
	}
	return &out
}

// conditions gives what always holds of what a value of type t stands for.
func (g *gen) conditions(t *core.Type) []condition {
	if out, ok := g.same.ofMeanings.Load(t.Name); ok {
		return out.([]condition)
	}
	out := []condition{}
	if d := g.standing(t); d.Model != nil {
		for _, e := range d.Always {
			for _, e := range singly(e) {
				if x := g.ofMeaning(e, t); x != nil {
					out = append(out, condition{says: x})
				}
			}
		}
	}
	kept, _ := g.same.ofMeanings.LoadOrStore(t.Name, out)
	return kept.([]condition)
}

// singly takes a condition that is several in one apart.
func singly(e *core.Expr) []*core.Expr {
	if e.Kind == core.And {
		return append(singly(e.Args[0]), singly(e.Args[1])...)
	}
	return []*core.Expr{e}
}

// indexOf gives a variable for the places in v, which v does not have yet. Else what is said of
// an element would speak of the place that v itself is at in a list.
func indexOf(name string, depth int, v *kernel.Term) *kernel.Term {
	for free := v.Free(); ; depth++ {
		if n := fmt.Sprintf("#%s%d", name, depth); !free[n] {
			return kernel.Var(n, kernel.Int)
		}
	}
}

// behindTheVeil ends the claims of a function that look at what a veiled value stores.
type behindTheVeil struct{}

const lookedBehind = "a claim looks at what a value of another module stores"

// unlessVeiled does something that tells what else is known, and that may look at what a
// veiled value stores. Then it is left out, with all that was asked for on the way: whoever is
// told less proves less. What has to be shown for something else than this may not go this way,
// and no promise either, as promises never speak of what is stored.
func (g *gen) unlessVeiled(tell func()) {
	claimed, doubted := len(g.out), len(g.doubts)
	defer func() {
		switch why := recover().(type) {
		case nil:
		case behindTheVeil:
			g.out, g.doubts = g.out[:claimed], g.doubts[:doubted]
		default:
			panic(why)
		}
	}()
	tell()
}

// inSpec says that a line stands in a spec.sa.
func inSpec(e *core.Expr) bool { return path.Base(e.Pos.File) == "spec.sa" }

// orBroken states the claims about a def, or says that they cannot be stated.
func (g *gen) orBroken(d *core.Def, state func()) {
	defer func() {
		switch why := recover().(type) {
		case nil:
		case behindTheVeil:
			g.out = append(g.out, g.broken(d.Name, d.Pos, lookedBehind))
		default:
			panic(why)
		}
	}()
	state()
}
