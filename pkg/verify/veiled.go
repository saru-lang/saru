package verify

import (
	"path"
	"slices"

	"github.com/saru-lang/saru/pkg/core"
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
//     hashes it. The latter two look at the fields that tell m(x) and at no others. That is
//     what Telling says, and a type for which it does not is not veiled.
//   - Of the invariants, those that the type promises speak of m(x) and are known. Those of
//     what is stored are left out, and nobody else can break them.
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
		if _, how := prog.Telling(t); how == core.ByParts && !slices.ContainsFunc(t.Logic[0].Fields, func(f core.Param) bool { return !f.Private || f.Ghost }) {
			out[t.Name] = true
		}
	}
	return out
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
	at := e
	for at.Kind == core.Model || at.Kind == core.Call && len(at.Args) == 2 && at.Args[0].Kind == core.Len {
		at = at.Args[len(at.Args)-1]
	}
	// Where a veiled value holds another, the outer one counts, as what it holds is hidden.
	for ; at.Kind == core.Field; at = at.Args[0] {
		of := at.Args[0].Type
		if !g.veiled(of) {
			continue
		}
		if x := g.liftsTo(e, unlent(of).Logic().Name); x != nil {
			out = x
		}
	}
	return out
}

func unlent(t *core.Type) *core.Type {
	for t.Kind == core.Lent {
		t = t.Elem
	}
	return t
}

// liftsTo does so for a value of the type with this name.
func (g *gen) liftsTo(e *core.Expr, name string) *core.Expr {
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
	return within(g.prog.Type(name).Model, func(x *core.Expr) *core.Expr { return x })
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
