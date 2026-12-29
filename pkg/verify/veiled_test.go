package verify

import (
	"maps"
	"path"
	"slices"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/kernel"
	"github.com/saru-lang/saru/std"
)

func veiledProgram(t *testing.T) *core.Program {
	t.Helper()
	prog, d := frontend.Load(&frontend.Package{Shown: true, Files: map[string]string{
		"spec.sa": "type Held(m: Map[int, int], n: int)\n\nfn told(h: Held, m: Map[int, int]) -> bool:\n    return h.m == m and len(m) > 0\n",
		"a.sa":    "impl told(h: Held, m: Map[int, int]) -> bool:\n    return h.m == m and len(m) > 0\n",
	}}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	return prog
}

// Which types are veiled goes by where they are declared and how they tell what they stand for.
func TestVeiledTypes(t *testing.T) {
	t.Parallel()
	prog := veiledProgram(t)
	all := func(*core.TypeDecl) bool { return true }
	got := veiledIn(prog, all)
	for name, want := range map[string]bool{"Map~[i64, i64]": true, "Map~[K, V]": true, "Held~": false, "Held": false, "big.Int~": true} {
		if prog.Type(name) != nil && got[name] != want {
			t.Errorf("%s is veiled: %v", name, got[name])
		}
	}
	if none := veiledIn(prog, func(*core.TypeDecl) bool { return false }); len(none) > 0 {
		t.Errorf("veiled in the run that proves their module: %v", none)
	}
	for _, x := range unlikeBefore(prog, all) {
		t.Error(x)
	}
	of := prog.Type("Map~[int, int]")
	for what, spoil := range map[string]func(d *core.TypeDecl){
		"":                    func(*core.TypeDecl) {},
		"a drop":              func(d *core.TypeDecl) { d.Drop = "drop" },
		"a field for others":  func(d *core.TypeDecl) { d.Logic[0].Fields[1].Private = false },
		"a field for proofs":  func(d *core.TypeDecl) { d.Logic[0].Fields[1].Ghost = true },
		"a computed meaning":  func(d *core.TypeDecl) { d.Model = &core.Expr{Kind: core.Add, Type: d.Model.Type} },
		"computed of cases":   func(d *core.TypeDecl) { d.Model, d.Struct = &core.Expr{Kind: core.Add, Type: d.Model.Type}, false },
		"nothing it could be": func(d *core.TypeDecl) { d.Model = nil },
	} {
		d := core.TypeDecl{Name: of.Name, Struct: true, Machine: of.Machine, Model: of.Model, Always: of.Always} // of which nobody has asked yet
		d.Logic = []core.Variant{{Name: of.Logic[0].Name, Fields: slices.Clone(of.Logic[0].Fields)}}
		own := core.Program{}
		own.Index()
		spoil(&d)
		own.AddType(&d)
		if got := len(veiledIn(&own, all)) > 0; got != (what == "" || what == "a computed meaning") {
			t.Errorf("veiled with %q: %v", what, got)
		}
	}
}

// A claim about what a veiled value stores is no claim, and nobody takes what it is about for
// proved. What the library says beside its promises of what it stores is left out.
func TestLookingBehindTheVeilIsAFault(t *testing.T) {
	t.Parallel()
	size := func(of *core.Type) *core.Expr {
		self := &core.Expr{Kind: core.Var, Name: "self", Type: of}
		slots := &core.Expr{Kind: core.Field, Name: "slots", Index: 1, Args: []*core.Expr{self}, Type: listOf(&core.Type{Kind: core.Int})}
		return &core.Expr{Kind: core.Len, Args: []*core.Expr{slots}, Type: &core.Type{Kind: core.Int}}
	}
	stores := func(of *core.Fn, file string) {
		n := size(of.Params[0].Type.Logic())
		of.Ensures = append(slices.Clip(of.Ensures), &core.Expr{Kind: core.Eq, Pos: core.Pos{File: file, Line: 1, Col: 1}, Args: []*core.Expr{n, n}, Type: &core.Type{Kind: core.Bool}})
	}
	looks := func(file string) func(prog *core.Program) bool {
		return func(prog *core.Program) bool {
			self := prog.Fn("Map~[i64, i64].len").Params[0].Type.Logic()
			prog.AddDef(&core.Def{Pos: core.Pos{File: file, Line: 1, Col: 1}, Name: "looks", Params: []core.Param{{Name: "self", Type: self}}, Result: &core.Type{Kind: core.Int}, Body: size(self), Asked: true})
			return true
		}
	}
	for name, c := range map[string]struct {
		spoil func(prog *core.Program) bool
		fault bool
	}{
		"as it is": {func(*core.Program) bool { return true }, false},
		"a function of the library": {func(prog *core.Program) (asked bool) {
			for _, f := range prog.Fns {
				if strings.HasPrefix(f.Name, "Map~") && strings.HasSuffix(f.Name, ".len") && !f.Instance {
					f.Asked, asked = true, true
				}
			}
			return asked
		}, true},
		"a def of the program":               {looks("a.sa"), true},
		"a def that is asked of the library": {looks("std/builtin/map/map.sa"), false},
		"a promise": {func(prog *core.Program) bool {
			stores(prog.Fn("Map~[i64, i64].len"), "std/builtin/map/spec.sa")
			return true
		}, true},
		"what stands beside the code": {func(prog *core.Program) bool {
			stores(prog.Fn("Map~[i64, i64].len"), "std/builtin/map/map.sa")
			return true
		}, false},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			prog := veiledProgram(t)
			if !c.spoil(prog) {
				t.Fatal("there is none")
			}
			r, err := Verify(prog, Options{StdProved: true, Proofs: t.TempDir()})
			if err != nil {
				t.Fatal(err)
			}
			if c.fault != (len(r.Failures) > 0 && r.Failures[0].Code == Fault && strings.Contains(r.Failures[0].Message, lookedBehind)) || !c.fault && len(r.Failures) > 0 {
				t.Errorf("%v", r.Failures)
			}
		})
	}
}

// What a module of the library asks of others is asked of them by programs as well. And what is
// known of a part of a value because of the type that it is stored with stays known.
func TestNothingOfTheLibraryLooksBehindTheVeil(t *testing.T) {
	t.Parallel()
	for _, m := range std.Modules() {
		t.Run(m, func(t *testing.T) {
			t.Parallel()
			at := strings.ReplaceAll(m, "::", "/")
			p := &frontend.Package{Files: map[string]string{}, Std: true, Path: at, Shown: true}
			for n, s := range std.Module(at) {
				p.Files[path.Base(n)] = s
			}
			prog, d := frontend.Load(p, std.Module)
			if d != nil || len(p.Files) == 0 {
				t.Fatal(len(p.Files), d)
			}
			for _, x := range unlikeBefore(prog, func(d *core.TypeDecl) bool { return !strings.HasPrefix(d.Pos.File, "std/") }) {
				t.Error(x)
			}
			for _, o := range Obligations(prog, true) {
				if o.broken != "" {
					t.Errorf("%s: %s: %s", o.Pos, o.Fn, o.broken)
				}
			}
		})
	}
}

// A part of what a value stands for is read from the fields that hold it, if the value has this
// type and no other with the same fields.
func TestWhatAPartIsReadFrom(t *testing.T) {
	t.Parallel()
	const head = "two(a: sha256.Hash, b: sha256.Hash224) -> int:\n"
	prog, d := frontend.Load(&frontend.Package{Shown: true, Files: map[string]string{
		"spec.sa": "use std::crypto::sha256\n\nfn " + head + "    ensure result == 0\n",
		"a.sa":    "use std::crypto::sha256\n\nimpl " + head + "    return 0\n",
	}}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	g := &gen{prog: prog}
	g.same = sameIn(prog, func(d *core.TypeDecl) bool { return strings.HasPrefix(d.Pos.File, "std/") })
	a, b := prog.Fn("two").Params[0], prog.Fn("two").Params[1]
	name := unlent(a.Type).Logic().Name
	var of func(e *core.Expr, p core.Param) *core.Expr
	of = func(e *core.Expr, p core.Param) *core.Expr {
		if e.Kind == core.Var {
			return &core.Expr{Kind: core.Var, Name: p.Name, Type: p.Type}
		}
		out := *e
		out.Args = nil
		for _, x := range e.Args {
			out.Args = append(out.Args, of(x, p))
		}
		return &out
	}
	added := prog.Type(name).Model.Args[0]
	if x, _ := g.liftsTo(of(added, a), name); x == nil || x.Kind != core.Field || x.Args[0].Name != "a" {
		t.Errorf("what a stands for has %v", x)
	}
	if x, _ := g.liftsTo(of(added, b), name); x != nil {
		t.Errorf("what b stands for has %v", x)
	}
}

// unlikeBefore lists what is known of a value by its type where nothing is veiled, speaks only of
// what the value shows, and is not known of a veiled one, and what is known of the latter alone.
func unlikeBefore(prog *core.Program, about func(*core.TypeDecl) bool) (out []string) {
	in := func(before bool) *gen {
		g := &gen{prog: prog, stdProved: true, bound: map[*core.Expr]*kernel.Term{}, env: &kernel.Env{Defs: map[string]*kernel.Def{}, Data: map[kernel.Sort]*kernel.Data{}}}
		g.same = sameIn(prog, func(*core.TypeDecl) bool { return before })
		for _, t := range prog.Types {
			if !t.Opaque && (g.same == nil || !g.same.has(t.Name)) {
				g.env.Data[kernel.Sort(t.Name)] = &kernel.Data{Name: t.Name, Variants: g.variants(t)}
			}
		}
		return g
	}
	open, shut := in(false), in(true)
	for _, d := range prog.Types {
		t := &core.Type{Kind: core.Named, Name: d.Name}
		if d.Model != nil {
			t.Spec = d.Model.Type.Name // as code has it, whose fields have the types that are stored
		}
		if !about(d) || !shut.veiled(t) {
			continue
		}
		stored, value := kernel.Var("stored", open.sortOf(t)), kernel.Var("value", shut.sortOf(t))
		// What is done when a part is given up is told of the part itself, if it is a field.
		for _, p := range shut.showsOf(value, t) {
			if prog.Leaves(p.t) && !p.t.IsSeq() && !slices.ContainsFunc(d.Machine[0].Fields, func(f core.Param) bool {
				return f.Type.String() == p.t.String() && shut.sortOf(p.t) == p.v.Sort
			}) {
				out = append(out, d.Name+" is given up with "+p.t.String()+", of which nothing is told")
			}
		}
		var instead []string
		var in func(e *core.Expr, x *kernel.Term)
		in = func(e *core.Expr, x *kernel.Term) {
			if e.Kind == core.Make {
				for i, a := range e.Args {
					in(a, shut.part(x, e.Type, e.Variant, i, a.Type))
				}
			} else if of := open.meaning(e, env{"self": stored}); of.Free()["stored"] {
				instead = append(instead, of.String(), x.String())
			}
		}
		in(d.Model, value)
		shown := strings.NewReplacer(instead...)
		within := 0
		prog.Holds(t, func(*core.Type) bool { within++; return false })
		for kind, says := range map[string]func(g *gen, v *kernel.Term) []*kernel.Term{
			"stored": func(g *gen, v *kernel.Term) []*kernel.Term { return g.stored(v, t) },
			"fits":   func(g *gen, v *kernel.Term) []*kernel.Term { return g.fits(v, t, 0) },
			"plain":  func(g *gen, v *kernel.Term) []*kernel.Term { return g.plain(v, t) },
			"inside": func(g *gen, v *kernel.Term) []*kernel.Term {
				return append(g.stored(v, t), claimsOf(g.inside(v, t, 0, nil))...)
			},
		} {
			if kind == "fits" && (within > 12 || open.endless(t, nil)) {
				continue // it writes down all that is in each part, each time anew
			}
			known, before := map[string]bool{}, map[string]bool{}
			for _, f := range apart(says(open, stored)) {
				before[shown.Replace(f.String())] = true
			}
			for _, f := range apart(says(shut, value)) {
				if known[f.String()] = true; !before[f.String()] && !ofSet(d, f) {
					out = append(out, d.Name+" "+kind+" has too much: "+f.String())
				}
			}
			for _, f := range slices.Sorted(maps.Keys(before)) {
				if !strings.Contains(f, "stored") && !known[f] {
					out = append(out, d.Name+" "+kind+" lacks: "+f)
				}
			}
		}
	}
	return out
}

// endless says that a value has one of its own type in it, and no veil before that. No claim asks
// whether memory can hold all that is in such a one, as that would be written down without an end.
func (g *gen) endless(t *core.Type, within []string) bool {
	switch t = held(t); {
	case t.Kind != core.Named || g.veiled(t):
		return false
	case slices.Contains(within, t.Name):
		return true
	}
	within = append(slices.Clip(within), t.Name)
	return slices.ContainsFunc(g.prog.Type(t.Name).Machine, func(v core.Variant) bool {
		return slices.ContainsFunc(v.Fields, func(f core.Param) bool { return g.endless(f.Type, within) })
	})
}

// apart takes facts that are several in one apart.
func apart(facts []*kernel.Term) (out []*kernel.Term) {
	for _, f := range facts {
		if f.Op == kernel.OpAnd {
			out = append(out, apart(f.Args)...)
		} else {
			out = append(out, f)
		}
	}
	return out
}

// ofSet says that f is how long a Set may be. Before, this was known of the entries of its Map,
// of which it has one key each.
func ofSet(d *core.TypeDecl, f *kernel.Term) bool {
	return strings.HasPrefix(d.Name, "Set~") && strings.HasPrefix(f.String(), "len(value) <= ")
}
