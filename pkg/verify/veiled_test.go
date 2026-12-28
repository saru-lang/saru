package verify

import (
	"path"
	"slices"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/frontend"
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
	for name, want := range map[string]bool{"Map~[i64, i64]": true, "Map~[K, V]": true, "Held~": false, "Held": false, "big.Int~": false} {
		if prog.Type(name) != nil && got[name] != want {
			t.Errorf("%s is veiled: %v", name, got[name])
		}
	}
	if none := veiledIn(prog, func(*core.TypeDecl) bool { return false }); len(none) > 0 {
		t.Errorf("veiled in the run that proves their module: %v", none)
	}
	of := prog.Type("Map~[int, int]")
	for what, spoil := range map[string]func(d *core.TypeDecl){
		"":                    func(*core.TypeDecl) {},
		"a drop":              func(d *core.TypeDecl) { d.Drop = "drop" },
		"a field for others":  func(d *core.TypeDecl) { d.Logic[0].Fields[1].Private = false },
		"a field for proofs":  func(d *core.TypeDecl) { d.Logic[0].Fields[1].Ghost = true },
		"a computed meaning":  func(d *core.TypeDecl) { d.Model = &core.Expr{Kind: core.Add, Type: d.Model.Type} },
		"nothing it could be": func(d *core.TypeDecl) { d.Model = nil },
	} {
		d := core.TypeDecl{Name: of.Name, Struct: true, Machine: of.Machine, Model: of.Model, Always: of.Always} // of which nobody has asked yet
		d.Logic = []core.Variant{{Name: of.Logic[0].Name, Fields: slices.Clone(of.Logic[0].Fields)}}
		own := core.Program{}
		own.Index()
		spoil(&d)
		own.AddType(&d)
		if got := len(veiledIn(&own, all)) > 0; got != (what == "") {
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

// What a module of the library asks of others is asked of them by programs as well.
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
	if x := g.liftsTo(of(added, a), name); x == nil || x.Kind != core.Field || x.Args[0].Name != "a" {
		t.Errorf("what a stands for has %v", x)
	}
	if x := g.liftsTo(of(added, b), name); x != nil {
		t.Errorf("what b stands for has %v", x)
	}
}
