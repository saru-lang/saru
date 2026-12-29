package verify

import (
	"path"
	"regexp"
	"slices"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/std"
)

// A program that uses the library loads only what it reaches of it. A lemma that a proof may
// use without a call is reached when all that it speaks of is.
func TestNoLemmaIsLostByLoadingLess(t *testing.T) {
	t.Parallel()
	for _, m := range []string{"std::cli", "std::crypto::hpke", "std::gpu", "std::metrics", "std::net::http::routes", "std::template"} {
		t.Run(m, func(t *testing.T) {
			t.Parallel()
			at := strings.ReplaceAll(m, "::", "/")
			load := func(shown bool) *core.Program {
				p := &frontend.Package{Files: map[string]string{}, Std: true, Path: at, Shown: shown}
				for n, s := range std.Module(at) {
					p.Files[path.Base(n)] = s
				}
				prog, d := frontend.Load(p, std.Module)
				if d != nil {
					t.Fatal(d)
				}
				return prog
			}
			all, some := load(false), load(true)
			if len(some.Fns) > len(all.Fns) {
				t.Errorf("%d functions are loaded where the whole library has %d", len(some.Fns), len(all.Fns))
			}
			g := &gen{prog: all}
			asked := map[string]bool{}
			for _, f := range some.Fns {
				asked[f.Module] = asked[f.Module] || f.Instance && !f.Proof && !f.Extern || f.Module == at
			}
			for _, f := range all.Fns {
				if some.Fn(f.Name) != nil || !g.helps(f) || f.Instance || f.Self != "" || frontend.HomeAt(f.Module) != "" {
					continue
				}
				if of := f.Implements; !asked[f.Module] && (of == nil || !of.Law || !of.Public) {
					continue
				}
				says := slices.Concat(f.Requires, f.Ensures)
				if of := f.Implements; of != nil {
					says = slices.Concat(says, of.Requires, of.Checks)
				}
				known := true
				for _, e := range says {
					inside(e, func(e *core.Expr) bool {
						known = known && (all.Def(e.Name) == nil || some.Def(e.Name) != nil)
						return !known
					})
				}
				if known {
					t.Errorf("%s: %s is not loaded, though all that it speaks of is", f.Pos, f.Name)
				}
			}
		})
	}
}

// A string leads to numbers, chance, time and the disk, of which such a program uses next to
// nothing. These limits keep a check from taking long because the library grows.
func TestASmallProgramLoadsLittle(t *testing.T) {
	t.Parallel()
	p := &frontend.Package{Shown: true, Files: map[string]string{"a.sa": "fn exclaimed(said: string) -> string:\n    return said + \"!\"\n"}}
	prog, d := frontend.Load(p, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	if n := len(prog.Fns); n > 350 {
		t.Errorf("%d functions are loaded for a program with only a string", n)
	}
	if n := len(Obligations(prog, true)); n > 60 {
		t.Errorf("a program with only a string has %d claims", n)
	}
}

var lawFor = regexp.MustCompile(`(?m)^(?:pub )?law (\w+)(\[.*?\])?\(([^)]*(?:\([^)]*\)[^)]*)*)\) for (\w+):`)

// What a law says of a function of a built-in type is known in every program that calls the
// function, whether it has type parameters or not.
func TestLawsForBuiltInFunctionsAreLoaded(t *testing.T) {
	t.Parallel()
	inside := map[string]string{"isPlace": "only string itself can name it"}
	spec := func(module string) string {
		for name, text := range std.Module(module) {
			if path.Base(name) == "spec.sa" {
				return text
			}
		}
		return ""
	}
	found := 0
	for _, m := range std.Modules() {
		m := strings.ReplaceAll(m, "::", "/")
		if frontend.TypeAt(m) == "" {
			continue
		}
		for _, l := range lawFor.FindAllStringSubmatch(spec(m), -1) {
			law, generics, about := l[1], l[2], l[4]
			params := strings.ReplaceAll(l[3], "effects: List[Effect]", "did: List[effects.Effect]")
			if found++; inside[about] != "" {
				continue
			}
			var args []string
			for _, p := range regexp.MustCompile(`(\w+): `).FindAllStringSubmatch(params, -1) {
				args = append(args, p[1])
			}
			call := args[0] + "." + about + "(" + strings.Join(args[1:], ", ") + ")"
			if of := frontend.TypeAt(m); !strings.HasPrefix(params, args[0]+": "+of) { // no method of it
				call = of + "." + about + "(" + strings.Join(args, ", ") + ")"
			}
			text := "lemma asks" + generics + "(" + params + "):\n    ensure " + call + " == " + call + "\n    pass\n"
			prog, d := frontend.Load(&frontend.Package{Shown: true, Files: map[string]string{"a.sa": text}}, std.Module)
			if d != nil {
				t.Errorf("%s: %v\n%s", law, d, text)
				continue
			}
			known := false
			(&gen{prog: prog, stdProved: true}).about(func(s *core.Spec, by *core.Fn) {
				known = known || by.Module == m && strings.Contains(s.Name, law)
			})
			if !known {
				t.Errorf("%s of %s is not known where %s is called", law, m, about)
			}
		}
	}
	if found < 13 {
		t.Errorf("only %d laws were found", found)
	}
}
