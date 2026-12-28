package toolchain

import (
	"iter"
	"path/filepath"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/ir"
	"github.com/saru-lang/saru/pkg/native"
)

type way struct{ name, exe string }

// ways makes a program as saru does, and one that runs only the code that is proved: on every
// processor it does without the instructions that ir.Skilled is for, and without vectors in
// loops. Nobody can ask saru for the second one.
func ways(t *testing.T, code, spec, fn string) []way {
	t.Helper()
	exe := filepath.Join(t.TempDir(), "bare")
	prog := loaded(t, code, spec)
	usual := programOf(t, prog, fn)
	made, err := executable(prog, prog.Fn(fn), bare(tested(t)))
	if err != nil {
		t.Fatal(err)
	}
	if err := writeProgram(exe, made); err != nil {
		t.Fatal(err)
	}
	return []way{{"as made", usual}, {"bare", exe}}
}

func bare(target string) native.Options {
	return native.Options{CheckMemory: true, Target: target, Trial: ir.Trial{Bare: true}, Without: []string{"vectorize"}}
}

// inEachWay runs a test with each of the ways to make its program.
func inEachWay(t *testing.T, code, spec, fn string, test func(t *testing.T, exe string)) {
	t.Helper()
	for _, way := range ways(t, code, spec, fn) {
		t.Run(way.name, func(t *testing.T) {
			t.Parallel()
			test(t, way.exe)
		})
	}
}

// Each function that the processor does in place of the library is in a program that is
// compared with Go in both ways, and none is in a bare one.
func TestSkillsAreCompared(t *testing.T) {
	t.Parallel()
	for _, target := range targets(t) {
		found := map[string]bool{}
		for _, code := range []string{hashes, seals, modes, hpkes, bigCode, sums, unforeseen} {
			prog := loaded(t, code, bytesToBytes)
			for _, bare := range []bool{false, true} {
				funcs, err := ir.Compile(prog, prog.Fn("f"), true, target, ir.Trial{Bare: bare}, &ir.Copies{}, func(*ir.Func) {})
				if err != nil {
					t.Fatal(err)
				}
				for name := range skillsIn(funcs) {
					if found[name] = true; bare {
						t.Errorf("%s: a bare program has the instructions for %s", target, name)
					}
				}
			}
		}
		for name := range ir.Skilled {
			if !found[name] {
				t.Errorf("%s: no test compares %s", target, name)
			}
		}
	}
}

// skillsIn gives the functions of the library that the processor does.
func skillsIn(funcs []*ir.Func) iter.Seq[string] {
	return func(yield func(string) bool) {
		for _, f := range funcs {
			for _, b := range f.Blocks {
				for _, v := range b.Values {
					if name, ok := strings.CutPrefix(v.Sym, "."+ir.Skill); ok && !yield(name) {
						return
					}
				}
			}
		}
	}
}
