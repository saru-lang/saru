package toolchain

import (
	"errors"
	"fmt"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"sync"
	"sync/atomic"
	"testing"

	"github.com/saltbo/attest/pkg/arm64"
	"github.com/saltbo/attest/pkg/core"
	"github.com/saltbo/attest/pkg/frontend"
	"github.com/saltbo/attest/pkg/interp"
	"github.com/saltbo/attest/pkg/kernel"
	"github.com/saltbo/attest/pkg/macho"
	"github.com/saltbo/attest/pkg/prover"
	"github.com/saltbo/attest/pkg/verify"
	"github.com/saltbo/attest/std"
)

var packages = []string{"../../examples/basics", "../../examples/search"}

func load(t *testing.T, dir string) map[string]string {
	t.Helper()
	files, err := read(dir)
	if err != nil {
		t.Fatal(err)
	}
	return files
}

func write(t *testing.T, files map[string]string) string {
	t.Helper()
	dir := t.TempDir()
	for n, s := range files {
		if err := os.WriteFile(filepath.Join(dir, n), []byte(s), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	return dir
}

func check(t *testing.T, files map[string]string) *Result {
	t.Helper()
	r, err := Check(write(t, files))
	if err != nil {
		t.Fatal(err)
	}
	return r
}

func TestExamplesAreProved(t *testing.T) {
	for _, p := range append([]string{"../../examples/ledger", "../../examples/json"}, packages...) {
		r := check(t, load(t, p))
		for _, d := range r.Diagnostics {
			t.Errorf("%s\n goal %s\n facts %s", d, d.Goal, strings.Join(d.Facts, "\n  "))
		}
	}
}

func TestWrongCodeIsRejected(t *testing.T) {
	const spec = `
def total(xs: list[int], n: int) -> int:
    decreases n
    if n <= 0: return 0
    return total(xs, n - 1) + xs[n - 1]
spec double(x: int) -> int:
    require -100 <= x <= 100
    return 2 * x
spec first(xs: list[int]) -> int:
    require len(xs) > 0
    return xs[0]
spec wide(x: int) -> int:
    return x + 1
law grows(x: int):
    check x * x > x
spec clear(before: list[int]) -> after: list[int]:
    check len(after) == len(before)
    check all(x == 0 for x in after)
`
	cases := []struct{ name, impl, code, counter string }{
		{"wrong answer", `fn double(x: i64) -> i64 implements double { return x * 3; }`, "unproved", "double("},
		{"overflow", `fn wide(x: i64) -> i64 implements wide { return x + 1; }`, "unproved", "wide(9223372036854775807) fails: i64 overflow"},
		{"out of range", `fn first(xs: &[i64]) -> i64 implements first { return xs[len(xs)]; }`, "unproved", "out of range"},
		{"endless loop", `fn double(x: i64) -> i64 implements double { while x == x decreases 0 { } return 2 * x; }`, "unproved", "does not finish"},
		{"does nothing", `fn clear(xs: &mut [i64]) implements clear { }`, "unproved", "clear("},
		{"weaker contract", `fn first(xs: &[i64]) -> i64 implements first requires len(xs) > 5 { return xs[0]; }`, "weakened-spec", ""},
		{"circular lemma", `proof fn lie(x: int) ensures 1 == 2 decreases x { proof lie(x); }`, "unproved", ""},
		{"lemma without measure", `proof fn lie(x: int) ensures 1 == 2 { proof lie(x); }`, "termination", ""},
		{"circular lemmas", `proof fn a() ensures 1 == 2 { proof b(); } proof fn b() ensures 1 == 2 { proof a(); }`, "termination", ""},
		{"ghost leaks", `fn double(x: i64) -> i64 implements double { ghost let y = 2 * x; return y; }`, "ghost", ""},
		{"aliasing", `fn two(a: &mut [i64], b: &mut [i64]) { } fn clear(xs: &mut [i64]) implements clear { two(&mut xs, &mut xs); }`, "aliasing", ""},
		{"false law", `proof fn grows(x: int) implements grows { }`, "unproved", "grows("},
		{"used after a move", `fn double(x: i64) -> i64 implements double { let a: Vec<i64> = [x]; let b: Vec<i64> = a; return a[0]; }`, "moved", ""},
		{"moved in a loop", `fn eat(a: Vec<i64>) { } fn double(x: i64) -> i64 implements double { let a: Vec<i64> = []; for i in range(2) { eat(a); } return 2 * x; }`, "moved", ""},
		{"changed while matched", `enum E { A(xs: Vec<i64>), B } fn f(e: &mut E) { match e { A(xs) => { e = B; } B => { } } }`, "borrowed", ""},
		{"used after match take", `enum E { A(xs: Vec<i64>), B } fn f(e: E) -> i64 { match take e { A(xs) => { } B => { } } match e { A(xs) => { return 1; } B => { return 0; } } }`, "moved", ""},
		{"stale fact", `fn poke(xs: &mut [i64]) requires len(xs) > 0 { xs[0] = 1; }
fn clear(xs: &mut [i64]) implements clear { if len(xs) == 1 { xs[0] = 0; poke(&mut xs); assert xs[0] == 0; } }`, "unproved", ""},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			r := check(t, map[string]string{"a.spec": spec, "a.impl": c.impl})
			if r.OK {
				t.Fatal("accepted")
			}
			d := r.Diagnostics[0]
			if d.Code != c.code || !strings.Contains(d.Counterexample, c.counter) {
				t.Fatalf("got %s, counterexample %q", d, d.Counterexample)
			}
		})
	}
}

func TestBadDefIsRejected(t *testing.T) {
	for name, spec := range map[string]string{
		"endless":             "def bad(n: int) -> int:\n decreases n\n return bad(n) + 1\n",
		"false promise":       "def bad(n: int) -> r: int:\n check r > n\n return n\n",
		"promise of itself":   "def bad(n: int) -> r: int:\n decreases n\n check bad(n) == r + 1\n return 0\n",
		"ends by its promise": "def bad(n: int) -> r: int:\n decreases n\n check r < n\n return bad(bad(n)) \n",
	} {
		if check(t, map[string]string{"a.spec": spec}).OK {
			t.Errorf("%s: accepted", name)
		}
	}
}

func TestUnmetSpecIsRejected(t *testing.T) {
	r := check(t, map[string]string{"a.spec": "law sum(x: int):\n check x + x == 2 * x\n"})
	if r.OK || r.Diagnostics[0].Code != "unimplemented-spec" {
		t.Fatal("accepted")
	}
}

func TestChangedSpecNeedsApproval(t *testing.T) {
	files := load(t, packages[1])
	dir := write(t, files)
	if err := Approve(dir); err != nil {
		t.Fatal(err)
	}
	if r, _ := Check(dir); !r.OK || !r.Approved {
		t.Fatal("an approved spec is refused")
	}
	weaker := strings.Replace(files["search.spec"], "check at == -1 or xs[at] == target", "", 1)
	if err := os.WriteFile(filepath.Join(dir, "search.spec"), []byte(weaker), 0o644); err != nil {
		t.Fatal(err)
	}
	if r, _ := Check(dir); r.OK || r.Diagnostics[0].Code != "unapproved-spec" {
		t.Fatal("a weakened spec is accepted")
	}
}

// Every small change to the examples must be refused, or must leave a program
// that still meets its spec on every input tried.
func TestMutants(t *testing.T) {
	swaps := [][2]string{
		{" < ", " <= "}, {" <= ", " < "}, {" > ", " >= "}, {" + 1", " + 2"}, {" + 1", ""}, {" - 1", ""}, {" + ", " - "},
		{" == ", " != "}, {"= 0;", "= 1;"}, {"= 1;", "= 0;"}, {" and ", " or "}, {" or ", " and "}, {"i - 1", "i"}, {"return -1", "return 0"},
	}
	var refused, equivalent atomic.Int32
	var wg sync.WaitGroup
	slots := make(chan struct{}, max(1, runtime.NumCPU()/2))
	for _, dir := range packages {
		files := load(t, dir)
		for name, src := range files {
			if !strings.HasSuffix(name, ".impl") {
				continue
			}
			for _, s := range swaps {
				for at := strings.Index(src, s[0]); at >= 0; {
					mutant := map[string]string{}
					for n, x := range files {
						mutant[n] = x
					}
					mutant[name] = src[:at] + s[1] + src[at+len(s[0]):]
					where := fmt.Sprintf("%q to %q at %d", s[0], s[1], at)
					slots <- struct{}{}
					wg.Add(1)
					go func() {
						defer func() { <-slots; wg.Done() }()
						if !check(t, mutant).OK {
							refused.Add(1)
							return
						}
						equivalent.Add(1)
						prog, _ := frontend.Load(mutant, std.Module)
						for _, f := range prog.Fns {
							if f.Implements == nil {
								continue
							}
							if bad, _ := interp.Counterexample(prog, f); bad != "" {
								t.Errorf("proved a wrong program: %s (%s)", bad, where)
							}
						}
					}()
					next := strings.Index(src[at+1:], s[0])
					if next < 0 {
						break
					}
					at += 1 + next
				}
			}
		}
	}
	wg.Wait()
	t.Logf("%d refused, %d proved and still right", refused.Load(), equivalent.Load())
}

func TestKernelRefusesAlteredProofs(t *testing.T) {
	prog, d := frontend.Load(load(t, packages[0]), std.Module)
	if d != nil {
		t.Fatal(d)
	}
	r := rand.New(rand.NewSource(1))
	for _, o := range verify.Obligations(prog) {
		wrong := kernel.Sequent{Hyps: o.Sequent.Hyps, Goal: kernel.False()}
		if p := prover.Prove(o.Env, o.Sequent); kernel.Check(o.Env, wrong, p) == nil && reachable(o) {
			t.Errorf("a proof of %q also proves False at %s", o.What, o.Pos)
		} else {
			var steps []*kernel.Step
			var walk func(*kernel.Step)
			walk = func(s *kernel.Step) {
				steps = append(steps, s)
				for _, n := range s.Next {
					walk(n)
				}
			}
			walk(p)
			s := steps[r.Intn(len(steps))]
			s.Next = append(s.Next, s)
			if kernel.Check(o.Env, o.Sequent, p) == nil {
				t.Errorf("an altered proof of %q is accepted", o.What)
			}
		}
	}
}

func reachable(o *verify.Obligation) bool {
	return prover.Prove(o.Env, kernel.Sequent{Hyps: o.Sequent.Hyps, Goal: kernel.False()}) == nil
}

func TestMachineCodeAgreesWithInterpreter(t *testing.T) {
	if runtime.GOOS != "darwin" || runtime.GOARCH != "arm64" {
		t.Skip("the only target is macOS on ARM64")
	}
	files := map[string]string{
		"ops.spec": `
spec ops(a: int, b: int) -> int:
    require -1000 <= a <= 1000 and 0 <= b <= 1000
    return (a * b - a + b // 7 + b % 7) * (-1) if a < b and not (a == 3 or b == 5) else a - b
spec even(n: int) -> bool:
    require n >= 0
    return n % 2 == 0
`,
		"ops.impl": `
fn helper(a: i64, b: i64) -> i64
    requires -1000 <= a <= 1000 and 0 <= b <= 1000
    ensures result == a * b - a
{ return a * b - a; }
fn ops(a: i64, b: i64) -> i64 implements ops {
    if a < b and not (a == 3 or b == 5) {
        let h: i64 = helper(a, b);
        return -(h + b // 7 + b % 7);
    }
    return a - b;
}
fn even(n: i64) -> bool implements even { return n % 2 == 0; }
`}
	sources := []map[string]string{files}
	for _, p := range packages {
		sources = append(sources, load(t, p))
	}
	r := rand.New(rand.NewSource(7))
	for _, s := range sources {
		prog, d := frontend.Load(s, std.Module)
		if d != nil {
			t.Fatal(d)
		}
		for _, f := range prog.Fns {
			if f.Implements == nil {
				continue
			}
			code, err := arm64.Program(prog, f, true)
			if errors.Is(err, nil) {
				compare(t, r, prog, f, macho.Executable(code))
			} else if f.Name != "find" {
				t.Error(err)
			}
		}
	}
}

func compare(t *testing.T, r *rand.Rand, prog *core.Program, f *core.Fn, exe []byte) {
	path := filepath.Join(t.TempDir(), f.Name)
	if err := os.WriteFile(path, exe, 0o755); err != nil {
		t.Fatal(err)
	}
	for i := 0; i < 40; i++ {
		var args []*interp.Value
		var text []string
		for _, p := range f.Params {
			ns := make([]int64, 1)
			if p.Type.IsSeq() {
				ns = make([]int64, r.Intn(12))
			}
			for k := range ns {
				ns[k] = r.Int63n(2100) - 1050
				if p.Type.IsSeq() && r.Intn(3) == 0 {
					ns[k] = int64(r.Uint64())
				}
				text = append(text, fmt.Sprint(ns[k]))
			}
			if p.Type.IsSeq() {
				args = append(args, interp.ListValue(ns...))
			} else {
				args = append(args, interp.IntValue(ns[0]))
			}
		}
		out, err := exec.Command(path, text...).Output()
		ok, _ := interp.Admits(prog, f.Implements, args)
		if !ok {
			var exit *exec.ExitError
			if !errors.As(err, &exit) || exit.ExitCode() != arm64.ExitPrecondition {
				t.Fatalf("%s %v: precondition not enforced: %v", f.Name, text, err)
			}
			continue
		}
		if err != nil {
			t.Fatalf("%s %v: %v", f.Name, text, err)
		}
		want, err := interp.Run(prog, f, args)
		if err != nil {
			t.Fatal(err)
		}
		plain := strings.NewReplacer("[", "", "]", "", ",", "").Replace(want.String())
		if got := strings.TrimSpace(string(out)); got != plain {
			t.Fatalf("%s %v: machine code gives %s, interpreter %s", f.Name, text, got, plain)
		}
	}
}
