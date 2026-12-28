package toolchain

import (
	"fmt"
	"slices"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/prover"
	"github.com/saru-lang/saru/pkg/verify"
	"github.com/saru-lang/saru/std"
)

// ofParts repeats a text for each number below n, with a name made of letters for #
// and the number for @.
func ofParts(n int, text string) string {
	var b strings.Builder
	for i := range n {
		letter := func(d int) string { return string(rune('a' + i/d%10)) }
		b.WriteString(strings.NewReplacer("#", letter(100)+letter(10)+letter(1), "@", fmt.Sprint(i)).Replace(text))
	}
	return b.String()
}

const totals = `
fn total(xs: List[int]) -> int:
    decreases len(xs)
    if len(xs) == 0:
        return 0
    return xs[0] + total(xs[1:])
`

// growing makes packages of any size.
var growing = map[string]func(n int) map[string]string{
	"functions": func(n int) map[string]string {
		return map[string]string{
			"spec.sa": ofParts(n, "\nfn run#(n: int) -> int:\n    require 0 <= n <= 1000\n    ensure result == n * (@ + 2)\n"),
			"a.sa":    ofParts(n, "\nimpl run#(n: int) -> int:\n    mut out = 0\n    for i in range(n):\n        invariant out == i * (@ + 2)\n        out += @ + 2\n    return out\n"),
		}
	},
	"calls of the one before": func(n int) map[string]string {
		spec, code := &strings.Builder{}, &strings.Builder{}
		before := "n"
		for i := range n {
			name := strings.TrimSpace(ofParts(i+1, " #")[4*i:])
			fmt.Fprintf(spec, "\nfn run%s(n: int) -> int:\n    require 0 <= n <= 1000\n    ensure result == n + %d\n", name, i+1)
			fmt.Fprintf(code, "\nimpl run%s(n: int) -> int:\n    return %s + 1\n", name, before)
			before = "run" + name + "(n)"
		}
		return map[string]string{"spec.sa": spec.String(), "a.sa": code.String()}
	},
	"laws about one function": func(n int) map[string]string {
		return map[string]string{
			"spec.sa": totals + ofParts(n, "\nlaw adds#(a: int):\n    ensure total([a, @]) == a + @\n"),
			"a.sa":    ofParts(n, "\nproof adds#(a: int):\n    pass\n"),
		}
	},
	"lemmas by induction": func(n int) map[string]string {
		return map[string]string{
			"spec.sa": totals,
			"a.sa":    ofParts(n, "\nlemma adds#(a: List[int], b: int):\n    ensure total(a + [b + @]) == total(a) + b + @\n    decreases len(a)\n    if len(a) > 0:\n        assert (a + [b + @])[1:] == a[1:] + [b + @]\n        adds#(a[1:], b)\n"),
		}
	},
	"cases": func(n int) map[string]string {
		return map[string]string{
			"spec.sa": "type T = " + strings.TrimPrefix(ofParts(n, " | C@(n: int)"), " | ") + "\n\nfn of(t: T) -> int:\n    ensure result >= 0\n",
			"a.sa":    "impl of(t: T) -> int:\n    match t:\n" + ofParts(n, "        case C@(_): return @\n"),
		}
	},
}

// The search takes steps in line with the size of a package. Only each of many laws
// about one function is compared with what the others speak of, which costs little.
func TestStepsGrowWithTheCode(t *testing.T) {
	for name, make := range growing {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			var each []int
			for _, n := range []int{50, 100, 200, 400} {
				r := check(t, make(n))
				for _, d := range r.Diagnostics {
					t.Fatal(d)
				}
				each = append(each, r.Steps/n)
			}
			if first, last := each[0], each[len(each)-1]; last > 2*first {
				t.Errorf("a part takes %v steps in packages of 50, 100, 200 and 400", each)
			}
		})
	}
}

// One function never takes more than its limit and that of the claim it is at.
//
// [spec: proving/one-limit-for-a-function]
func TestOneFunctionHasALimit(t *testing.T) {
	spec := "fn run(n: int) -> int:\n    require 0 <= n <= 1000\n    ensure result >= 0\n"
	for name, body := range map[string]func(n int) string{
		"statements": func(n int) string {
			var b strings.Builder
			b.WriteString("    x0 = n\n")
			for i := range n {
				fmt.Fprintf(&b, "    x%d = x%d + 1\n", i+1, i)
			}
			fmt.Fprintf(&b, "    return x%d\n", n)
			return b.String()
		},
		"branches": func(n int) string {
			return "    mut x = 0\n" + ofParts(n, "    if n > @:\n        x += 1\n") + "    return x\n"
		},
		"invariants": func(n int) string {
			return ofParts(n, "    mut x@ = @\n") + "    for i in range(n):\n" + ofParts(n, "        invariant x@ == i + @\n") +
				ofParts(n, "        x@ += 1\n") + "    return " + strings.TrimPrefix(ofParts(n, " - n + x@"), " - n + ") + "\n"
		},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			for _, n := range []int{25, 50, 100, 200, 400} {
				r := check(t, map[string]string{"spec.sa": spec, "a.sa": "impl run(n: int) -> int:\n" + body(n)})
				if r.Steps > verify.FunctionLimit+prover.Limit {
					t.Errorf("%d parts took %d steps", n, r.Steps)
				}
				if r.OK == (len(r.Diagnostics) > 0 && r.Diagnostics[0].Code == "too-much") {
					t.Errorf("%d parts: %v", n, r.Diagnostics[0])
				}
				if n == 25 && !r.OK {
					t.Error("already 25 parts are too much")
				}
			}
		})
	}
}

// What was proved before makes a check faster and changes nothing of what it says.
//
// [spec: proving/one-limit]
func TestKeptProofsChangeNoVerdict(t *testing.T) {
	big := growing["functions"](3)
	for name, files := range map[string]map[string]string{
		"proved": big,
		"ranges of loops": {"a.sa": `
fn sums(xs: List[int]) -> int:
    require len(xs) <= 1000 and all(0 <= x <= 1000 for x in xs)
    mut n = 0
    for x in xs:
        n += x
    return n
`},
		"a loop of no matter ahead of one with ranges": {"a.sa": `
fn sums(xs: List[int]) -> int:
    require len(xs) <= 1000 and all(0 <= x <= 1000 for x in xs)
    mut left = 5
    mut goesOn = true
    while goesOn:
        invariant 0 <= left
        decreases left + (1 if goesOn else 0)
        if left == 0:
            goesOn = false
        else:
            left -= 1
    mut n = 0
    for x in xs:
        n += x
    return n
`},
		"smaller cases of a lemma": {"spec.sa": totals, "a.sa": `
lemma notBelow(xs: List[int]):
    require all(x >= 0 for x in xs)
    ensure total(xs) >= 0
    decreases len(xs)
    pass
`},
		"one claim fails": {"spec.sa": totals, "a.sa": `
lemma below(xs: List[int]):
    require all(x >= 0 for x in xs)
    ensure total(xs) >= 1
    decreases len(xs)
    pass

fn sums(xs: List[int]) -> int:
    require len(xs) <= 1000
    mut n = 0
    for x in xs:
        n += x
    return n
`},
		"what the types say": {"a.sa": lowNumbers + `
lemma holds(xs: List[Small], i: int):
    require 0 <= i < len(xs)
    ensure xs[i].n < 10
    pass

lemma fails(xs: List[Small], i: int):
    require 0 <= i < len(xs)
    ensure xs[i].n < 9
    pass
`},
		"too much": {"a.sa": "fn run(n: int) -> int:\n    require 0 <= n <= 1000\n    mut x = 0\n" + ofParts(300, "    if n > @:\n        x += 1\n") + "    return x\n"},
	} {
		t.Run(name, func(t *testing.T) {
			t.Setenv("SARU_CACHE", t.TempDir())
			anew := 0
			says := func() string {
				r := check(t, files)
				anew = r.Proved - r.Reused
				return fmt.Sprintf("%d steps, %d proved, %d untried, %v", r.Steps, r.Proved, r.Untried, r.Diagnostics)
			}
			first := says()
			for range 2 {
				if again := says(); again != first {
					t.Errorf("at first: %s\nthen: %s", first, again)
				}
				if anew > 0 {
					t.Errorf("another check proves %d claims anew", anew)
				}
			}
		})
	}
}

// What a def may count on depends on which ones come ahead of it, so their order is
// that of the files.
func TestLoadingKeepsTheOrder(t *testing.T) {
	t.Parallel()
	names := func() (out []string) {
		prog, d := frontend.Load(&frontend.Package{Files: map[string]string{
			"a.sa": "fn first(s: string) -> int:\n    return s.trim().countBytes() + len(s.split(\",\"))\n",
		}, Shown: true}, std.Module)
		if d != nil {
			t.Fatal(d)
		}
		for _, d := range prog.Defs {
			out = append(out, d.Name)
		}
		return out
	}
	first := names()
	for range 4 {
		if again := names(); !slices.Equal(again, first) {
			t.Fatalf("%v\nand then %v", first, again)
		}
	}
}

// A function that may take more than the limits is searched once, and counts as one that needs
// it only if the limits do not do.
func TestAllowedIsTakenWhereNeeded(t *testing.T) {
	t.Parallel()
	program := func(n int) map[string]string {
		return map[string]string{
			"spec.sa": "fn run(n: int) -> int:\n    require 0 <= n <= 1000\n    ensure result >= 0\n",
			"a.sa": "impl run(n: int) -> int:\n" + ofParts(n, "    mut x@ = @\n") + "    for i in range(n):\n" + ofParts(n, "        invariant x@ == i + @\n") +
				ofParts(n, "        x@ += 1\n") + "    return x0\n",
		}
	}
	with := func(n, allowed int) *Result {
		t.Helper()
		o := Options{}
		if allowed > 0 {
			o.allowed = map[string]int{"run": allowed}
		}
		r, err := CheckWith(write(t, program(n)), o)
		if err != nil {
			t.Fatal(err)
		}
		return r
	}
	plain, few := with(5, 0), with(5, 20*verify.FunctionLimit)
	if !plain.OK || !few.OK || len(few.Over) > 0 || few.Steps != plain.Steps {
		t.Errorf("a small function took %d steps, and with an allowance %d, over %v", plain.Steps, few.Steps, few.Over)
	}
	if r := with(150, 0); r.OK {
		t.Errorf("150 parts take only %d steps", r.Steps)
	}
	if r := with(150, 20*verify.FunctionLimit); !r.OK || r.Over["run"] != r.Steps || r.Steps <= verify.FunctionLimit {
		t.Errorf("150 parts with an allowance took %d steps, over %v: %v", r.Steps, r.Over, r.Diagnostics)
	}
}

// What has no variables is computed, however much was said before it.
func TestClosedClaimsAreComputed(t *testing.T) {
	t.Parallel()
	r := check(t, map[string]string{"a.sa": `
fn turned(x: int, n: int) -> int:
    decreases n
    if n <= 0:
        return x
    return turned((x * 75 + 74) % 65537, n - 1)

lemma far():
    ensure all(0 <= turned(x, 1000) and turned(x, 1000) < 65537 for x in range(16))
`})
	if !r.OK || r.Steps > 100000 {
		t.Errorf("%d steps: %v", r.Steps, r.Diagnostics)
	}
	t.Log(r.Steps)
}
