package toolchain

import (
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/interp"
)

// A claim that no proof can show, because a function that it speaks of promises too little,
// says so, and whose task the repair is.
//
// [spec: proving/too-weak]
func TestPromisesThatAreTooWeak(t *testing.T) {
	t.Parallel()
	const half = "fn half(n: int) -> int:\n    require 0 <= n <= 100\n    ensure 0 <= result <= n\n"
	const code = "impl half(n: int) -> int:\n    return n // 2\n"
	const forWhom = "before spec.sa:1 says more of half. That is for whoever writes the spec"
	for name, c := range map[string]struct {
		spec, code string
		says       []string // what is said of it, or nothing where no promise is too weak
	}{
		"a law": {half + "law halfOfTen():\n    ensure half(10) == 5\n", code + "proof halfOfTen():\n    pass\n",
			[]string{"half(10) may give ", "spec.sa:5:21 fails, which is half(10) == 5", forWhom}},
		"a law without a proof": {half + "law halfOfTen():\n    ensure half(10) == 5\n", code, []string{"half(10) may give ", forWhom}},
		"a law that holds":      {half + "law halfOfNone():\n    ensure half(0) == 0\n", code + "proof halfOfNone():\n    pass\n", nil},
		"code that relies on it": {half + "fn quarter(n: int) -> int:\n    require 0 <= n <= 100\n    ensure result == n // 4\n",
			code + "impl quarter(n: int) -> int:\n    return half(half(n))\n",
			[]string{"by what half promises, and then quarter(", "write it so that this answer is right too"}},
		"a helper": {"fn first(xs: List[int]) -> int:\n    require len(xs) > 0\n    ensure true\n", `impl first(xs: List[int]) -> int:
    return xs[place(xs)]

fn place(xs: List[int]) -> int:
    ensure result >= 0
    mut at = 0
    for i, x in xs:
        invariant at >= 0
        if x > 3:
            at = i
    return at
`, []string{"by what place promises", "out of range", "before the ensure lines of place at a.sa:4 say more"}},
		"a helper that changes a list": {"fn first(n: int) -> int:\n    ensure result == n\n", `impl first(n: int) -> int:
    mut out: List[int] = []
    put(mut out, n)
    return out[0]

fn put(mut out: List[int], n: int):
    ensure len(out) == len(old(out)) + 1
    out.push(n)
`, []string{" may leave ", " in out by what put promises"}},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			var weak []string
			for _, d := range check(t, map[string]string{"spec.sa": c.spec, "a.sa": c.code}).Diagnostics {
				if d.Weak != "" {
					weak = append(weak, d.Weak)
				} else if c.says == nil {
					t.Error(d)
				}
			}
			if len(c.says) == 0 && len(weak) == 0 {
				return
			}
			if len(c.says) == 0 || len(weak) != 1 {
				t.Fatalf("%q, not %q", weak, c.says)
			}
			for _, s := range c.says {
				if !strings.Contains(weak[0], s) {
					t.Errorf("%q is not in %q", s, weak[0])
				}
			}
		})
	}
}

// A number that a loop makes from itself has no limit per round, so the advice is what
// limits it, and with that the loop is proved.
func TestLoopThatMultiplies(t *testing.T) {
	t.Parallel()
	const spec = `fn power(n: int) -> int:
    require n <= 40
    decreases n
    if n <= 0:
        return 1
    return 2 * power(n - 1)
`
	const code = `impl power(n: int) -> int:
    mut out = 1
    mut left = n
    while left > 0:
        decreases left
        invariant left <= n and power(n) == out * power(left)
        STEPS
        out = out * 2
        left -= 1
    return out
`
	const steps = `proof:
            assert power(40) == 1_099_511_627_776
            powerRises(left, n)
            powerRises(n, 40)`
	const lemma = `
lemma powerRises(n: int, m: int):
    require 0 <= n <= m
    ensure 1 <= power(n) <= power(m)
    decreases m
    pass
`
	ds := check(t, map[string]string{"spec.sa": spec, "a.sa": strings.Replace(code, "STEPS", "pass", 1)}).Diagnostics
	const advice = "each round of the loop in line 4 makes out from itself, so an invariant has to limit out; power(n) == out * power(left) does with lemmas that show 1 <= power(left) and limit power(n)"
	if len(ds) != 1 || !strings.Contains(ds[0].Message, advice) {
		t.Errorf("%v, not %q", ds, advice)
	}
	accepted(t, map[string]string{"spec.sa": spec, "a.sa": strings.Replace(code, "STEPS", steps, 1) + lemma})
}

// Another answer of a function only shows that a claim has no proof if all others can still
// keep what they promise of it.
func TestAnswersThatNoFunctionsGive(t *testing.T) {
	t.Parallel()
	const spec = `fn half(n: int) -> int:
    require 0 <= n <= 100
    ensure 0 <= result <= n

fn quarter(n: int) -> int:
    require 0 <= n <= 100
    ensure result <= half(half(n)) <= result

fn same(n: int) -> int:
    require 0 <= n <= 100
    ensure result <= half(half(n)) <= result

fn small(n: int) -> int:
    require 0 <= n <= 100
    ensure result <= 50
`
	const code = "impl half(n: int) -> int:\n    return n // 2\n\nimpl quarter(n: int) -> int:\n    return n // 4\n\nimpl same(n: int) -> int:\n    return quarter(n)\n\nimpl small(n: int) -> int:\n    return half(n)\n"
	r := check(t, map[string]string{"spec.sa": spec, "a.sa": code})
	for name, weak := range map[string]bool{"same": false, "small": true} {
		if w := interp.Weak(r.program, r.program.Fn(name)); (w != nil) != weak {
			t.Errorf("%s: %v", name, w)
		}
	}
}
