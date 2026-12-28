package toolchain

import (
	"slices"
	"strings"
	"testing"
)

// What a claim lacks is told where the rules for written steps stop.
//
// [spec: proving/kind-of-step]
func TestKindOfStepThatIsMissing(t *testing.T) {
	const about = "fn total(xs: List[int]) -> int:\n    decreases len(xs)\n    return 0 if len(xs) == 0 else xs[0] + total(xs[1:])\n" +
		"fn pairs(n: int) -> int:\n    return total([n, n])\n" +
		"fn half(n: int) -> int:\n    require 0 <= n <= 100\n    ensure 0 <= result <= n\n"
	for name, c := range map[string]struct{ code, says string }{
		"a product":         {"lemma f(a: int, b: int):\n    require a >= 1 and b >= 1\n    ensure a * b >= 3\n    pass\n", "a product of two unknowns"},
		"one of several":    {"lemma f(a: int, b: int):\n    require a == 1 or a == 2\n    ensure a == b\n    pass\n", "it is known that a == 1 or a == 2, but not which"},
		"a call in another": {"lemma f(n: int, k: int):\n    ensure pairs(n) == k\n    pass\n", "the meaning of a call is taken once"},
		"a float":           {"fn one(x: f64) -> int:\n    return 1 if x < 2.0 else 0\nlemma f():\n    ensure one(1.0 + 0.5) == 1\n    pass\n", "no proof knows what the + of two f64 gives"},
		"only a promise":    {"lemma f():\n    ensure total([half(10)]) == 5\n    pass\n", "cannot be computed, since half has only a promise"},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			r := check(t, map[string]string{"spec.sa": about, "a.sa": "impl half(n: int) -> int:\n    return n // 2\n" + c.code})
			if len(r.Diagnostics) != 1 || !strings.Contains(r.Diagnostics[0].Note, c.says) {
				t.Errorf("not %q: %v", c.says, r.Diagnostics)
			}
		})
	}
}

// [spec: proving/the-others-are-proved]
func TestMistakesAreNotTakenAtTheirWord(t *testing.T) {
	t.Parallel()
	dir := write(t, map[string]string{"a.sa": "lemma f(n: int):\n    ensure n + n == 2 * n\n    assert x\n\nlemma h(n: int):\n    ensure n + 1 > n\n    pass\n\nlemma g(n: int):\n    ensure n + n == 2 * n\n    f(n)\n    h(n)\n"})
	r, err := CheckWith(dir, Options{Only: "g"})
	if err != nil {
		t.Fatal(err)
	}
	if !slices.Equal(r.Trusted, []string{"h"}) || r.OK {
		t.Errorf("taken at their word: %v, with %v", r.Trusted, r.Diagnostics)
	}
}

// A proof in code speaks of the function of the spec by its name, and the claim about the result
// has its meaning in its place. The two are taken for the same.
//
// [spec: proving/steps-in-full]
func TestResultsAreKnownByTheNameOfTheSpec(t *testing.T) {
	t.Parallel()
	r := check(t, map[string]string{"spec.sa": `fn isStop(c: int) -> bool:
    return c == ' ' or c == ','

fn wordEnd(s: bytes, at: int) -> end: int:
    require 0 <= at <= len(s)
    ensure at <= end <= len(s)
    decreases len(s) - at
    return at if at < 0 or at >= len(s) or isStop(s[at]) else wordEnd(s, at + 1)
`, "word.sa": `impl wordEnd(s: bytes, at: int) -> int:
    mut end = at
    while end < len(s) and not isStop(s[end]):
        invariant at <= end <= len(s)
        invariant wordEnd(s, end) == wordEnd(s, at)
        decreases len(s) - end
        proof:
            assert wordEnd(s, end) == wordEnd(s, end + 1)
        end += 1
    proof:
        assert wordEnd(s, end) == end
    return end
`})
	if !r.OK || len(r.Searched) > 0 {
		t.Errorf("searched for %v: %v", r.Searched, r.Diagnostics)
	}
}
