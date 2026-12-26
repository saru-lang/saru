package toolchain

import (
	"strings"
	"testing"
)

const counting = `
fn total(xs: List[int]) -> int:
    decreases len(xs)
    if len(xs) == 0:
        return 0
    return xs[0] + total(xs[1:])

fn power(n: int) -> int:
    decreases n
    if n <= 0:
        return 1
    return 2 * power(n - 1)

fn digits(n: int) -> int:
    decreases n
    if n <= 9:
        return 1
    return 1 + digits(n // 10)

fn last(xs: List[int], n: int) -> int:
    decreases n
    if n <= 0 or n > len(xs):
        return 0
    return last(xs, n - 1) + xs[n - 1]

fn down(n: int) -> int:
    decreases n
    return 0 if n <= 0 else down(n - 1)

type Tree = Leaf | Fork(left: Tree, right: Tree)

fn leaves(t: Tree) -> int:
    decreases size(t)
    match t:
        case Leaf: return 1
        case Fork(a, b): return leaves(a) + leaves(b)
`

// A lemma with a measure that follows by the induction of its definitions needs
// no steps.
func TestInductionsAreFound(t *testing.T) {
	t.Parallel()
	for name, code := range map[string]string{
		"a list": `
lemma nonNegative(xs: List[int]):
    require all(0 <= x for x in xs)
    ensure total(xs) >= 0
    decreases len(xs)
    pass
`,
		"two definitions together": `
lemma fewDigits(n: int, k: int):
    require 0 <= n < power(k) and k >= 0
    ensure digits(n) <= k + 1
    decreases n
    pass
`,
		"nothing but the measure": `
lemma alike(a: List[int], b: List[int], n: int):
    require 0 <= n <= len(a) and n <= len(b) and all(a[i] == b[i] for i in range(n))
    ensure last(a, n) == last(b, n)
    decreases n
    pass
`,
		"a type that has itself": `
lemma someLeaf(t: Tree):
    ensure leaves(t) >= 1
    decreases size(t)
    pass
`,
		"a step that is no induction": `
lemma doubled(n: int):
    require n >= 0
    ensure power(n) > n
    decreases n
    assert power(0) == 1
`,
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			files := map[string]string{"spec.sa": counting, "a.sa": code}
			for _, d := range check(t, files).Diagnostics {
				t.Errorf("%s\n goal %s\n facts %s", d, d.Goal, strings.Join(d.Facts, "\n  "))
			}
			if again := check(t, files); again.Reused != again.Proved {
				t.Errorf("another check proves %d claims anew", again.Proved-again.Reused)
			}
		})
	}
}

// Each of these is false, and would follow if a case that is no smaller one, or
// one that the lemma does not speak of, were taken for one that is.
func TestInductionsThatShowNothing(t *testing.T) {
	t.Parallel()
	for name, code := range map[string]string{
		"a measure that grows": `
lemma wrong(n: int):
    ensure down(n) == 1
    decreases -n
    pass
`,
		"a measure that stays": `
lemma wrong(n: int, k: int):
    require n > 0
    ensure down(n) == 1
    decreases k
    pass
`,
		"a measure below zero": `
lemma wrong(n: int):
    require n <= 0
    ensure total([n]) == 1
    decreases n
    pass
`,
		"a measure without a lower end": `
lemma wrong(n: int):
    require n <= 5
    ensure down(n) == 1
    decreases n
    pass
`,
		"the first case is wrong": `
lemma wrong(xs: List[int]):
    ensure total(xs) == total(xs) + 1
    decreases len(xs)
    pass
`,
		"the smaller case lacks what is required": `
lemma wrong(xs: List[int]):
    require len(xs) >= 2
    ensure total(xs) == 0
    decreases len(xs)
    pass
`,
		"the least case is not required to hold": `
lemma wrong(n: int):
    require n % 2 == 1
    ensure digits(n) == digits(n - 2)
    decreases n
    pass
`,
		"only one side of a fork": `
lemma wrong(t: Tree):
    ensure leaves(t) == 1
    decreases size(t)
    pass
`,
		"a second number of the measure that grows": `
lemma wrong(n: int, k: int):
    ensure down(k) == 1
    decreases n, -k
    pass
`,
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			r := check(t, map[string]string{"spec.sa": counting, "a.sa": code})
			if len(r.Diagnostics) == 0 {
				t.Fatal("it was proved")
			}
			for _, d := range r.Diagnostics {
				if d.Code != "unproved" || strings.Contains(d.Message, "ends") {
					t.Errorf("another reason than the lemma: %s", d)
				}
			}
		})
	}
}
