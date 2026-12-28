package toolchain

import (
	"testing"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/verify"
	"github.com/saru-lang/saru/std"
)

// A value that is put together from all the fields of another one is that value, however a proof
// comes to it: Shared.new(x.value) is x.
func TestAValueMadeOfItsOwnFields(t *testing.T) {
	t.Parallel()
	const types = `type Box(value: int)

type Two(a: int, b: int)

type Held(more: int, box: Box)

type Next = End | Add(more: List[int], next: Shared[Next])

fn boxes(box: Box, n: int) -> List[Box]:
    decreases n
    return [] if n <= 0 else boxes(box, n - 1) + [box]

fn pairs(two: Two, n: int) -> List[Two]:
    decreases n
    return [] if n <= 0 else pairs(two, n - 1) + [two]

fn hold(held: Held, n: int) -> List[Held]:
    decreases n
    return [] if n <= 0 else hold(held, n - 1) + [held]

fn total(next: Next, n: int) -> List[int]:
    decreases n
    return [] if n <= 0 else total(next, n - 1) + [n]

fn added(next: Next, n: int) -> List[int]:
    return total(Add([1], Shared.new(next)), n)

fn eachNext(next: Next, n: int) -> List[Next]:
    decreases n
    return [] if n <= 0 else eachNext(next, n - 1) + [next]

fn ofParts(more: List[int], next: Shared[Next], n: int) -> List[Next]:
    return eachNext(Add(more, next), n)

type Told(n: int, ghost was: int)

fn eachTold(told: Told, n: int) -> List[Told]:
    decreases n
    return [] if n <= 0 else eachTold(told, n - 1) + [told]

fn ofNumber(value: int, n: int) -> List[Box]:
    return boxes(Box(value), n)

`
	for name, c := range map[string]struct {
		code  string
		holds bool
	}{
		"one field":                 {"lemma told(x: Box, n: int, xs: List[Box]):\n    require boxes(Box(x.value), n) == xs\n    ensure boxes(x, n) == xs\n    pass\n", true},
		"two fields":                {"lemma told(x: Two, n: int, xs: List[Two]):\n    require pairs(Two(x.a, x.b), n) == xs\n    ensure pairs(x, n) == xs\n    pass\n", true},
		"in another order":          {"lemma told(x: Two, n: int, xs: List[Two]):\n    require pairs(Two(x.b, x.a), n) == xs\n    ensure pairs(x, n) == xs\n    pass\n", false},
		"of two values":             {"lemma told(x: Two, y: Two, n: int, xs: List[Two]):\n    require pairs(Two(x.a, y.b), n) == xs\n    ensure pairs(x, n) == xs\n    pass\n", false},
		"within a value":            {"lemma told(x: Box, n: int, xs: List[Held]):\n    require hold(Held(1, Box(x.value)), n) == xs\n    ensure hold(Held(1, x), n) == xs\n    pass\n", true},
		"a Shared":                  {"lemma told(x: Shared[Next], n: int, xs: List[int]):\n    require total(Add([1], Shared.new(x.value)), n) == xs\n    ensure total(Add([1], x), n) == xs\n    pass\n", true},
		"of which a size is spoken": {"lemma sized(x: Next):\n    require size(x) > 3\n    ensure size(x) > 2\n    pass\n\nlemma told(x: Shared[Next], n: int, xs: List[int]):\n    require total(Add([1], Shared.new(x.value)), n) == xs\n    ensure total(Add([1], x), n) == xs\n    pass\n", true},
		"another Shared":            {"lemma told(x: Shared[Next], y: Shared[Next], n: int, xs: List[int]):\n    require total(Add([1], Shared.new(y.value)), n) == xs\n    ensure total(Add([1], x), n) == xs\n    pass\n", false},
		"once a def is written out": {"lemma told(x: Box, n: int):\n    ensure ofNumber(x.value, n) == boxes(x, n)\n    pass\n", true},
		"with a Shared in it":       {"lemma told(x: Shared[Next], n: int):\n    ensure added(x.value, n) == total(Add([1], x), n)\n    pass\n", true},
		"within a value once a def is written out":         {"fn heldOf(value: int, n: int) -> List[Held]:\n    return hold(Held(1, Box(value)), n)\n\nlemma told(x: Box, n: int):\n    ensure heldOf(x.value, n) == hold(Held(1, x), n)\n    pass\n", true},
		"within another value once it is":                  {"fn heldOf(value: int, n: int) -> List[Held]:\n    return hold(Held(1, Box(value)), n)\n\nlemma told(x: Box, n: int):\n    ensure heldOf(x.value, n) == hold(Held(2, x), n)\n    pass\n", false},
		"and no other one":                                 {"lemma told(x: Box, y: Box, n: int):\n    ensure ofNumber(y.value, n) == boxes(x, n)\n    pass\n", false},
		"of a case that it may not be":                     {"lemma told(x: Next, n: int):\n    ensure x is Add implies total(Add([], x.next), n) == total(x, n)\n    pass\n", false},
		"of a case that is open":                           {"lemma told(x: Next, n: int, xs: List[Next]):\n    require eachNext(Add(x.more, x.next), n) == xs\n    ensure eachNext(x, n) == xs\n    pass\n", false},
		"of a case that is open once a def is written out": {"lemma told(x: Next, n: int):\n    ensure ofParts(x.more, x.next, n) == eachNext(x, n)\n    pass\n", false},
		"of a case that is known":                          {"lemma told(x: Next, n: int):\n    require x is Add\n    ensure ofParts(x.more, x.next, n) == eachNext(x, n)\n    pass\n", true},
		"with a field for proofs":                          {"lemma told(x: Told, n: int):\n    ensure eachTold(Told(x.n, x.was), n) == eachTold(x, n)\n    pass\n", true},
		"with another one for proofs":                      {"lemma told(x: Told, was: int, n: int):\n    ensure eachTold(Told(x.n, was), n) == eachTold(x, n)\n    pass\n", false},
		"what always holds":                                {ranged("        self.low += by\n        self.high += by\n        return Range(self.low, self.high)\n"), true},
		"what does not hold yet":                           {ranged("        self.low += by\n        out = Range(self.low, self.high)\n        self.high += by\n        return out if out.low == self.low and out.high == self.high else self.clone()\n"), false},
		"and is not known":                                 {ranged("        self.low += by\n        proof:\n            assert self.low <= self.high\n        self.high += by\n        return self.clone()\n"), false},
		"nor of what is made of it":                        {ranged("        self.low += by\n        proof:\n            assert Range(self.low, self.high).low <= self.high\n        self.high += by\n        return self.clone()\n"), false},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			r := check(t, map[string]string{"a.sa": types + c.code})
			if r.OK != c.holds || !c.holds && r.Diagnostics[0].Code != "unproved" {
				t.Errorf("proved %v: %v", r.OK, r.Diagnostics)
			}
		})
	}
	const issue = `fn step(next: Next, given: List[int]) -> List[int]:
    decreases size(next), 0, 0
    match next:
        case End: return given
        case Add(more, rest): return steps(rest.value, given + more, len(given))

fn steps(next: Next, values: List[int], n: int) -> List[int]:
    decreases size(next), 1, n
    if n <= 0 or n > len(values):
        return []
    return steps(next, values, n - 1) + step(next, [values[n - 1]])

law carried(next: Shared[Next], values: List[int], n: int):
    require steps(Add([1], Shared.new(next.value)), values, n) == values
    ensure steps(Add([1], next), values, n) == values
`
	r := check(t, map[string]string{"spec.sa": "type Next = End | Add(more: List[int], next: Shared[Next])\n\n" + issue, "a.sa": "proof carried(next: Shared[Next], values: List[int], n: int):\n    pass\n"})
	if !r.OK {
		t.Errorf("of two defs that call each other: %v", r.Diagnostics)
	}
}

// ranged is a type whose two numbers a method changes one after the other.
func ranged(body string) string {
	return "type Range(low: int, high: int) implements Clone:\n    invariant self.low <= self.high\n\n    fn shift(mut self, by: int) -> Range:\n        require 0 <= by < 9 and 0 <= self.low and self.high < 99\n        ensure result == self\n" + body
}

// Only the library has types with a drop. What is done when such a value is given up depends on
// what it is, so one made of the same fields is the same to a proof, and any other one is not.
func TestAValueWithADropMadeAgain(t *testing.T) {
	t.Parallel()
	for made, holds := range map[string]bool{"Door(x.n, x.wide)": true, "Door(x.wide, x.n)": false, "Door(x.n, y.wide)": false} {
		code := "type Door(n: int, wide: int):\n    fn drop(self):\n        ensure effects == []\n        pass\n\nfn each(x: Door, n: int) -> List[Door]:\n    decreases n\n    return [] if n <= 0 else each(x, n - 1) + [x]\n\nlemma told(x: Door, y: Door, n: int):\n    ensure each(" + made + ", n) == each(x, n)\n    pass\n"
		prog, d := frontend.Load(&frontend.Package{Shown: true, Std: true, Files: map[string]string{"a.sa": code}}, std.Module)
		if d != nil {
			t.Fatal(d)
		}
		r, err := verify.Verify(prog, verify.Options{StdProved: true, Proofs: t.TempDir()})
		if err != nil {
			t.Fatal(err)
		}
		if (len(r.Failures) == 0) != holds || r.Proved == 0 {
			t.Errorf("%s: %d proved, %v", made, r.Proved, r.Failures)
		}
	}
}
