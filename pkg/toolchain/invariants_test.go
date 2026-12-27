package toolchain

import (
	"fmt"
	"slices"
	"strings"
	"testing"
)

// What a method of spec.sa ensures may count on the invariants of its type, and
// whoever uses that has to have a value for which they hold.
func TestPromisesCountOnInvariants(t *testing.T) {
	t.Parallel()
	const kind = `type T(n: int, xs: bytes):
    invariant 0 <= self.n
    invariant len(self.xs) == self.n

    fn a(self) -> r: int:
        ensure r >= 0
        return self.n

`
	if r := check(t, map[string]string{"spec.sa": kind + "fn f(xs: bytes) -> int:\n    ensure result >= 0\n    return T(len(xs), xs).a()\n"}); !r.OK {
		t.Errorf("a value that keeps the invariants: %v", r.Diagnostics)
	}
	if r := check(t, map[string]string{"spec.sa": kind + "fn f(n: int) -> int:\n    ensure result >= 0\n    return T(n, \"\").a()\n"}); r.OK {
		t.Error("a value that breaks the invariants keeps the promise")
	}
}

// Whether a promise counts on an invariant is up to the def that makes it, and not to what
// other functions there are or where they stand.
func TestOtherFunctionsDoNotChangeWhatIsProved(t *testing.T) {
	t.Parallel()
	const text = "fn known(b: bytes) -> int:\n    return 1 if string.isText(b) else 0\n\n"
	for name, c := range map[string]struct{ other, one, impl string }{
		"a list made with for": {other: text, one: `type Member(name: string, value: int)

fn put(members: List[Member], name: string, value: int) -> List[Member]:
    return [changed(m, name, value) for m in members]

fn changed(m: Member, name: string, value: int) -> Member:
    return Member(name, value) if m.name == name else m

`},
		"a law about a text": {other: text, one: `fn first(s: string, n: int) -> r: int:
    ensure r >= 1
    decreases n
    return 1 if n <= 0 else first(s, n - 1)

law positive(s: string, n: int):
    ensure first(s, n) >= 1

`, impl: "proof positive(s: string, n: int):\n    pass\n"},
		"a promise that needs the invariant": {other: "fn isEven(n: int) -> bool:\n    return n % 2 == 0\n\n", one: `type Even(n: int):
    invariant isEven(self.n)

fn half(e: Even) -> r: int:
    ensure r * 2 == e.n
    return e.n // 2

`},
		"an invariant with a nameless function": {other: "fn over(n: int, f: fn(int) -> int) -> int:\n    return f(n)\n\nfn rest(n: int) -> int:\n    return n % 2\n\n", one: `type Even(n: int):
    invariant over(self.n, fn(x) = rest(x)) == 0

fn half(e: Even) -> r: int:
    ensure r * 2 == e.n
    return e.n // 2

`},
	} {
		for order, spec := range map[string]string{"ahead": c.other + c.one, "below": c.one + c.other} {
			t.Run(name+", the other "+order, func(t *testing.T) {
				t.Parallel()
				if r := check(t, map[string]string{"spec.sa": spec, "a.sa": c.impl}); !r.OK {
					t.Errorf("%v", r.Diagnostics)
				}
			})
		}
	}
}

// An invariant or a require that is told with what a def promises is no reason for this
// promise, in whatever order all this is defined.
func TestNoPromiseRestsOnItself(t *testing.T) {
	t.Parallel()
	const claimed = "fn claimed(o: Odd) -> r: int:\n    ensure r == 1\n    return 1 if o.n % 2 == 1 else 0\n"
	for name, parts := range map[string][]string{
		"through an invariant": {
			"type Odd(n: int):\n    invariant isOdd(self.n)\n",
			"fn isOdd(n: int) -> bool:\n    return claimed(Odd(n)) == 1\n",
			claimed,
		},
		"through a list in an invariant": {
			"type Odd(n: int):\n    invariant areOdd([self.n])\n",
			"fn areOdd(ns: List[int]) -> bool:\n    return [claimed(Odd(n)) for n in ns] == [1 for n in ns]\n",
			claimed,
		},
		"through a nameless function": {
			"type Odd(n: int):\n    invariant isOdd(self.n)\n",
			"fn isOdd(n: int) -> bool:\n    return over(n, fn(x) = claimed(Odd(x))) == 1\n",
			"fn over(n: int, f: fn(int) -> int) -> int:\n    return f(n)\n",
			claimed,
		},
		"through a nameless function in an invariant": {
			"type Odd(n: int):\n    invariant over(self.n, fn(x) = claimed(Odd(x))) == 1\n",
			"fn over(n: int, f: fn(int) -> int) -> int:\n    return f(n)\n",
			claimed,
		},
		"through nameless functions within each other": {
			"type Odd(n: int):\n    invariant isOdd(self.n)\n",
			"fn isOdd(n: int) -> bool:\n    return over(n, fn(x) = over(x, fn(y) = claimed(Odd(y)))) == 1\n",
			"fn over(n: int, f: fn(int) -> int) -> int:\n    return f(n)\n",
			claimed,
		},
		"through a nameless function that it makes too": {
			"type Odd(n: int):\n    invariant over(self.n, fn(x) = claimed(Odd(x), 0)) == 1\n",
			"fn over(n: int, f: fn(int) -> int) -> int:\n    return f(n)\n",
			"fn claimed(o: Odd, n: int) -> r: int:\n    ensure r == 1\n    decreases n\n    if n > 0:\n        return over(o.n, fn(x) = claimed(Odd(x), 0))\n    return 1 if o.n % 2 == 1 else 0\n",
		},
		"through a second type": {
			"type Small(n: int):\n    invariant isSmall(self.n)\n",
			"type Tiny(n: int):\n    invariant isTiny(self.n)\n",
			"fn isSmall(n: int) -> bool:\n    return ofTiny(Tiny(n)) == 1\n",
			"fn isTiny(n: int) -> bool:\n    return ofSmall(Small(n)) == 1\n",
			"fn ofSmall(s: Small) -> r: int:\n    ensure r == 1\n    return 1 if s.n < 9 else 0\n",
			"fn ofTiny(t: Tiny) -> r: int:\n    ensure r == 1\n    return 1 if t.n < 5 else 0\n",
		},
		"through a require": {
			"fn isOdd(n: int) -> bool:\n    return claimed(n) == 1\n",
			"fn claimed(n: int) -> r: int:\n    require isOdd(n)\n    ensure r == 1\n    return 1 if n % 2 == 1 else 0\n",
		},
	} {
		for order := range 2 {
			spec := strings.Join(parts, "\n")
			t.Run(fmt.Sprint(name, " ", order), func(t *testing.T) {
				t.Parallel()
				if r := check(t, map[string]string{"spec.sa": spec, "a.sa": ""}); r.OK {
					t.Error("a promise that does not hold is proved")
				}
			})
			slices.Reverse(parts)
		}
	}
}

// Where the invariants of two types rest on each other, no promise in this circle counts on
// them, whichever stands first.
func TestInvariantsInACircle(t *testing.T) {
	t.Parallel()
	parts := []string{
		"type Small(n: int):\n    invariant isSmall(self.n)\n",
		"type Tiny(n: int):\n    invariant isTiny(self.n)\n",
		"fn isSmall(n: int) -> bool:\n    return n < 9 and ofTiny(Tiny(n)) < 9\n",
		"fn isTiny(n: int) -> bool:\n    return n < 5 and ofSmall(Small(n)) < 5\n",
		"fn ofSmall(s: Small) -> r: int:\n    ensure r < 9\n    return s.n\n",
		"fn ofTiny(t: Tiny) -> int:\n    return t.n\n",
	}
	for range 2 {
		r := check(t, map[string]string{"spec.sa": strings.Join(parts, "\n"), "a.sa": ""})
		if r.OK || !strings.Contains(fmt.Sprint(r.Diagnostics), "a check of def ofSmall") {
			t.Errorf("%v", r.Diagnostics)
		}
		slices.Reverse(parts)
	}
}
