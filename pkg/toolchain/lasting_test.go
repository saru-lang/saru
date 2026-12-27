package toolchain

import (
	"strings"
	"testing"
)

const lowNumbers = `type Small(n: int):
    invariant self.n < 10

type Pair(one: Small, more: List[Small])

`

// A lemma, a law and its proof know what always holds of their parameters, and of the elements
// of these.
func TestLemmasKnowWhatAlwaysHolds(t *testing.T) {
	t.Parallel()
	for name, c := range map[string]string{
		"of a parameter": "lemma holds(a: Small):\n    ensure a.n < 10\n    pass\n",
		"of an element":  "lemma holds(xs: List[Small], i: int):\n    require 0 <= i < len(xs)\n    ensure xs[i].n < 10\n    pass\n",
		"where it is used for one of code": "lemma holds(xs: List[Small]):\n    ensure all(x.n < 10 for x in xs)\n    pass\n\n" +
			"fn most(p: Pair) -> int:\n    ensure result < 10\n    proof:\n        holds(p.more)\n    mut out = p.one.n\n    for x in p.more:\n        invariant out < 10\n        out = max(out, x.n)\n    return out\n",
		"of what a loop makes": "fn made(n: int) -> List[Small]:\n    require 0 <= n < 10\n    ensure all(x.n < 10 for x in result)\n    mut out: List[Small] = []\n    for i in range(n):\n        out.push(Small(i))\n    return out\n",
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			if r := check(t, map[string]string{"a.sa": lowNumbers + c}); !r.OK {
				t.Errorf("%v", r.Diagnostics)
			}
		})
	}
	spec := lowNumbers + "law holds(a: Small):\n    ensure a.n < 10\n"
	if r := check(t, map[string]string{"spec.sa": spec, "a.sa": "proof holds(a: Small):\n    pass\n"}); !r.OK {
		t.Errorf("a law: %v", r.Diagnostics)
	}
}

// Promises and proofs can put a value together that breaks its invariant. Whatever way leads to
// a law or a lemma, nothing follows from it for such a value.
func TestNothingFollowsForWhatBreaksItsInvariant(t *testing.T) {
	t.Parallel()
	const wrong = "law wrong():\n    ensure 1 == 2\n"
	const holds = "lemma holds(a: Small):\n    ensure a.n < 10\n    pass\n\n"
	for name, c := range map[string][2]string{
		"by a call":                         {"", holds + "proof wrong():\n    holds(Small(20))\n"},
		"by a call with a name":             {"", holds + "proof wrong():\n    a = Small(20)\n    holds(a)\n"},
		"by itself":                         {"", holds + "proof wrong():\n    assert Small(20).n < 10\n"},
		"for an element":                    {"", "lemma each(xs: List[Small]):\n    ensure all(x.n < 10 for x in xs)\n    pass\n\nproof wrong():\n    each([Small(20)])\n    assert [Small(20)][0].n < 10\n"},
		"for a part":                        {"", "lemma part(p: Pair):\n    ensure p.one.n < 10\n    pass\n\nproof wrong():\n    part(Pair(Small(20), []))\n"},
		"for an element of a part":          {"", "lemma part(p: Pair):\n    ensure all(x.n < 10 for x in p.more)\n    pass\n\nproof wrong():\n    part(Pair(Small(1), [Small(20)]))\n    assert Pair(Small(1), [Small(20)]).more[0].n < 10\n"},
		"by a law":                          {"law promised(a: Small):\n    ensure a.n < 10\n\n", "proof promised(a: Small):\n    pass\n\nproof wrong():\n    promised(Small(20))\n"},
		"by a law for a function":           {"fn sizeOf(a: Small) -> int:\n    return a.n\n\nlaw promised(a: Small) for sizeOf:\n    ensure sizeOf(a) < 10\n\n", "proof promised(a: Small):\n    pass\n\nproof wrong():\n    assert sizeOf(Small(20)) < 10\n"},
		"by a law for any type":             {"", "lemma first[T](a: Small, x: T):\n    ensure a.n < 10 and x == x\n    pass\n\nproof wrong():\n    first(Small(20), 1)\n"},
		"where the type is a choice":        {"", "lemma same[T](x: T, a: Small):\n    ensure x == x and a.n < 10\n    pass\n\nproof wrong():\n    same(Small(20), Small(30))\n"},
		"by an induction":                   {"", "lemma down(a: Small, k: int):\n    require k >= 0\n    ensure a.n < 10\n    decreases k\n    if k > 0:\n        down(Small(20), k - 1)\n        assert 1 == 2\n\nproof wrong():\n    down(Small(1), 1)\n"},
		"through another lemma":             {"", holds + "lemma through(a: Small):\n    ensure a.n < 10\n    holds(a)\n\nproof wrong():\n    through(Small(20))\n"},
		"through one that calls it":         {"", "lemma up(a: Small, k: int):\n    ensure a.n < 10\n    decreases k\n    if k > 0:\n        down(a, k - 1)\n\nlemma down(a: Small, k: int):\n    ensure a.n < 10\n    decreases k\n    if k > 0:\n        up(a, k - 1)\n\nproof wrong():\n    down(Small(20), 1)\n"},
		"by a proof that has no use for it": {"", "lemma same(a: Small):\n    ensure a == a\n    pass\n\nproof wrong():\n    same(Small(20))\n"},
		"in a field for proofs":             {"", "type Kept(m: int, ghost by: Small)\n\nlemma ghostly(k: Kept):\n    ensure k.by.n < 10\n    pass\n\nproof wrong():\n    pass\n"},
		"of what only a proof changes":      {"", "fn f(n: int) -> int:\n    proof:\n        mut a = Small(1)\n    for _ in range(n):\n        proof:\n            a = Small(20)\n    assert a.n < 10\n    return 1\n\nproof wrong():\n    pass\n"},
		"in a list of a proof":              {"", "fn f(n: int) -> int:\n    proof:\n        mut xs: List[Small] = []\n    for _ in range(n):\n        proof:\n            xs = xs + [Small(20)]\n    assert all(x.n < 10 for x in xs)\n    return 1\n\nproof wrong():\n    pass\n"},
		"in one case of a type":             {"", "lemma maybe(a: Option[Small]):\n    ensure a is Some implies a.value.n < 10\n    pass\n\nproof wrong():\n    maybe(Some(Small(20)))\n"},
		"by what an interface asks": {"interface Low:\n    fn low(self) -> int\n    law isLow(self):\n        ensure self.low() < 10\n\n",
			"type Item(n: int) implements Low:\n    invariant self.n < 10\n\n    fn low(self) -> int:\n        return self.n\n\n    proof isLow(self):\n        pass\n\nlemma every[T: Low](x: T):\n    ensure x.low() < 10\n    x.isLow()\n\nproof wrong():\n    every(Item(20))\n"},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			r := check(t, map[string]string{"spec.sa": lowNumbers + c[0] + wrong, "a.sa": c[1]})
			if r.OK {
				t.Error("it is proved")
			}
			for _, d := range r.Diagnostics {
				if d.Code != "unproved" && !strings.Contains(d.Message, "cannot prove") {
					t.Errorf("it is refused for another reason: %v", d)
				}
			}
			t.Log(r.Diagnostics)
		})
	}
}

// The proof of a generic lemma is made once, and whoever uses it for a type has to show what it
// assumed, also where only this type tells it with an opaque def.
func TestNothingFollowsThroughAGenericProof(t *testing.T) {
	t.Parallel()
	for name, files := range map[string]map[string]string{
		"by a call": {
			"a.sa": `
lemma lowInside[T: Low](b: Box[T]):
    ensure b.x.low() < 10
    pass

lemma itemIsItself(n: int):
    ensure Item(n).low() == n
    pass

proof wrong():
    lowInside(Box(Item(20)))
    itemIsItself(20)
`,
			"spec.sa": `
interface Low:
    fn low(self) -> int

type Item(n: int) implements Low:
    opaque fn low(self) -> int:
        return self.n

type Box[T: Low](x: T):
    invariant self.x.low() < 10

law wrong():
    ensure 1 == 2
`,
		},
		"where another module has the def": {
			"a.sa": `
use things

lemma lowInside[T: things.Low](b: Box[T]):
    ensure b.x.low() < 10
    pass

proof wrong():
    lowInside(Box(things.Item(20)))
    things.itemIsItself(20)
`,
			"spec.sa": `
use things

type Box[T: things.Low](x: T):
    invariant self.x.low() < 10

law wrong():
    ensure 1 == 2
`,
			"things/things.sa": `
proof itemIsItself(n: int):
    pass
`,
			"things/spec.sa": `
pub interface Low:
    fn low(self) -> int

pub type Item(n: int) implements Low:
    pub opaque fn low(self) -> int:
        return self.n

pub law itemIsItself(n: int):
    ensure Item(n).low() == n
`,
		},
		"by a law for a function": {
			"a.sa": `
proof isLow[T: Low](b: Box[T]):
    pass

lemma itemIsItself(n: int):
    ensure Item(n).low() == n
    pass

lemma isAny(n: int):
    ensure lowOf(Box(Item(n))) < 10
    pass

proof wrong():
    itemIsItself(20)
    isAny(20)
`,
			"spec.sa": `
interface Low:
    fn low(self) -> int

type Item(n: int) implements Low:
    opaque fn low(self) -> int:
        return self.n

type Box[T: Low](x: T):
    invariant self.x.low() < 10

fn lowOf[T: Low](b: Box[T]) -> int:
    return b.x.low()

law isLow[T: Low](b: Box[T]) for lowOf:
    ensure lowOf(b) < 10

law wrong():
    ensure 1 == 2
`,
		},
		"by a law that is called": {
			"a.sa": `
proof isLow[T: Low](b: Box[T]):
    pass

lemma itemIsItself(n: int):
    ensure Item(n).low() == n
    pass

proof wrong():
    isLow(Box(Item(20)))
    itemIsItself(20)
`,
			"spec.sa": `
interface Low:
    fn low(self) -> int

type Item(n: int) implements Low:
    opaque fn low(self) -> int:
        return self.n

type Box[T: Low](x: T):
    invariant self.x.low() < 10

law isLow[T: Low](b: Box[T]):
    ensure b.x.low() < 10

law wrong():
    ensure 1 == 2
`,
		},
		"by a lemma that nobody calls": {
			"a.sa": `
lemma isLow[T: Low](b: Box[T]):
    ensure lowOf(b) < 10
    pass

lemma itemIsItself(n: int):
    ensure Item(n).low() == n
    pass

lemma isUsed(b: Box[Item]):
    require b.x.low() < 5
    ensure lowOf(b) < 10
    isLow(b)

lemma isAny(n: int):
    ensure lowOf(Box(Item(n))) < 10
    pass

proof wrong():
    itemIsItself(20)
    isAny(20)
`,
			"spec.sa": `
interface Low:
    fn low(self) -> int

type Item(n: int) implements Low:
    opaque fn low(self) -> int:
        return self.n

type Box[T: Low](x: T):
    invariant self.x.low() < 10

fn lowOf[T: Low](b: Box[T]) -> int:
    return b.x.low()

law wrong():
    ensure 1 == 2
`,
		},
		"in an Option of the value": {
			"a.sa": `
lemma lowInside[T: Low](b: Box[T]):
    require b.x is Some
    ensure b.x.value.low() < 10
    pass

lemma itemIsItself(n: int):
    ensure Item(n).low() == n
    pass

proof wrong():
    lowInside(Box(Some(Item(20))))
    itemIsItself(20)
`,
			"spec.sa": `
interface Low:
    fn low(self) -> int

type Item(n: int) implements Low:
    opaque fn low(self) -> int:
        return self.n

type Box[T: Low](x: Option[T]):
    invariant self.x is Some implies self.x.value.low() < 10

law wrong():
    ensure 1 == 2
`,
		},
		"in a list of the value": {
			"a.sa": `
lemma lowInside[T: Low](b: Box[T], i: int):
    require 0 <= i < len(b.xs)
    ensure b.xs[i].low() < 10
    pass

lemma itemIsItself(n: int):
    ensure Item(n).low() == n
    pass

proof wrong():
    lowInside(Box([Item(20)]), 0)
    itemIsItself(20)
`,
			"spec.sa": `
interface Low:
    fn low(self) -> int

type Item(n: int) implements Low:
    opaque fn low(self) -> int:
        return self.n

type Box[T: Low](xs: List[T]):
    invariant all(x.low() < 10 for x in self.xs)

law wrong():
    ensure 1 == 2
`,
		},
		"in a list of them": {
			"a.sa": `
lemma allLow[T: Low](bs: List[Box[T]], i: int):
    require 0 <= i < len(bs)
    ensure bs[i].x.low() < 10
    pass

lemma itemIsItself(n: int):
    ensure Item(n).low() == n
    pass

proof wrong():
    allLow([Box(Item(20))], 0)
    itemIsItself(20)
`,
			"spec.sa": `
interface Low:
    fn low(self) -> int

type Item(n: int) implements Low:
    opaque fn low(self) -> int:
        return self.n

type Box[T: Low](x: T):
    invariant self.x.low() < 10

law wrong():
    ensure 1 == 2
`,
		},
		"through another generic lemma": {
			"a.sa": `
lemma lowInside[T: Low](b: Box[T]):
    ensure b.x.low() < 10
    pass

lemma through[T: Low](b: Box[T]):
    ensure b.x.low() < 10
    lowInside(b)

lemma itemIsItself(n: int):
    ensure Item(n).low() == n
    pass

proof wrong():
    through(Box(Item(20)))
    itemIsItself(20)
`,
			"spec.sa": `
interface Low:
    fn low(self) -> int

type Item(n: int) implements Low:
    opaque fn low(self) -> int:
        return self.n

type Box[T: Low](x: T):
    invariant self.x.low() < 10

law wrong():
    ensure 1 == 2
`,
		},
		"with two type parameters": {
			"a.sa": `
lemma lowBoth[A: Low, B: Low](x: Both[A, B]):
    ensure x.b.low() < 10
    pass

type Plain(n: int) implements Low:
    fn low(self) -> int:
        return self.n

lemma itemIsItself(n: int):
    ensure Item(n).low() == n
    pass

proof wrong():
    lowBoth(Both(Plain(1), Item(20)))
    itemIsItself(20)
`,
			"spec.sa": `
interface Low:
    fn low(self) -> int

type Item(n: int) implements Low:
    opaque fn low(self) -> int:
        return self.n

type Both[A: Low, B: Low](a: A, b: B):
    invariant self.a.low() < 10 and self.b.low() < 10
    invariant self.a.low() < 20

law wrong():
    ensure 1 == 2
`,
		},
		"of a type of the language, int": {
			"a.sa": `
lemma inOrder[T: Ordered](p: Pair[T]):
    ensure p.low.before(p.high)
    pass

proof wrong():
    inOrder(Pair(3, 1))
    assert not (3).before(1)
`,
			"spec.sa": `
type Pair[T: Ordered](low: T, high: T):
    invariant self.low.before(self.high)

law wrong():
    ensure 1 == 2
`,
		},
		"of a type of the language, string": {
			"a.sa": `
lemma inOrder[T: Ordered](p: Pair[T]):
    ensure p.low.before(p.high)
    pass

proof wrong():
    inOrder(Pair("b", "a"))
    assert not ("b").before("a")
`,
			"spec.sa": `
type Pair[T: Ordered](low: T, high: T):
    invariant self.low.before(self.high)

law wrong():
    ensure 1 == 2
`,
		},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			r := check(t, files)
			if r.OK {
				t.Error("it is proved")
			}
			for _, d := range r.Diagnostics {
				if d.Code != "unproved" {
					t.Errorf("it is refused for another reason: %v", d)
				}
			}
		})
	}
}
