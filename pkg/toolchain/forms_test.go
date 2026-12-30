package toolchain

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/verify"
)

// Whoever copies what a message proposes has repaired the mistake.
func TestProposalsPass(t *testing.T) {
	t.Parallel()
	for _, c := range []struct{ name, wrong, says, right string }{
		{"a method of a Map ahead of it", `lemma a(m: Map[bytes, int], k: bytes):
    ensure Map.has(m, k) or Map.getOr(m, k, 7) == 7
    pass
`, "write m.has(k)", `lemma a(m: Map[bytes, int], k: bytes):
    ensure m.has(k) or m.getOr(k, 7) == 7
    pass
`},
		{"a function of a Map behind it", `lemma a(m: Map[bytes, int], k: bytes):
    require m.has(k)
    ensure m.findFirst(k, len(m)) is Some
    pass
`, "write Map.findFirst(m, k, len(m))", `lemma a(m: Map[bytes, int], k: bytes):
    require m.has(k)
    ensure Map.findFirst(m, k, len(m)) is Some
    pass
`},
		{"a method of a List ahead of it", "lemma a(xs: List[int]):\n    ensure len(List.sort(xs + [1])) >= 0\n    pass\n", "write (xs + [1]).sort()", "lemma a(xs: List[int]):\n    ensure len((xs + [1]).sort()) >= 0\n    pass\n"},
		{"a constructor of a Map without the type", "lemma a(m: Map[bytes, int], k: bytes):\n    require not m.has(k)\n    ensure m.put(k, 1) == m + [Entry(k, 1)]\n    pass\n", "write Map.Entry(k, 1)", "lemma a(m: Map[bytes, int], k: bytes):\n    require not m.has(k)\n    ensure m.put(k, 1) == m + [Map.Entry(k, 1)]\n    pass\n"},
		{"a type of a Map without it", "fn a(e: Entry[bytes, int], m: Map[bytes, int]) -> int:\n    return e.value + m.len() * 0\n", "write Map.Entry", ""},
		{"a method without a value", "lemma a(m: Map[bytes, int], k: bytes):\n    ensure has(m, k) or getOr(m, k, 7) == 7\n    pass\n", "write m.has(k)", "lemma a(m: Map[bytes, int], k: bytes):\n    ensure m.has(k) or m.getOr(k, 7) == 7\n    pass\n"},
		{"a function of int without int", "fn a(word: bytes) -> bool:\n    return areDigits(word)\n", "write int.areDigits(word)", "fn a(word: bytes) -> bool:\n    return int.areDigits(word)\n"},
		{"a law of a List without List", "lemma a(xs: List[int]):\n    ensure xs.sort().isSorted()\n    sortIsSorted(xs)\n", "write List.sortIsSorted(xs)", "lemma a(xs: List[int]):\n    ensure xs.sort().isSorted()\n    List.sortIsSorted(xs)\n"},
		{"a case of int without int", "fn a(word: bytes) -> bool:\n    match int.parse(word):\n        case Ok(_): return false\n        case Err(why): return why == TooLarge\n", "write int.TooLarge", "fn a(word: bytes) -> bool:\n    match int.parse(word):\n        case Ok(_): return false\n        case Err(why): return why == int.TooLarge\n"},
		{"a function that several types have", "fn a(word: bytes) -> bool:\n    return parse(word) is Ok\n", "write bool.parse(word) or f64.parse(word) or int.parse(word)", "fn a(word: bytes) -> bool:\n    return int.parse(word) is Ok\n"},
		{"a proof that says for", "proof a(n: int,\n    m: int) for f:\n    pass\n", "write proof a(n: int, m: int):", "proof a(n: int, m: int):\n    pass\n"},
		{"a list where views are wanted", `fn a(xs: List[bytes]) -> bytes:
    return bytes.join([copied(x) for x in xs], "")

fn copied(x: bytes) -> bytes:
    return x.clone()
`, "copied(x) makes a value that ends with its round", `fn a(xs: List[bytes]) -> bytes:
    AHEAD
    return bytes.join([item for item in items], "")

fn copied(x: bytes) -> bytes:
    return x.clone()
`},
		{"a list of values where one of views is wanted", `fn a(xs: List[bytes]) -> List[view bytes]:
    return xs
`, "write [item for item in xs]", `fn a(xs: List[bytes]) -> List[view bytes]:
    return [item for item in xs]
`},
		{"a new list of values where one of views is wanted", `fn a(xs: List[bytes]) -> int:
    kept: List[view bytes] = copies(xs)
    return len(kept)

fn copies(xs: List[bytes]) -> List[bytes]:
    return xs.clone()
`, "write [item for item in items] here", `fn a(xs: List[bytes]) -> int:
    AHEAD
    kept: List[view bytes] = [item for item in items]
    return len(kept)

fn copies(xs: List[bytes]) -> List[bytes]:
    return xs.clone()
`},
		{"join behind a list in code", `fn a(xs: List[bytes]) -> bytes:
    return [x.clone() for x in xs].join("")
`, `bytes.join(items, "") in code`, `fn a(xs: List[bytes]) -> bytes:
    AHEAD
    return bytes.join(items, "")
`},
		{"join behind a list in a proof", "lemma a(xs: List[bytes]):\n    ensure len([x + \"\\n\" for x in xs].join(\"\")) >= 0\n    pass\n", `write bytes.join([x + "\n" for x in xs], "")`, "lemma a(xs: List[bytes]):\n    ensure len(bytes.join([x + \"\\n\" for x in xs], \"\")) >= 0\n    pass\n"},
		{"a value in a condition", `use std::os

fn a() -> int:
    if os.stdout().write("a") is Err or os.stderr().write("b") is Err:
        return 1
    return 0
`, "write value = os.stderr() in a line of its own", `use std::os

fn a() -> int:
    value = os.stderr()
    if os.stdout().write("a") is Err or value.write("b") is Err:
        return 1
    return 0
`},
		{"no type for []", "lemma a():\n    ensure sum(x for x in []) == 0\n    pass\n", "write none: List[int] = [] in a line of its own", "lemma a():\n    none: List[int] = []\n    ensure sum(x for x in none) == 0\n    pass\n"},
		{"a text that moves", "type P(name: bytes)\n\nfn a() -> P:\n    text = \"abc\"\n    return P(text)\n", "write text.clone()", "type P(name: bytes)\n\nfn a() -> P:\n    text = \"abc\"\n    return P(text.clone())\n"},
		{"an element that is only lent", "fn a(xs: List[bytes]) -> List[bytes]:\n    mut out: List[bytes] = []\n    for x in xs:\n        out.push(x)\n    return out\n", "write x.clone()", "fn a(xs: List[bytes]) -> List[bytes]:\n    mut out: List[bytes] = []\n    for x in xs:\n        out.push(x.clone())\n    return out\n"},
	} {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			const spec = "fn f(n: int, m: int) -> int:\n    return n + m\n\nfn run(n: int) -> int:\n    return n\n"
			files := map[string]string{"spec.sa": spec}
			if strings.HasPrefix(c.wrong, "proof") {
				files["spec.sa"] += "\nlaw a(n: int, m: int) for f:\n    ensure f(n, m) == f(m, n)\n"
			}
			files["a.sa"] = c.wrong
			r := check(t, files)
			if len(r.Diagnostics) == 0 && len(r.NotCode) == 1 {
				r.Diagnostics = append(r.Diagnostics, r.NotCode[0].Why)
			}
			if len(r.Diagnostics) == 0 || !strings.Contains(r.Diagnostics[0].Message, c.says) {
				t.Fatalf("%v does not say %q", r.Diagnostics, c.says)
			}
			if c.right == "" {
				return
			}
			ahead := strings.ReplaceAll(r.Diagnostics[0].Ahead, "\n", "\n    ")
			files["a.sa"] = strings.Replace(c.right, "AHEAD", ahead, 1)
			if r = check(t, files); !r.OK || len(r.NotCode) > 0 {
				t.Errorf("what it proposes does not pass:\n%s\n%v %v", files["a.sa"], r.Diagnostics, r.NotCode)
			}
		})
	}
}

// A mistake of form hides nothing else: all of them are told at once, what only follows from one is
// not, and everything else is proved in the same check.
func TestMistakesOfFormHideNothing(t *testing.T) {
	t.Parallel()
	const spec = `fn f(n: int) -> int:
    require 0 <= n < 100
    ensure result == n + 1

law grows(n: int):
    require 0 <= n < 100
    ensure f(n) > n
`
	const code = `impl f(n: int) -> int:
    return n + 1

proof grows(n: int) for f:
    pass

fn isKept(m: Map[bytes, int], ks: List[bytes]) -> bool:
    return all(Map.has(m, k) for k in ks) and all(Map.getOr(m, k, 0) >= 0 for k in ks)

lemma usesIt(m: Map[bytes, int], ks: List[bytes]):
    require isKept(m, ks) and len(ks) > 0
    ensure m.has(ks[0])
    assert List.sort(ks) == ks.sort()
    assert all(unknown(k) for k in range(len(ks))):
        assert k >= 0

lemma lacksASteps(n: int):
    ensure n * n * n * n >= n
    pass

fn broken(n: int) -> int:
    return n +

fn twice() -> int:
    return missing + 1

fn callsIt() -> int:
    return twice() + 1

lemma isFine(xs: List[int]):
    ensure len(xs + [1]) == len(xs) + 1
    pass
`
	r := check(t, map[string]string{"spec.sa": spec, "a.sa": code})
	var got []string
	for _, d := range r.Diagnostics {
		got = append(got, d.Error())
	}
	want := []string{"a.sa:4:21: syntax", "a.sa:8:", "write m.has(k)", "write m.getOr(k, 0)", "write ks.sort()", "no fn named unknown", "a.sa:22:14: syntax: a value has to stand behind", "missing is not declared", "lacksASteps"}
	all := strings.Join(got, "\n")
	for _, w := range want {
		if !strings.Contains(all, w) {
			t.Errorf("nothing says %q", w)
		}
	}
	if len(got) != 8 || r.Proved < 10 {
		t.Errorf("%d proved, and %d mistakes:\n%s", r.Proved, len(got), all)
	}
}

// Whoever copies what check proposes lacks nothing but the steps.
func TestHintsLackOnlySteps(t *testing.T) {
	t.Parallel()
	const spec = `use std::errors
use std::io

type Way = Up | Down(n: int)

type Stack[T: Clone] = List[T]:
    invariant len(self) >= 0

    fn add(mut self, x: T):
        ensure self == old(self) + [x]

    fn size(self) -> int:
        ensure result == len(self)

pub type Pile(xs: List[int]) implements Clone, Ordered:
    fn before(self, b: Pile) -> bool:
        return len(self.xs) < len(b.xs)

    fn top(self, other: int = 3) -> int:
        ensure result == (self.xs[0] if len(self.xs) > 0 else other)

fn double(n: int) -> int:
    require 0 <= n < 1000
    ensure result == 2 * n

fn told(n: int) -> int:
    return n + n

law doubleGrows(n: int) for told:
    require n > 0
    ensure told(n) > n

pub law ofAny[T](
    xs: List[T],
    wanted: fn(T) -> bool
):
    ensure len([x for x in xs if wanted(x)]) <= len(xs)

fn several(xs: List[int], from: int = 0) -> (low: int, high: int):
    ensure low <= high

fn grow(mut xs: List[int], ghost was: List[int]):
    ensure len(xs) >= len(old(xs))

fn writes[W: io.Writer](mut out: W, text: bytes) -> Result[Void, errors.Problem]:
    ensure result is Err or out.hasTaken(old(out), effects, text)

fn some[T: Clone](xs: List[T], f: fn(T) -> bool) -> Option[T]:
    ensure result is None or f(result.value)

opaque fn sums(xs: List[int]) -> int:
    return sum(x for x in xs)

fn run(n: int) -> int:
    ensure result == sums([n])
`
	r := check(t, map[string]string{"spec.sa": spec})
	if len(r.ToWrite) < 12 {
		t.Errorf("only %d are to be written: %v", len(r.ToWrite), r.ToWrite)
	}
	var code strings.Builder
	lines, proof := strings.Split(r.Begins, "\n"), false
	for i, l := range lines {
		in := len(l) - len(strings.TrimLeft(l, " "))
		if strings.Contains(l, "proof ") || strings.Contains(l, "impl ") {
			proof = strings.Contains(l, "proof ")
		}
		code.WriteString(l + "\n")
		switch {
		case !strings.HasSuffix(l, ":") || strings.HasSuffix(l, "impl Pile:"):
		case strings.HasPrefix(l, "impl Stack"):
			code.WriteString("    represents self.held\n    held: List[T]\n")
		case proof:
			code.WriteString(strings.Repeat(" ", in+4) + "pass\n")
		case i > 0:
			code.WriteString(strings.Repeat(" ", in+4) + map[bool]string{true: "return", false: "_ ="}[strings.Contains(l, "->")] + " missingSteps\n")
		}
	}
	r = check(t, map[string]string{"spec.sa": spec, "a.sa": code.String()})
	for _, d := range r.Diagnostics {
		if !strings.Contains(d.Message, "missingSteps is not declared") && d.Code != "unproved" {
			t.Errorf("%v", d)
		}
	}
	if t.Failed() {
		t.Log("\n" + code.String())
	}
}

// Names stand between the claims of a lemma as between those of a law, and mean the same in the
// claims behind them, in the steps, and to whoever calls it.
func TestNamesBetweenClaims(t *testing.T) {
	t.Parallel()
	const spec = `law shorter(xs: List[int]):
    require len(xs) > 1
    rest = xs[1:]
    require len(rest) < 5
    ensure len(rest) == len(xs) - 1 and len(xs) < 6
`
	const code = `proof shorter(xs: List[int]):
    pass

lemma goes(n: int):
    require n >= 0
    twice = 2 * n
    ensure twice >= n
    decreases twice
    if n > 0:
        goes(n - 1)

lemma uses(rest: List[int]):
    require len(rest) == 3 and rest[1] == rest[0] and rest[0] > 5
    ensure rest[1:][0] == rest[0]
    shifted(rest)
    first(rest)
    assert rest[0] > 2

lemma shifted(xs: List[int]):
    require len(xs) > 1
    rest = xs[1:]
    one, other = (rest[0], xs[0])
    require one == other
    ensure len(rest) == len(xs) - 1
    ensure rest[0] == xs[0]
    after = rest[1:]
    assert len(after) == len(xs) - 2

lemma first(xs: List[int]):
    require len(xs) > 0
    x = xs[0]
    require x > 3
    ensure x > 2
    pass
`
	r := check(t, map[string]string{"spec.sa": spec, "a.sa": code})
	if !r.OK || r.Reminder != "" {
		t.Errorf("%v %s", r.Diagnostics, r.Reminder)
	}
	for says, code := range map[string]string{
		// The require behind the name is what a caller has to show, with the value in it.
		"the precondition of first":  "lemma b(xs: List[int]):\n    require len(xs) > 0\n    ensure true\n    first(xs)\n\nlemma first(xs: List[int]):\n    require len(xs) > 0\n    x = xs[0]\n    require x > 3\n    ensure x > 2\n    pass\n",
		"a promise of wrong":         "lemma wrong(xs: List[int]):\n    x = xs[0]\n    ensure x > 2\n    pass\n",
		"which is in line 2":         "lemma b(n: int):\n    mut m = n\n    ensure m == n\n    pass\n",
		"names for values can stand": "lemma b(n: int):\n    assert n == n\n    ensure n == n\n",
	} {
		if ds := check(t, map[string]string{"a.sa": code}).Diagnostics; len(ds) != 1 || !strings.Contains(ds[0].Message, says) {
			t.Errorf("%v does not say %q", ds, says)
		}
	}
}

// A fn has names between its claims in the same way, in spec.sa, in an interface and beside them. Its
// body knows them, and an impl elsewhere does not.
func TestNamesBetweenClaimsOfFunctions(t *testing.T) {
	t.Parallel()
	const spec = `fn most(xs: List[int]) -> int:
    n = len(xs)
    require n > 0
    last = xs[n - 1]
    ensure result >= last and result in xs
    top = result
    ensure all(x <= top for x in xs)

fn grow(mut xs: List[int], x: int):
    was = old(xs)
    require len(was) < 100
    now = xs
    ensure now == was + [x]

fn middle(xs: List[int]) -> int:
    half = len(xs) // 2
    require half > 0
    return xs[half]

fn ends(xs: List[int]) -> (low: int, high: int):
    require len(xs) > 0
    gap = high - low
    ensure gap >= 0

type P(xs: List[int]):
    fn first(self) -> int:
        n = len(self.xs)
        require n > 0
        ensure result == self.xs[0]

interface Sized:
    fn size(self) -> int:
        least = 3
        ensure result >= least
`
	const code = `impl most(xs: List[int]) -> int:
    mut out = xs[0]
    for i, x in xs:
        invariant out in xs and all(y <= out for y in xs[:i])
        out = max(out, x)
    return out

impl grow(mut xs: List[int], x: int):
    xs.push(x)

impl ends(xs: List[int]) -> (low: int, high: int):
    return (xs[0], xs[0])

impl P:
    impl first(self) -> int:
        return self.xs[0]

    fn second(self) -> int:
        n = len(self.xs)
        require n > 1
        ensure result == self.xs[1]
        return self.xs[n - n + 1]

fn helper(xs: List[int], ghost was: List[int]) -> int:
    n: int = len(xs)
    twice = was + xs
    require 0 < n < 1000 and len(twice) > 3
    ensure result == n + 1
    assert len(twice) > 2
    return n + 1

fn add(mut xs: List[int]):
    was = old(xs)
    require len(was) < 5
    ensure len(xs) == len(was) + 1
    xs.push(3)
    assert xs == was + [3]

fn half(n: int) -> int:
    m = n // 2
    ensure result == m
    return m

fn three(xs: List[int]) -> int:
    require 0 < len(xs) < 5
    ensure result == len(xs) + 1
    return helper(xs, [1, 2, 3])

lemma uses(xs: List[int]):
    require 2 < len(xs) < 5
    ensure middle(xs) == xs[len(xs) // 2]
    ensure half(8) == 4
    pass
`
	r := check(t, map[string]string{"spec.sa": spec, "a.sa": code})
	if !r.OK {
		t.Error(r.Diagnostics)
	}
	for says, code := range map[string]string{
		"so only ensure lines can stand behind it":        "fn a(xs: List[int]) -> int:\n    top = result\n    require len(xs) > 0\n    ensure top == xs[0]\n    return xs[0]\n",
		"so only the ensure lines know it":                "fn a(xs: List[int]) -> int:\n    require len(xs) > 0\n    top = result\n    ensure top == xs[0]\n    assert top > 1\n    return xs[0]\n",
		"write old(xs) for what it was before":            "fn a(mut xs: List[int]):\n    n = len(xs)\n    require n < 10\n    ensure len(xs) == n + 1\n    xs.push(1)\n",
		"which is in line 3; names for values can":        "fn a(xs: List[int]) -> int:\n    require len(xs) > 0\n    assert xs[0] == xs[0]\n    ensure result == xs[0]\n    return xs[0]\n",
		"nothing reads n":                                 "fn a(xs: List[int]) -> int:\n    n = 3\n    ensure result == 4\n    return 4\n",
		"nothing else that its ensure lines speak of can": "fn a(n: int) -> int:\n    result = n\n    ensure result == n\n    return n\n",
		"so give the value a name here as well":           "impl f(xs: List[int]) -> int:\n    return n\n",
		// Whoever calls it has to show the claim with the value in place.
		"the precondition of small": "fn a(xs: List[int]) -> int:\n    return small(xs)\n\nfn small(xs: List[int]) -> int:\n    n = len(xs)\n    require n < 5\n    ensure result == n\n    return n\n",
		"a promise of wrong":        "fn wrong(xs: List[int]) -> int:\n    n = len(xs)\n    ensure result == n + 1\n    return n\n",
	} {
		files := map[string]string{"a.sa": code}
		if strings.HasPrefix(code, "impl") {
			files["spec.sa"] = "fn f(xs: List[int]) -> int:\n    n = len(xs)\n    require n < 5\n    ensure result == n\n"
		}
		if ds := check(t, files).Diagnostics; len(ds) != 1 || !strings.Contains(ds[0].Message, says) {
			t.Errorf("%v does not say %q", ds, says)
		}
	}
}

// Whoever calls a function whose promise has a mistake waits, and what is said of it is the mistake
// alone. A mistake in its body changes nothing for others.
func TestCallersOfABrokenPromiseWait(t *testing.T) {
	t.Parallel()
	const code = `fn grow(mut xs: List[int], n: int):
    require len(xs) < 100 and n > 0
    ensure len(xs) == len(old(xs)) + 1
    ensure xs[len(xs) - 1] > 0
    xs.push(n)

fn callsIt(mut xs: List[int]) -> int:
    require len(xs) < 50
    ensure result > 0
    grow(mut xs, 3)
    return xs[len(xs) - 1]

fn callsThat(mut xs: List[int]) -> int:
    require len(xs) < 10
    ensure result > 0
    return callsIt(mut xs)

lemma shorter(xs: List[int]):
    require len(xs) > 0
    ensure len(xs[1:]) < len(xs)
    pass

lemma usesIt(xs: List[int]):
    require len(xs) == 3
    ensure len(xs[1:]) < 3
    shorter(xs)
`
	for _, c := range []struct{ what, wrong, right string }{
		{"a claim that nobody can read", "ensure len(xs) ==", "ensure len(xs) == ("},
		{"a claim with a name that is not there", "ensure xs[len", "ensure missing > 0 and xs[len"},
		{"a require", "and n > 0", "and n > > 0"},
		{"a claim of a lemma", "ensure len(xs[1:]) < len(xs)", "ensure len(xs[1:] < len(xs)"},
		{"the body", "xs.push(n)", "xs.push(n) +"},
	} {
		r := check(t, map[string]string{"a.sa": strings.Replace(code, c.wrong, c.right, 1)})
		if len(r.Diagnostics) != 1 || r.Diagnostics[0].Code == "unproved" || r.Proved == 0 {
			t.Errorf("%s: %d proved, %v", c.what, r.Proved, r.Diagnostics)
		}
	}
}

// A fn for proofs makes a value of a type that is stored in another way as a lemma does. Code
// cannot, and is told how it can.
func TestValuesOfHiddenTypesInProofs(t *testing.T) {
	t.Parallel()
	const spec = `type P(items: List[int]):
    fn size(self) -> int:
        return len(self.items)
`
	const code = `impl P:
    count: int
    kept: List[int]

    represents P(self.kept)
    invariant self.count == len(self.kept) and self.count < 1000

    impl size(self) -> int:
        return self.count

    fn new() -> P:
        ensure result == P([])
        return P(0, [])

lemma moreIsLonger(p: P):
    ensure more(p, 1).size() == p.size() + 1
    q = P(p.items + [1])
    assert more(p, 1) == q

fn more(p: P, x: int) -> P:
    ensure len(result.items) == len(p.items) + 1
    return P(p.items + [x])
`
	if r := check(t, map[string]string{"spec.sa": spec, "a.sa": code}); !r.OK || r.Reminder != "" {
		t.Errorf("%v %s", r.Diagnostics, r.Reminder)
	}
	const says = "code makes one with a method or a fn of its impl, and only promises and proofs can write P(...)"
	for says, more := range map[string]string{
		"check of def wrong": "\nfn wrong(p: P) -> P:\n    ensure len(result.items) > len(p.items)\n    return P(p.items)\n",
		says:                 "\nfn runs(p: P) -> P:\n    mut i = p.size()\n    while i > 0:\n        decreases i\n        i -= 1\n    return P(p.items)\n",
	} {
		if ds := check(t, map[string]string{"spec.sa": spec, "a.sa": code + more}).Diagnostics; len(ds) != 1 || !strings.Contains(ds[0].Message, says) {
			t.Errorf("%v does not say %q", ds, says)
		}
	}
}

// The rules hold beside what else is known of the same lists and values.
func TestRulesBesideOtherFacts(t *testing.T) {
	t.Parallel()
	const code = `type Lot(count: int, price: int)

type Why = NoNumber | TooLarge

fn pieces(lots: List[Lot]) -> int:
    return sum(lot.count for lot in lots)

fn small(n: int) -> Result[int, Why]:
    if n < 0:
        return Err(NoNumber)
    return Ok(n) if n <= 9 else Err(TooLarge)

fn names(lots: List[Lot]) -> List[int]:
    return [lot.price for lot in lots]

lemma behindTheFirst(a: List[Lot], b: List[Lot], n: int):
    require all(lot.count > 0 for lot in a) and pieces(a) <= n and len(a) > 0
    ensure (a + b)[1:] == a[1:] + b
    ensure a == [a[0]] + a[1:]
    assert a[0].count > 0
    assert all(lot.count > 0 for lot in a[1:])
    areMany(a[1:])
    assert (a + b)[0] == a[0]

lemma areMany(lots: List[Lot]):
    require all(lot.count > 0 for lot in lots)
    ensure pieces(lots) >= len(lots)
    decreases len(lots)
    if len(lots) > 0:
        assert lots[0].count > 0
        assert all(lot.count > 0 for lot in lots[1:])
        areMany(lots[1:])
        assert pieces(lots) == lots[0].count + pieces(lots[1:])

lemma onlyCase(n: int):
    require small(n) is Ok
    ensure 0 <= small(n).value <= 9
    pass

lemma onlyCaseOfWhatIsKnown(n: int, m: int):
    require small(n) == Ok(m + 1)
    ensure small(n).value <= 9
    pass

lemma oneMore(lots: List[Lot], seen: List[int], i: int):
    require 0 <= i < len(names(lots)) and seen == names(lots)[:i]
    ensure seen + [names(lots)[i]] == names(lots)[:i + 1]
    pass
`
	r := check(t, map[string]string{"spec.sa": "", "a.sa": code})
	if !r.OK {
		t.Error(r.Diagnostics)
	}
	for _, c := range r.Searched {
		if verify.IsWritten(c.Function) {
			t.Errorf("searched for %v", c)
		}
	}
}

// Steps that need no search, as somebody would write them who goes by the page about proofs.
func TestStepsThatNeedNoSearch(t *testing.T) {
	t.Parallel()
	const code = `type Entry(name: int, cents: int)

fn total(xs: List[Entry]) -> int:
    return sum(p.cents for p in xs)

fn weight(xs: List[Entry]) -> int:
    return sum(p.cents if p.cents >= 0 else -p.cents for p in xs)

fn isPaid(xs: List[Entry]) -> bool:
    return all(p.cents >= 0 for p in xs)

fn hasDebt(xs: List[Entry], n: int) -> bool:
    return any(p.cents < 0 and p.name == n for p in xs)

fn paid(xs: List[Entry]) -> List[int]:
    return [p.name for p in xs if p.cents > 0]

fn centsOf(xs: List[Entry]) -> List[int]:
    return [p.cents for p in xs]

fn sumOf(xs: List[Entry], name: int) -> int:
    return sum(p.cents if p.name == name else 0 for p in xs)

lemma joined(a: List[Entry], b: List[Entry], n: int):
    ensure total(a + b) == total(a) + total(b)
    ensure isPaid(a + b) == (isPaid(a) and isPaid(b))
    ensure hasDebt(a + b, n) == (hasDebt(a, n) or hasDebt(b, n))
    ensure paid(a + b) == paid(a) + paid(b)
    pass

lemma lastOne(xs: List[Entry], x: Entry):
    require x.cents <= 0
    ensure weight(xs + [x]) == weight(xs) - x.cents
    ensure paid(xs + [x]) == paid(xs)
    pass

lemma upTo(xs: List[Entry], k: int):
    require 0 <= k < len(xs)
    ensure total(xs[:k + 1]) == total(xs[:k]) + xs[k].cents
    pass

lemma firstOne(xs: List[Entry], n: int):
    require len(xs) > 0
    ensure total(xs) == xs[0].cents + total(xs[1:])
    ensure isPaid(xs) == (xs[0].cents >= 0 and isPaid(xs[1:]))
    ensure hasDebt(xs, n) == (xs[0].cents < 0 and xs[0].name == n or hasDebt(xs[1:], n))
    pass

lemma twoReplaced(open: List[Entry], next: List[Entry], i: int, j: int, p: Entry, q: Entry, c: int):
    require 0 <= i < len(open) and 0 <= j < len(open) and i != j
    require next == set(set(open, i, p), j, q) and q.cents == centsOf(open)[j] - c
    ensure centsOf(next) == set(set(centsOf(open), j, centsOf(open)[j] - c), i, p.cents)
    pass

lemma readsTheSame(names: List[int], entries: List[Entry], part: List[Entry], one: Entry):
    require entries == part + [one]
    ensure sum(sumOf(entries, n) for n in names) == sum(sumOf(part + [one], n) for n in names)
    ensure [sumOf(entries, n) for n in names] == [sumOf(part + [one], n) for n in names]
    ensure names.sortBy(fn(n) = sumOf(entries, n)) == names.sortBy(fn(n) = sumOf(part + [one], n))
    assert names.map(fn(n) = sumOf(entries, n)) == names.map(fn(n) = sumOf(part + [one], n))
`
	r := check(t, map[string]string{"spec.sa": "", "a.sa": code})
	if !r.OK {
		t.Error(r.Diagnostics)
	}
	for _, c := range r.Searched {
		if verify.IsWritten(c.Function) {
			t.Errorf("searched for %v", c)
		}
	}
}

// A claim that passed by a search and fails after a change elsewhere says what that search went by.
func TestWhatASearchFoundIsTold(t *testing.T) {
	t.Parallel()
	const code = `lemma openedTwice(xs: List[int]):
    require len(xs) == 2
    ensure total(xs) == xs[0] + xs[1]
    pass

fn total(xs: List[int]) -> int:
    decreases len(xs)
    if len(xs) == 0:
        return 0
    return xs[0] + total(xs[1:])
`
	dir := write(t, map[string]string{"spec.sa": "", "a.sa": code})
	r, err := Check(dir)
	if err != nil {
		t.Fatal(err)
	}
	if !r.OK || len(r.Searched) != 1 || r.Searched[0].Steps == 0 {
		t.Fatalf("%v %v", r.Diagnostics, r.Searched)
	}
	if err := os.WriteFile(filepath.Join(dir, "a.sa"), []byte(strings.Replace(code, "== 2", ">= 2", 1)), 0o644); err != nil {
		t.Fatal(err)
	}
	if r, err = Check(dir); err != nil {
		t.Fatal(err)
	}
	if len(r.Diagnostics) != 1 || !strings.Contains(r.Diagnostics[0].Note, "a search found a proof of this before") || !strings.Contains(r.Diagnostics[0].Note, "len(xs) == 0") {
		t.Errorf("%+v", r.Diagnostics)
	}
}
