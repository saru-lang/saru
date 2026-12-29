package toolchain

import (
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
		{"a proof that says for", "proof a(n: int,\n    m: int) for f:\n    pass\n", "write proof a(n: int, m: int):", "proof a(n: int, m: int):\n    pass\n"},
		{"views that are copied", `fn a(xs: List[bytes]) -> bytes:
    return bytes.join([x for x in xs if len(x) > 0], "")
`, "write views here", `fn a(xs: List[bytes]) -> bytes:
    AHEAD
    return bytes.join(views, "")
`},
		{"a list where views are wanted", `fn a(xs: List[bytes]) -> bytes:
    return bytes.join([copied(x) for x in xs], "")

fn copied(x: bytes) -> bytes:
    return x.clone()
`, "write views here", `fn a(xs: List[bytes]) -> bytes:
    AHEAD
    return bytes.join(views, "")

fn copied(x: bytes) -> bytes:
    return x.clone()
`},
		{"join behind a list in code", `fn a(xs: List[bytes]) -> bytes:
    return [x.clone() for x in xs].join("")
`, `bytes.join(views, "") in code`, `fn a(xs: List[bytes]) -> bytes:
    AHEAD
    return bytes.join(views, "")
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
	r := check(t, map[string]string{"spec.sa": "", "a.sa": code})
	if !r.OK || len(r.Searched) != 1 || r.Searched[0].Steps == 0 {
		t.Fatalf("%v %v", r.Diagnostics, r.Searched)
	}
	r = check(t, map[string]string{"spec.sa": "", "a.sa": strings.Replace(code, "== 2", ">= 2", 1)})
	if len(r.Diagnostics) != 1 || !strings.Contains(r.Diagnostics[0].Note, "a search found a proof of this before") || !strings.Contains(r.Diagnostics[0].Note, "len(xs) == 0") {
		t.Errorf("%+v", r.Diagnostics)
	}
}
