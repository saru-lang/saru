package toolchain

import (
	"os/exec"
	"strings"
	"testing"
)

const cells = `
type C(a: int, xs: List[int]) implements Clone

fn w(c: C) -> int:
    ensure result >= 1
    return 1 if c.a < 1 else c.a

type Tree(kids: List[Tree], n: int)

fn weight(t: Tree) -> int:
    decreases size(t)
    return t.n + sum(weight(k) for k in t.kids)
`

const bySlices = `
lemma q(xs: List[int], ys: List[int]):
    require all(x in ys for x in xs)
    ensure len(xs) == 0 or len(ys) > 0
    if len(xs) > 0:
        assert xs[0] in xs

fn within(xs: List[int], ys: List[int]) -> bool:
    return all(x in ys for x in xs)
`

// oneClaim says whether all that code claims is proved. What head has must be
// accepted in any case, and nothing but a missing proof may keep code back.
func oneClaim(t *testing.T, head, code string) bool {
	t.Helper()
	ds := check(t, map[string]string{"spec.sa": cells, "a.sa": head + code}).Diagnostics
	for _, d := range ds {
		if d.Code != "unproved" || d.Pos.Line <= strings.Count(head, "\n") {
			t.Fatalf("%s\n%s", d, code)
		}
	}
	return len(ds) == 0
}

// Two sums are equal if they have as many terms and these are equal.
func TestSumsAgree(t *testing.T) {
	t.Parallel()
	for name, c := range map[string]struct {
		code string
		want bool
	}{
		"two lists that agree element by element": {`
lemma agree(cs: List[C], ds: List[C]):
    require len(cs) == len(ds) and all(w(cs[i]) == w(ds[i]) for i in range(len(cs)))
    ensure sum(w(cs[i]) for i in range(len(cs))) == sum(w(ds[i]) for i in range(len(ds)))
`, true},
		"a part of a list": {`
lemma part(cs: List[C], a: int, b: int):
    require 0 <= a <= b <= len(cs)
    ensure sum(w(c) for c in cs[a:b]) == sum(w(cs[i]) for i in range(a, b))
`, true},
		"a shifted index": {`
lemma shifted(cs: List[C], a: int, b: int):
    require 0 <= a <= b <= len(cs)
    ensure sum(w(cs[a:b][i]) for i in range(b - a)) == sum(w(cs[a + i]) for i in range(b - a))
`, true},
		"in a bound": {`
fn need(cs: List[C]) -> int:
    return sum(w(c) for c in cs)

lemma last(cs: List[C], ds: List[C], most: int):
    require len(cs) == len(ds) and all(w(cs[i]) == w(ds[i]) for i in range(len(cs)))
    require need(cs) <= most
    ensure need(ds) <= most
`, true},
		"with a condition": {`
lemma last(xs: List[int], a: int):
    require 0 <= a <= len(xs)
    ensure sum(x for x in xs[a:] if x > 0) == sum(xs[i] for i in range(a, len(xs)) if xs[i] > 0)
`, true},
		"lists made with for": {`
lemma last(xs: List[int]):
    ensure [x for x in xs if x > 0] == [xs[i] for i in range(len(xs)) if xs[i] > 0]
`, true},
		"of floats": {`
lemma last(xs: List[f64], a: int):
    require 0 <= a <= len(xs)
    ensure sum(x for x in xs[a:]) == sum(xs[a + i] for i in range(len(xs) - a))
`, true},
		"of a function that calls itself through one": {`
lemma last(a: List[Tree], b: List[Tree]):
    require len(a) == len(b) and all(weight(a[i]) == weight(b[i]) for i in range(len(a)))
    ensure sum(weight(k) for k in a) == sum(weight(k) for k in b)
`, true},
		"a range that may be empty": {`
lemma last(a: int, b: int):
    ensure sum(i for i in range(a, b)) == sum(a + i for i in range(b - a))
`, true},
		"sums of sums": {`
lemma last(rows: List[List[int]], a: int):
    require 0 <= a <= len(rows)
    ensure sum(sum(x for x in r) for r in rows[a:]) == sum(sum(rows[i][j] for j in range(len(rows[i]))) for i in range(a, len(rows)))
`, true},
		"lists of different length": {`
lemma last(cs: List[C], ds: List[C]):
    require all(w(cs[i]) == w(ds[i]) for i in range(len(cs)))
    ensure sum(w(cs[i]) for i in range(len(cs))) == sum(w(ds[i]) for i in range(len(ds)))
`, false},
		"a first term that may differ": {`
lemma last(cs: List[C], ds: List[C]):
    require len(cs) == len(ds) and all(w(cs[i]) == w(ds[i]) for i in range(1, len(cs)))
    ensure sum(w(cs[i]) for i in range(len(cs))) == sum(w(ds[i]) for i in range(len(ds)))
`, false},
		"a last term that may differ": {`
lemma last(cs: List[C], ds: List[C]):
    require len(cs) == len(ds) and all(w(cs[i]) == w(ds[i]) for i in range(len(cs) - 1))
    ensure sum(w(cs[i]) for i in range(len(cs))) == sum(w(ds[i]) for i in range(len(ds)))
`, false},
		"one term more": {`
lemma last(cs: List[C], a: int, b: int):
    require 0 <= a <= b < len(cs)
    ensure sum(w(c) for c in cs[a:b]) == sum(w(cs[i]) for i in range(a, b + 1))
`, false},
		"a wrong shift": {`
lemma last(cs: List[C], a: int, b: int):
    require 0 <= a <= b < len(cs)
    ensure sum(w(cs[a:b][i]) for i in range(b - a)) == sum(w(cs[a + 1 + i]) for i in range(b - a))
`, false},
		"a part that may end behind the list": {`
lemma last(cs: List[C], a: int, b: int):
    ensure sum(w(c) for c in cs[a:b]) == sum(w(cs[i]) for i in range(a, b))
`, false},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			if got := oneClaim(t, "", c.code); got != c.want {
				t.Errorf("proved = %v, want %v", got, c.want)
			}
		})
	}
}

// A claim about the elements of a part of a list is the same whether the part is
// written out or has a name.
func TestClaimsAboutPartsMeet(t *testing.T) {
	t.Parallel()
	for name, c := range map[string]struct {
		code string
		want bool
	}{
		"a precondition about two slices": {`
lemma p(a: List[int], b: List[int], i: int):
    require 0 <= i <= len(a) and i <= len(b)
    require all(x in b[i:] for x in a[i:])
    ensure len(a[i:]) == 0 or len(b[i:]) > 0
    q(a[i:], b[i:])
`, true},
		"to a function": {`
lemma last(a: List[int], b: List[int], i: int, j: int):
    require 0 <= i <= j <= len(a) and j <= len(b)
    require all(x in b[i:j] for x in a[i:j])
    ensure within(a[i:j], b[i:j])
`, true},
		"from a function": {`
lemma last(a: List[int], b: List[int], i: int):
    require 0 <= i <= len(a) and i <= len(b)
    require within(a[i:], b[i:])
    ensure all(x in b[i:] for x in a[i:])
`, true},
		"some element": {`
lemma some(xs: List[int], ys: List[int]):
    require any(x in ys for x in xs)
    ensure len(ys) > 0

lemma last(a: List[int], b: List[int], i: int):
    require 0 <= i <= len(a) and i <= len(b)
    require any(x in b[i:] for x in a[i:])
    ensure true
    some(a[i:], b[i:])
`, true},
		"names in a proof": {`
lemma last(a: List[int], b: List[int], i: int):
    require 0 <= i <= len(a) and i <= len(b)
    require all(x in b[i:] for x in a[i:])
    ensure true
    s = a[i:]
    t = b[i:]
    assert all(any(t[k] == s[j] for k in range(len(t))) for j in range(len(s)))
`, true},
		"any start": {`
lemma last(a: List[int], b: List[int], i: int):
    require all(x in b[i:] for x in a[i:])
    ensure true
    q(a[i:], b[i:])
`, true},
		"one element more to find": {`
lemma last(a: List[int], b: List[int], i: int):
    require 0 < i <= len(a) and i <= len(b)
    require all(x in b[i:] for x in a[i:])
    ensure true
    q(a[i - 1:], b[i:])
`, false},
		"one element less to find it in": {`
lemma last(a: List[int], b: List[int], i: int):
    require 0 <= i < len(a) and i < len(b)
    require all(x in b[i:] for x in a[i:])
    ensure true
    q(a[i:], b[i + 1:])
`, false},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			if got := oneClaim(t, bySlices, c.code); got != c.want {
				t.Errorf("proved = %v, want %v", got, c.want)
			}
		})
	}
}

// In promises and proofs, clone() gives the value itself.
func TestClonesInProofs(t *testing.T) {
	t.Parallel()
	const spec = `
type C(a: int, xs: List[int]) implements Clone

type Rep(xs: List[int]) implements Clone

type Named(clone: int) implements Clone

fn words(cs: List[C]) -> List[List[int]]:
    return [c.xs.clone() for c in cs]

law copies(cs: List[C], r: Rep, named: Named):
    ensure cs.clone() == cs and r.clone() == r and named.clone() == named
    ensure words(cs.clone()) == [c.xs for c in cs]

fn go(n: int) -> int:
    require 0 <= n <= 9
    ensure result == n
`
	const code = `
use std::time
impl Rep:
    data: List[int]
    n: int
    invariant 0 <= self.n <= len(self.data)
    represents Rep(self.data[:self.n])

proof copies(cs: List[C], r: Rep, named: Named):
    pass

fn lasts(cs: List[C]) -> List[int]:
    return [] if len(cs) == 0 else cs[len(cs) - 1].xs.clone()

lemma lastsAre(cs: List[C]):
    require len(cs) > 0
    ensure lasts(cs) == cs[len(cs) - 1].xs

fn both(r: Rep) -> Rep:
    return r.clone()

fn one[T: Clone](x: T) -> T:
    return x.clone()

lemma anyType[T](x: T, xs: List[T], c: Shared[C], r: Rep):
    ensure one(x) == x and one(xs) == xs and one(c) == c
    ensure c.clone().value == c.value and both(r).xs == r.xs

fn sameName(f: Named) -> Named:
    ensure result == f
    return f.clone()

fn again(out: Sender[int]) -> Sender[int]:
    return out.clone()

impl go(n: int) -> int:
    cs = [C(n, [n]), C(1, [4, n])]
    v = one(cs[1].xs[1:2])
    assert v == cs[1].xs.clone()[1:]
    named = sameName(Named(7))
    assert named.clone() == named
    out, inbox = Channel[int].new(1)
    other = again(out)
    _ = other.sendWithin(1, time.zero)
    _ = inbox
    last = lasts(cs)
    return last[1] if v[0] == n else 0
`
	files := map[string]string{"spec.sa": spec, "a.sa": code}
	for _, d := range check(t, files).Diagnostics {
		t.Fatal(d)
	}
	if out, err := exec.Command(program(t, code, spec, "go"), "6").CombinedOutput(); err != nil || string(out) != "6\n" {
		t.Errorf("got %q, %v", out, err)
	}
	for name, c := range map[string]struct{ code, kind, says string }{
		"an end of a channel":  {"lemma l(s: Sender[int]):\n    ensure s.clone() == s", "channel", "one owner"},
		"what holds an end":    {"type Box[T](x: T)\nlemma l(s: List[Box[Receiver[int]]]):\n    ensure len(s.clone()) == len(s)", "channel", "one owner"},
		"an Atomic":            {"lemma l(s: Atomic[C]):\n    ensure s.clone() == s", "unknown-name", "has no method clone"},
		"a connection":         {"use std::net\nlemma l(s: net.Connection):\n    ensure s.clone() == s", "owner", "there is only one"},
		"another method":       {"lemma l(cs: List[C]):\n    ensure cs.pop() == cs[0]", "unknown-name", "has no method pop"},
		"another value":        {"lemma l(cs: List[C], ds: List[C]):\n    ensure cs.clone() == ds", "unproved", ""},
		"a clone of its own":   {"type Own(n: int)\nimpl Own:\n    n: int\n    fn clone(self) -> Own:\n        return Own(self.n + 1)", "duplicate", "by itself"},
		"a replace of its own": {"type Own(n: int)\nimpl Own:\n    n: int\n    fn replace(mut self, x: Own) -> Own:\n        self.n = x.n\n        return Own(7)", "duplicate", "by itself"},
		"one that is asked":    {"interface Two:\n    fn clone(self) -> int", "duplicate", "by itself"},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			ds := check(t, map[string]string{"spec.sa": "type C(a: int, xs: List[int]) implements Clone\n", "a.sa": c.code + "\n"}).Diagnostics
			if len(ds) == 0 || ds[0].Code != c.kind || !strings.Contains(ds[0].Message, c.says) {
				t.Errorf("got %v, want %s: %s", ds, c.kind, c.says)
			}
		})
	}
}
