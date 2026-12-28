package verify

import (
	"math/rand"
	"slices"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/kernel"
	"github.com/saru-lang/saru/pkg/prover"
	"github.com/saru-lang/saru/std"
)

const aboutSteps = `type Shape = Dot | Line(length: int) | Box(width: int, height: int)

fn total(xs: List[int]) -> int:
    decreases len(xs)
    if len(xs) == 0:
        return 0
    return xs[0] + total(xs[1:])

fn isSmall(n: int) -> bool:
    return 0 <= n < 10

fn sides(shape: Shape) -> int:
    match shape:
        case Dot: return 0
        case Line(length): return length
        case Box(width, height): return width + height

type Decimal(isNegative: bool, digits: bytes, power: int)

fn placeOfE(s: bytes, at: int) -> int:
    decreases len(s) - at
    if at < 0 or at >= len(s):
        return len(s)
    return at if s[at] == 'e' else placeOfE(s, at + 1)

fn decimal(s: bytes) -> Decimal:
    plain = s[1:] if s.startsWith("-") else s
    end = placeOfE(plain, 0)
    point = plain[:end].find(".")
    digits = plain[:end] if point is None else plain[:point.value] + plain[point.value + 1:end]
    return Decimal(s.startsWith("-"), digits, len(plain[end + 1:]) - (0 if point is None else end - point.value - 1))

fn isStop(c: int) -> bool:
    return c == '[' or c == ']' or c == ','

fn wordEnd(s: bytes, at: int) -> int:
    decreases len(s) - at
    if at < 0 or at >= len(s) or s[at] in "[],":
        return at
    return wordEnd(s, at + 1)

`

// steps has a proof for each rule, written out in full, and what makes it wrong if it stands in
// place of what is before it.
var steps = map[string]struct{ right, from, to string }{
	"a call is opened": {`lemma f(n: int):
    require isSmall(n)
    ensure isSmall(n + 1) or n == 9
    pass
`, "n == 9", "n == 8"},
	"a call is opened once": {`lemma f(xs: List[int]):
    require len(xs) == 2
    ensure total(xs) == xs[0] + xs[1]
    assert total(xs[1:][1:]) == 0
    assert total(xs[1:]) == xs[1] + total(xs[1:][1:])
    assert total(xs) == xs[0] + total(xs[1:])
`, "    assert total(xs[1:][1:]) == 0\n    assert total(xs[1:]) == xs[1] + total(xs[1:][1:])\n", ""},
	"equals in calls and values": {`lemma f(a: List[int], b: List[int]):
    require a == b
    ensure Line(total(a)) == Line(total(b))
    pass
`, "require a == b", "require len(a) == len(b)"},
	"a chain": {`lemma f(a: List[int], b: List[int], c: List[int]):
    require total(a) == total(b) == total(c)
    ensure total(c) == total(a)
    pass
`, "== total(c)", ">= total(c)"},
	"linear arithmetic": {`lemma f(a: int, b: int):
    require a < b and 3 * b <= a + 7
    ensure a <= 2
    pass
`, "a <= 2", "a <= 1"},
	"division by a number": {`lemma f(n: int):
    require n % 4 == 3
    ensure n // 4 * 4 + 3 == n
    pass
`, "n % 4", "n % 5"},
	"cases that are written": {`lemma f(shape: Shape):
    require shape is Dot or shape is Line and shape.length >= 0
    ensure sides(shape) >= 0
    if shape is Dot:
        assert sides(shape) == 0
    else:
        assert sides(shape) == shape.length
`, "shape.length >= 0", "shape.length >= -1"},
	"the only case left": {`lemma f(shape: Shape):
    require not shape is Box and not shape is Dot
    ensure sides(shape) == shape.length
    pass
`, " and not shape is Dot", ""},
	"induction": {`lemma f(xs: List[int]):
    require all(x >= 0 for x in xs)
    ensure total(xs) >= 0
    decreases len(xs)
    if len(xs) > 0:
        f(xs[1:])
`, "x >= 0 for", "x >= -1 for"},
	"for each": {`lemma f(xs: List[int]):
    require all(x >= 1 for x in xs)
    ensure all(2 * x >= 2 for x in xs)
    assert all(2 * xs[i] >= 2 for i in range(len(xs))):
        assert xs[i] >= 1
`, "2 * xs[i] >= 2", "2 * xs[i] >= 3"},
	"for each number that is only compared": {`lemma f(xs: List[int], from: int, to: int, day: int):
    require from <= day < to
    require all(all(x < d or x > d + 1 for x in xs) for d in range(from, to))
    ensure all(x < day or x > day + 1 for x in xs)
    pass
`, "day < to", "day <= to"},
	"any": {`lemma f(xs: List[int], day: int, i: int):
    require 0 <= i < len(xs) and day <= xs[i] <= day + 1
    ensure any(any(x == d or x == d + 1 for x in xs) for d in range(day, day + 70))
    pass
`, "day + 1\n", "day + 71\n"},
	"for each of a few": {`lemma f(s: bytes, at: int):
    require 0 <= at < len(s) and not isStop(s[at])
    ensure wordEnd(s, at) == wordEnd(s, at + 1)
    pass
`, "not isStop(s[at])", "s[at] != ','"},
	"lists of the same pieces": {`lemma f(a: List[int], b: List[int]):
    require len(a) > 0
    ensure (a + b)[1:] == a[1:] + b
    pass
`, "len(a) > 0", "len(b) > 0"},
	"a part behind the end": {`lemma f():
    ensure decimal("1.50") == Decimal(false, "150", -2)
    ensure decimal("-99") == Decimal(true, "99", 0) and decimal("1") == Decimal(false, "1", 0)
    pass
`, "-2", "-1"},
	"a call of known values is computed": {`lemma f(s: bytes, n: int):
    require s == "1.50" and n == placeOfE(s, 0)
    ensure s[:n] == "1.50" and s[n + 1:] == ""
    pass
`, "n == placeOfE(s, 0)", "n == placeOfE(s, 1) - 1"},
	"one of a few": {`lemma f(s: bytes, at: int):
    require 0 <= at < len(s) and isStop(s[at])
    ensure wordEnd(s, at) == at
    pass
`, "isStop(s[at])", "not isStop(s[at])"},
	"floats that are compared": {`lemma f(x: f64):
    require x == -300.0
    ensure f64.trunc(x) == -300 and x <= -f64(299) and -2.5 < 0.5
    pass
`, "f64(299)", "f64(301)"},
	"what has no variables": {`lemma f():
    ensure total([1, 2, 3]) == 6
    pass
`, "== 6", "== 7"},
}

// inFull says for each claim of f whether the rules for written steps show it.
func inFull(t *testing.T, code string) (claims []*Obligation, shown []bool) {
	t.Helper()
	prog, d := frontend.Load(&frontend.Package{Shown: true, Files: map[string]string{"a.sa": aboutSteps + code}}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	for _, o := range Obligations(prog, true) {
		if core.Plain(o.Fn) != "f" {
			continue
		}
		settleAll(o.Env, o.all())
		p := prover.Written(o.Env, o.all())
		if p != nil {
			if err := kernel.Check(o.Env, o.all(), p); err != nil {
				t.Error(err)
			}
		}
		claims, shown = append(claims, o), append(shown, p != nil)
	}
	if len(claims) == 0 {
		t.Fatal("there is nothing to show")
	}
	return claims, shown
}

// [spec: proving/steps-in-full]
func TestStepsInFull(t *testing.T) {
	for name, c := range steps {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			claims, shown := inFull(t, c.right)
			for i, o := range claims {
				if !shown[i] {
					t.Errorf("not shown: line %d, %s", o.Pos.Line, o.What)
				}
			}
			if !strings.Contains(c.right, c.from) {
				t.Fatal("nothing to make wrong")
			}
			if _, shown := inFull(t, strings.Replace(c.right, c.from, c.to, 1)); !slices.Contains(shown, false) {
				t.Error("the wrong copy is shown too")
			}
		})
	}
}

// Names, the order and facts that have nothing to do with a claim change nothing, unless these
// facts contradict each other, from which anything follows.
//
// [spec: proving/steps-in-full]
func TestStepsInFullAmongOthers(t *testing.T) {
	var others []*Obligation
	for _, c := range steps {
		claims, _ := inFull(t, c.right)
		others = append(others, claims...)
	}
	for name, c := range steps {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			for _, code := range []string{c.right, strings.Replace(c.right, c.from, c.to, 1)} {
				claims, shown := inFull(t, code)
				for i, o := range claims {
					for seed := range 12 {
						r := rand.New(rand.NewSource(int64(seed)))
						now := renamed(o.all(), "#", r)
						if seed%2 == 1 {
							var more []*kernel.Term
							for range 5 {
								more = append(more, renamed(others[r.Intn(len(others))].all(), "%", r).Hyps...)
							}
							if prover.Written(o.Env, kernel.Sequent{Hyps: more, Goal: kernel.False()}) != nil {
								continue
							}
							now.Hyps = append(now.Hyps, more...)
						}
						r.Shuffle(len(now.Hyps), func(i, j int) { now.Hyps[i], now.Hyps[j] = now.Hyps[j], now.Hyps[i] })
						settleAll(o.Env, now)
						if got := prover.Written(o.Env, now) != nil; got != shown[i] {
							t.Errorf("line %d, %s: shown %v, and changed by %d %v", o.Pos.Line, o.What, shown[i], seed, got)
						}
					}
				}
			}
		})
	}
}

// renamed gives a claim with other names for its variables, which end in mark.
func renamed(sq kernel.Sequent, mark string, r *rand.Rand) kernel.Sequent {
	names := map[string]*kernel.Term{}
	var in func(t *kernel.Term)
	in = func(t *kernel.Term) {
		if t.Op == kernel.OpVar && !kernel.IsBound(t.Name) && names[t.Name] == nil {
			names[t.Name] = kernel.Var(string(rune('a'+r.Intn(26)))+strings.Repeat("x", len(names)+1)+mark, t.Sort)
		}
		for _, a := range t.Args {
			in(a)
		}
	}
	for _, f := range append(slices.Clone(sq.Hyps), sq.Goal) {
		in(f)
	}
	out := kernel.Sequent{Goal: sq.Goal.Subst(names)}
	for _, h := range sq.Hyps {
		out.Hyps = append(out.Hyps, h.Subst(names))
	}
	return out
}
