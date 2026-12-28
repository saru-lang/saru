package toolchain

import (
	"fmt"
	"math/rand"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/native"
)

// Two maps with the same entries are equal, whatever tables they have beside these. A proof
// has always taken them for that where code compares values of any type.
const (
	equalSpec = `type Held = Nothing | Holds(m: Map[int, int], s: Set[int]) | Both(many: List[Held]) implements Clone

fn alike[T](a: T, b: T) -> bool:
    return a == b

fn place[T](xs: List[T], x: T) -> bool:
    ensure result == (x in xs)

`
	equalCode = `impl alike[T](a: T, b: T) -> bool:
    return a == b

impl place[T](xs: List[T], x: T) -> bool:
    return x in xs

type Beside(m: Map[int, int], n: int)

`
	ofFour = "(a: Map[int, int], b: Map[int, int], s: Set[int], t: Set[int]) -> bool"
)

// Each asks in code whether two maps and two sets are equal, and has what promises say of that.
var equalAsked = []struct{ code, says string }{
	{"a == b", "ensure result == (a == b)"},
	{"not (a != b)", "ensure result == (a == b)"},
	{"alike(a, b)", "ensure result == (a == b)"},
	{"[a.clone(), a.clone()] == [a.clone(), b.clone()]", "ensure result == ([a, a] == [a, b])"},
	{"Some(a.clone()) == Some(b.clone())", "ensure result == (Some(a) == Some(b))"},
	{"a in [b.clone()]", "ensure result == (a in [b])"},
	{"place([b.clone()], a)", "ensure result == (a in [b])"},
	{"Beside(a.clone(), 1) == Beside(b.clone(), 1)", "ensure result implies a == b"},
	{"Map.from([Map.Entry(a.clone(), 1)]).has(b)", "ensure a == b implies result"},
	{"s == t", "ensure result == (s == t)"},
	{"alike(s, t)", "ensure result == (s == t)"},
	{"Set.from([s.clone()]).has(t)", "ensure s == t implies result"},
	{"Holds(a.clone(), s.clone()) == Holds(b.clone(), t.clone())", "ensure result == (Holds(a, s) == Holds(b, t))"},
	{"alike(Holds(a.clone(), s.clone()), Holds(b.clone(), t.clone()))", "ensure result == (Holds(a, s) == Holds(b, t))"},
	{"Set.from([Holds(a.clone(), s.clone())]).has(Holds(b.clone(), t.clone()))", "ensure Holds(a, s) == Holds(b, t) implies result"},
	{"Both([Holds(a.clone(), s.clone()), Nothing]) == Both([Holds(b.clone(), t.clone()), Nothing])", "ensure true"},
	{"(hash(a) == hash(b)) == (a == b) and (hash(s) == hash(t)) == (s == t)", "ensure true"},
}

// The proof, the interpreter and the program agree on that for maps that are made in several
// ways, and so on what they say of two that differ.
func TestEqualIsWhatPromisesSee(t *testing.T) {
	t.Parallel()
	spec, code := equalSpec, equalCode
	for i, q := range equalAsked {
		spec += fmt.Sprintf("fn q%d%s:\n    %s\n\n", i, ofFour, q.says)
		code += fmt.Sprintf("impl q%d%s:\n    return %s\n\n", i, ofFour, q.code)
	}
	proof := check(t, map[string]string{"spec.sa": spec, "a.sa": code})
	if len(proof.Diagnostics) > 0 {
		t.Fatal(proof.Diagnostics)
	}
	for seed := range 8 {
		t.Run(fmt.Sprint(seed), func(t *testing.T) {
			t.Parallel()
			run, want := madeAlike(seed)
			own := code + "impl f(xs: List[int]) -> List[int]:\n    mut out: List[int] = []\n" + run + "    return out\n"
			exe := filepath.Join(t.TempDir(), "f")
			if wrong, ran := unlikeWith(t, exe, spec+randomSpec, own, []int64{1}, false, native.Options{CheckMemory: true, Target: tested(t)}); wrong != "" || !ran {
				t.Fatal("the interpreter: " + wrong)
			}
			if got, err := output(t, exe, "1"); err != nil || strings.TrimSpace(got) != strings.TrimSpace(want) {
				t.Errorf("%v\n%s\nnot\n%s", err, got, want)
			}
		})
	}
}

// madeAlike makes maps and sets, each twice and in two ways, and asks all of them. It gives
// the answers as well.
func madeAlike(seed int) (code, want string) {
	r := rand.New(rand.NewSource(int64(seed)))
	var run strings.Builder
	const rounds = 2
	for k := range rounds {
		n := []int{0, 1, 7, 8, 9, 17}[r.Intn(6)]
		keys := r.Perm(30)[:n]
		more := r.Perm(30)
		say := func(format string, args ...any) { fmt.Fprintf(&run, "    "+format+"\n", args...) }
		say("mut a%d: Map[int, int] = Map.new()", k)
		say("mut s%d: Set[int] = Set.new()", k)
		for _, x := range keys {
			say("a%d.put(%d, %d)", k, x, x*x)
			say("_ = s%d.add(%d)", k, x)
		}
		switch r.Intn(4) {
		case 0:
			say("mut b%d = Map.from(a%d.entries().clone())", k, k)
			say("mut t%d = Set.from(s%d.values())", k, k)
		case 1: // the table has grown, and the last ones are taken out again
			say("mut b%d = a%d.clone()", k, k)
			say("mut t%d = s%d.clone()", k, k)
			extra := slices.DeleteFunc(slices.Clone(more), func(x int) bool { return slices.Contains(keys, x) })
			for _, x := range extra {
				say("b%d.put(%d, 1)", k, x)
				say("_ = t%d.add(%d)", k, x)
			}
			for _, x := range slices.Backward(extra) {
				say("_ = b%d.remove(%d)", k, x)
				say("_ = t%d.remove(%d)", k, x)
			}
		case 2: // what was there before is gone
			say("mut b%d: Map[int, int] = Map.new()", k)
			say("mut t%d: Set[int] = Set.new()", k)
			for _, x := range more {
				say("b%d.put(%d, 1)", k, x)
				say("_ = t%d.add(%d)", k, x)
			}
			say("b%d.clear()", k)
			say("t%d.clear()", k)
			for _, x := range keys {
				say("b%d.put(%d, %d)", k, x, x*x)
				say("_ = t%d.add(%d)", k, x)
			}
		default: // the values come later
			say("mut b%d: Map[int, int] = Map.new()", k)
			say("mut t%d: Set[int] = Set.new()", k)
			for _, x := range keys {
				say("b%d.put(%d, 0)", k, x)
				say("_ = t%d.add(%d)", k, x)
			}
			for _, x := range keys {
				say("b%d.put(%d, %d)", k, x, x*x)
			}
		}
		same := "1"
		if r.Intn(3) == 0 {
			same = "0"
			say("b%d.put(100, 1)", k)
			say("_ = t%d.add(100)", k)
		}
		for i := range equalAsked {
			say("out.push(1 if q%d(a%d, b%d, s%d, t%d) else 0)", i, k, k, k, k)
			if i == len(equalAsked)-1 {
				same = "1"
			}
			want += same + " "
		}
	}
	return run.String(), want
}

// What a type has beside what it stands for is not known from a comparison, however the two
// values are compared.
func TestNoNewsOfWhatIsHidden(t *testing.T) {
	t.Parallel()
	const spec = `type Two(n: int) implements Clone:
    fn of(n: int, extra: int) -> Two:
        ensure result.n == n
`
	const code = `impl Two:
    shown: int
    extra: int

    represents Two(self.shown)

    impl of(n: int, extra: int) -> Two:
        return Two(n, extra)

    fn both(self, other: Two) -> bool:
        ensure result
        return self.extra == other.extra if ASK else true

    fn known(self, other: Two) -> bool:
        ensure result
        return self.shown == other.shown if ASK else true

type Pair[T](x: T, y: int)

type Beside(x: Two, y: int)

type Either = No | Yes(x: Two)

fn alike[T](a: T, b: T) -> bool:
    return a == b

fn told[T](a: T, b: T) -> bool:
    ensure result == (a == b)
    return a == b

fn place[T](xs: List[T], x: T) -> int:
    ensure -1 <= result < len(xs) and (result >= 0 implies xs[result] == x)
    for i in range(len(xs)):
        if xs[i] == x:
            return i
    return -1
`
	for _, ask := range []string{
		"self == other", "not (self != other)", "alike(self, other)", "told(self, other)", "[self.clone()] == [other.clone()]",
		"Some(self.clone()) == Some(other.clone())", "self in [other.clone()]", "place([self.clone()], other) == 0",
		"Pair(self.clone(), 1) == Pair(other.clone(), 1)", "Beside(self.clone(), 1) == Beside(other.clone(), 1)",
		"Yes(self.clone()) == Yes(other.clone())", "alike(Some(self.clone()), Some(other.clone()))", "Shared.new(self.clone()) == Shared.new(other.clone())",
	} {
		t.Run(ask, func(t *testing.T) {
			t.Parallel()
			r := check(t, map[string]string{"spec.sa": spec, "a.sa": strings.ReplaceAll(code, "ASK", ask)})
			if len(r.Diagnostics) != 1 || r.Diagnostics[0].Function != "Two~.both" {
				t.Errorf("%v", r.Diagnostics)
			}
		})
	}
}

// Where represents computes something, two values that stand for the same may be stored
// differently, and the program finds that they differ. So nothing that was proved for all
// types can be said of them.
func TestWhatNoCodeForAllTypesCompares(t *testing.T) {
	t.Parallel()
	const spec = `type Sum(total: int) implements Clone:
    fn of(a: int, b: int) -> Sum:
        require 0 <= a <= 100 and 0 <= b <= 100
        ensure result.total == a + b
`
	const code = `impl Sum:
    a: int
    b: int

    represents Sum(self.a + self.b)

    impl of(a: int, b: int) -> Sum:
        return Sum(a, b)

type Beside(m: Map[int, int], n: int)

fn alike[T](a: T, b: T) -> bool:
    return a == b

fn told[T](x: T) -> int:
    return hash(x)

`
	for name, c := range map[string]struct{ code, want string }{
		"itself":                 {"fn f(a: Sum, b: Sum) -> bool:\n    ensure result implies a.total == b.total\n    return a == b\n", ""},
		"the other way":          {"fn f(a: Sum, b: Sum) -> bool:\n    require a.total == b.total\n    ensure result\n    return a == b\n", "cannot prove"},
		"for any type":           {"fn f(a: Sum, b: Sum) -> bool:\n    return alike(a, b)\n", "a Sum is stored in another way than promises see it"},
		"in an Option":           {"fn f(a: Sum, b: Sum) -> bool:\n    return alike(Some(a.clone()), Some(b.clone()))\n", "has a Sum in it"},
		"a hash":                 {"fn f(a: Sum) -> int:\n    return told(a)\n", "a Sum is stored in another way than promises see it"},
		"a key":                  {"fn f(m: Map[Sum, int], a: Sum) -> bool:\n    return m.has(a)\n", "a Sum is stored in another way than promises see it"},
		"a type that is no fact": {"fn f(a: Beside, b: Beside) -> bool:\n    return alike(a, b)\n", "no promise can name a Beside"},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			r := check(t, map[string]string{"spec.sa": spec, "a.sa": code + c.code})
			if c.want == "" && len(r.Diagnostics) > 0 || c.want != "" && (len(r.Diagnostics) == 0 || !strings.Contains(r.Diagnostics[0].Message, c.want)) {
				t.Errorf("want %q, got %v", c.want, r.Diagnostics)
			}
		})
	}
}
