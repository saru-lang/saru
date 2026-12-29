package toolchain

import (
	"github.com/saru-lang/saru/pkg/frontend"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/core"
)

// needsOf checks a package of these files and gives what it still needs, as "NAME: WHY".
func needsOf(t *testing.T, files map[string]string) (*Result, []string) {
	t.Helper()
	dir := inFiles(t, files)
	r, err := Check(dir)
	if err != nil {
		t.Fatal(err)
	}
	var out []string
	for _, w := range r.ToWrite {
		out = append(out, w.Name+": "+w.Why)
	}
	return r, out
}

const shelfSpec = `pub type Shelf = Empty | Full(books: Books) implements Clone, Titled:
    fn titled(self, name: string) -> Shelf:
        return Full([name]) if self is Empty else self

interface Titled:
    fn titled(move self, name: string) -> Self

type Books = List[string] implements Clone:
    fn of(names: List[string]) -> Books:
        ensure result == names

fn pairs(xs: List[int]) -> List[int]:
    return xs + mirrored(xs) if areSmall(xs) else []

fn mirrored(xs: List[int]) -> List[int]:
    decreases len(xs)
    return [] if len(xs) == 0 else [xs[len(xs) - 1]] + mirrored(xs[:len(xs) - 1])

fn areSmall(xs: List[int]) -> bool:
    return all(x < 100 for x in xs)

fn tail(xs: bytes, from: int) -> int:
    require 0 <= from
    return len(xs[from:])

fn best(xs: List[int]) -> int:
    require len(xs) > 0
    ensure isBest(xs, result, [])

fn isBest(xs: List[int], most: int, more: List[int]) -> bool:
    return most in xs + more and all(x <= most for x in xs)

law nothingHasNoPairs():
    ensure pairs([]) == []
`

func TestASpecAloneSaysAllThatItNeeds(t *testing.T) {
	t.Parallel()
	r, got := needsOf(t, map[string]string{"spec.sa": shelfSpec})
	want := []string{
		"Shelf.titled: line 3 cannot run: expected Books, found a list",
		"Books: how its values are stored: fields, and a line represents",
		"Books.of: only its promise is there",
		`pairs: line 13 cannot run: + joins lists in promises and proofs; code writes xs.append(ys), or f"{a}{b}" for texts`,
		`mirrored: line 17 cannot run: + joins lists in promises and proofs; code writes xs.append(ys), or f"{a}{b}" for texts`,
		"tail: line 24 runs only if the bounds are in order and in range",
		"best: only its promise is there",
		"nothingHasNoPairs: a law has a proof",
	}
	if !slices.Equal(got, want) {
		t.Errorf("needed are\n%s\nand not\n%s", strings.Join(got, "\n"), strings.Join(want, "\n"))
	}
	begins := `impl Shelf:
    impl titled(move self, name: string) -> Shelf:
pub impl Books:
    impl of(names: List[string]) -> Books:
impl pairs(xs: List[int]) -> List[int]:
impl mirrored(xs: List[int]) -> List[int]:
impl tail(xs: bytes, from: int) -> int:
impl best(xs: List[int]) -> int:
proof nothingHasNoPairs():`
	if r.Begins != begins {
		t.Errorf("it begins\n%s\nand not\n%s", r.Begins, begins)
	}
	for _, d := range r.Diagnostics {
		if d.Code != unimplemented {
			t.Errorf("this is only wrong as long as the rest is not there: %v", d)
		}
	}
}

// What an impl stands for is not needed any more, and what the code beside it does not call either.
func TestWhatIsWrittenNeedsNothingMore(t *testing.T) {
	t.Parallel()
	spec := `fn twice(xs: List[int]) -> List[int]:
    return joined(xs, xs)

fn joined(xs: List[int], ys: List[int]) -> List[int]:
    return xs + ys

fn thrice(xs: List[int]) -> List[int]:
    return joined(joined(xs, xs), xs)
`
	twice := `impl twice(xs: List[int]) -> List[int]:
    mut out = xs.clone()
    out.append(xs)
    return out
`
	if _, got := needsOf(t, map[string]string{"spec.sa": spec, "a.sa": twice}); len(got) > 0 {
		t.Errorf("a check that passes asks for %v", got)
	}
	_, got := needsOf(t, map[string]string{"spec.sa": spec + "\nlaw nothing():\n    ensure twice([]) == []\n", "a.sa": twice})
	short := func(ws []string) (out []string) {
		for _, w := range ws {
			name, _, _ := strings.Cut(w, ":")
			out = append(out, name)
		}
		return out
	}
	if want := []string{"joined", "nothing"}; !slices.Equal(short(got), want) {
		t.Errorf("needed are %v, not %v", short(got), want)
	}
	_, got = needsOf(t, map[string]string{"spec.sa": strings.Split(spec, "\nfn thrice")[0] + "\nlaw nothing():\n    ensure twice([]) == []\n", "a.sa": twice})
	if want := []string{"nothing"}; !slices.Equal(short(got), want) {
		t.Errorf("needed are %v, not %v", short(got), want)
	}
	_, got = needsOf(t, map[string]string{"spec.sa": "", "a.sa": "use lists\n\nfn f(xs: List[int]) -> int:\n    return lists.longest(xs)\n", "lists/spec.sa": "fn longest(xs: List[int]) -> int:\n    ensure result == len(xs)\n" + spec})
	if want := []string{"longest", "joined"}; !slices.Equal(short(got), want) {
		t.Errorf("needed of a module are %v, not %v", short(got), want)
	}
}

// Code that calls a method of the spec which is no code yet is no reason to leave it out.
func TestAMethodThatCodeCallsIsNeeded(t *testing.T) {
	t.Parallel()
	_, got := needsOf(t, map[string]string{
		"spec.sa": "type Row(xs: List[int]) implements Clone:\n    fn twice(self) -> List[int]:\n        return self.xs + self.xs\n\nfn f(r: Row) -> int:\n    ensure result == len(r.twice())\n",
		"a.sa":    "impl f(r: Row) -> int:\n    return len(r.twice())\n",
	})
	if len(got) != 1 || !strings.HasPrefix(got[0], "Row.twice: line 3 cannot run: + joins lists") {
		t.Errorf("needed are %v", got)
	}
}

// A mistake in what a spec says is none that an impl repairs.
func TestAMistakeInASpecIsNoNeed(t *testing.T) {
	t.Parallel()
	r, got := needsOf(t, map[string]string{"spec.sa": "fn f(n: int) -> int:\n    return m + 1\n\nfn g(n: int) -> int:\n    ensure result > n\n"})
	if want := []string{"g: only its promise is there"}; !slices.Equal(got, want) {
		t.Errorf("needed are %v, not %v", got, want)
	}
	if !slices.ContainsFunc(r.Diagnostics, func(d *core.Diagnostic) bool { return d.Pos.Line == 2 && strings.Contains(d.Message, "m") }) {
		t.Errorf("the mistake is not among %v", r.Diagnostics)
	}
}

// Whoever names a file like the one with the stand-ins has to prove what is in it.
func TestStandInsAreNoWayAroundAProof(t *testing.T) {
	t.Parallel()
	r := check(t, map[string]string{
		"spec.sa":         "fn next(n: int) -> int:\n    require 0 <= n <= 100\n    ensure result == n + 1\n",
		frontend.StandIns: "impl next(n: int) -> int:\n    return 7\n",
	})
	if r.OK || r.Diagnostics[0].Code != "unproved" {
		t.Errorf("proved %v: %v", r.OK, r.Diagnostics)
	}
}

// The laws of an interface are to be proved, so each is listed with how its proof begins, and what
// begins so is all that they lack.
//
// [spec: proving/laws-of-an-interface]
func TestTheLawsOfAnInterfaceAreToWrite(t *testing.T) {
	t.Parallel()
	spec := "type Tally(count: int) implements Ordered:\n    fn before(self, b: Tally) -> bool:\n        return self.count < b.count\n"
	r, got := needsOf(t, map[string]string{"spec.sa": spec})
	want := []string{"Tally.oneWay: Ordered asks for this proof", "Tally.leadsOn: Ordered asks for this proof", "Tally.decides: Ordered asks for this proof"}
	if !slices.Equal(got, want) {
		t.Errorf("needed are %v, not %v", got, want)
	}
	if r.OK || len(r.Diagnostics) != len(want) {
		t.Errorf("OK is %v with %d mistakes: %v", r.OK, len(r.Diagnostics), r.Diagnostics)
	}
	for _, d := range r.Diagnostics {
		if d.Write == "" {
			t.Errorf("this does not say what to write: %v", d)
		}
	}
	code := strings.ReplaceAll(r.Begins+"\n", "):\n", "):\n        pass\n\n")
	if r, _ := needsOf(t, map[string]string{"spec.sa": spec, "tally.sa": code}); !r.OK {
		t.Errorf("with\n%s\nthere is still %v", code, r.Diagnostics)
	}
}

// A type parameter and its interface stand in the head of the block, and Self is the whole type.
func TestTheLawsOfAGenericType(t *testing.T) {
	t.Parallel()
	r, got := needsOf(t, map[string]string{"spec.sa": "type Pile[T: Clone](items: List[T]) implements Sized:\n    fn size(self) -> int:\n        return len(self.items)\n\ninterface Sized:\n    fn size(self) -> int\n\n    law grows(self, others: List[Self]):\n        ensure self.size() >= 0\n"})
	if want := []string{"Pile.grows: Sized asks for this proof"}; !slices.Equal(got, want) {
		t.Errorf("needed are %v, not %v", got, want)
	}
	if want := "impl Pile[T: Clone]:\n    proof grows(self, others: List[Pile[T]]):"; r.Begins != want {
		t.Errorf("it begins\n%s\nand not\n%s", r.Begins, want)
	}
}

func inFiles(t *testing.T, files map[string]string) string {
	t.Helper()
	dir := t.TempDir()
	for name, text := range files {
		at := filepath.Join(dir, name)
		if err := os.MkdirAll(filepath.Dir(at), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(at, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	return dir
}

// [spec: proving/style-beside-failures]
func TestStrictSaysTheStyleOfWhatFails(t *testing.T) {
	t.Parallel()
	dir := inFiles(t, map[string]string{
		"spec.sa": "fn half(number: int) -> int:\n    require 0 <= number <= 100\n    ensure result > number\n",
		"half.sa": "impl half(number: int) -> int:\n    q = number // 2\n    return q\n",
	})
	for _, strict := range []bool{false, true} {
		r, err := CheckWith(dir, Options{Strict: strict})
		if err != nil {
			t.Fatal(err)
		}
		if r.OK || strict != (len(r.Style) > 0) {
			t.Errorf("strict is %v: OK %v with the hints %v", strict, r.OK, r.Style)
		}
	}
}

// [spec: proving/mistakes-in-tests]
func TestCheckFindsMistakesInTests(t *testing.T) {
	t.Parallel()
	spec := "fn half(number: int) -> int:\n    return number // 2\n"
	test := "use std::test\n\nfn halves():\n    run = test.run([\"4\"])\n    test.equal(run.status, %)\n"
	for value, right := range map[string]bool{"0": true, `"a"`: false} {
		r, err := Check(inFiles(t, map[string]string{"spec.sa": spec, "tests/halves.sa": strings.ReplaceAll(test, "%", value)}))
		if err != nil {
			t.Fatal(err)
		}
		if r.OK != right || !right && (len(r.Diagnostics) != 1 || r.Diagnostics[0].Pos.File != "tests/halves.sa" || r.Diagnostics[0].Code != "type") {
			t.Errorf("%s: OK %v, %v", value, r.OK, r.Diagnostics)
		}
	}
}

func TestDocSaysThatBytesHaveAnOrder(t *testing.T) {
	t.Parallel()
	r, err := Doc("bytes", "")
	if err != nil {
		t.Fatal(err)
	}
	if !slices.ContainsFunc(r.Exports, func(e frontend.Export) bool { return strings.HasSuffix(e.Text, "impl bytes implements Ordered") }) {
		t.Error("nothing says that bytes have an order")
	}
}
