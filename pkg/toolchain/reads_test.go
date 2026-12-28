package toolchain

import (
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/core"
)

// A goal reads as the program would say it, and speaks of the values at its place.
func TestGoalsReadLikeTheProgram(t *testing.T) {
	t.Parallel()
	const types = `type Slot(from: int, to: int) implements Clone

fn isBusy(xs: List[Slot], minute: int) -> bool:
    return any(x.from <= minute < x.to for x in xs)

fn first(xs: List[Slot]) -> Option[Slot]:
    ensure result is Some implies len(xs) > 0
    return Some(xs[0]) if len(xs) > 0 else None

`
	for body, want := range map[string]string{
		"lemma f(xs: List[int], most: int):\n    ensure all(x <= most for x in xs)\n    pass\n":                                                              "all(xs[i] <= most for i in range(len(xs)))",
		"lemma f(xs: List[int], i: int):\n    ensure any(x == i for x in xs)\n    pass\n":                                                                    "any(xs[j] == i for j in range(len(xs)))",
		"lemma f(a: List[Slot], b: List[Slot], n: int):\n    ensure all(isBusy(a, m) == isBusy(b, m) for m in range(n, 2 * n))\n    pass\n":                  "all(isBusy(a, i) == isBusy(b, i) for i in range(n, 2 * n))",
		"lemma f(xs: List[int], n: int):\n    require 0 < n < len(xs)\n    ensure xs[:n - 1] + [xs[n + 1]] == xs[n:]\n    pass\n":                            "(xs[:n - 1] + [xs[n + 1]]) == xs[n:]",
		"lemma f(has: fn(int) -> bool, n: int):\n    ensure has(n) implies has(n + 1)\n    pass\n":                                                           "has(n) implies has(n + 1)",
		"fn f(xs: List[Slot]) -> int:\n    a = first(xs)\n    assert a is None\n    return 1\n":                                                              "first(…) is None",
		"fn f(n: int) -> int:\n    require 0 <= n <= 9\n    mut most = 0\n    for i in range(n):\n        most = i\n    assert most == 5\n    return most\n": "most == 5",
	} {
		r := check(t, map[string]string{"a.sa": types + body})
		if len(r.Diagnostics) != 1 || r.Diagnostics[0].Goal != want {
			t.Errorf("%s\ngives %v, not %s", body, goalsOf(r.Diagnostics), want)
		}
	}
}

func goalsOf(ds []*core.Diagnostic) (out []string) {
	for _, d := range ds {
		out = append(out, d.Message+": "+d.Goal)
	}
	return out
}

// Where code cannot run what a promise says, one message says so of each function, however
// much of it is wrong.
func TestPromisesThatCannotRunAskForOneImplEach(t *testing.T) {
	t.Parallel()
	r := check(t, map[string]string{"spec.sa": `type Tree = Leaf | Node(left: Tree, right: Tree)

type Part(tree: Tree, next: int)

fn both(a: Part, b: Part) -> Result[Part, Part]:
    return Ok(a) if a.next < b.next else Err(b)

fn other(a: Part) -> Option[Part]:
    return Some(a) if a.next > 0 else Some(Part(a.tree, 1))

fn count(n: int) -> int:
    require n < 9
    return n + 1
`, "main.sa": "fn main(args: List[bytes]) -> int:\n    a = Part(Leaf, len(args) % 9)\n    first = both(a, a)\n    second = other(a)\n    if first is Ok and second is Some:\n        return count(1)\n    return 0\n"})
	if len(r.Diagnostics) != 2 {
		t.Fatalf("%v", r.Diagnostics)
	}
	for i, want := range []string{"both needs an impl with a body, because code cannot run what its promise says in line 6: ", "other needs an impl"} {
		d := r.Diagnostics[i]
		if d.Pos.File != "spec.sa" || d.Pos.Line != 5+3*i || !strings.HasPrefix(d.Message, want) || !strings.HasPrefix(d.Write, "impl ") {
			t.Errorf("%v, and write %q", d, d.Write)
		}
	}
}

func TestTheBodyOfASpecThatCodeRuns(t *testing.T) {
	t.Parallel()
	const spec = "fn area(width: int, height: int) -> int:\n    return width * height\n\nfn twice(width: int) -> int:\n    return area(width, 2)\n"
	if r := check(t, map[string]string{"spec.sa": spec}); !r.OK {
		t.Errorf("no code runs it: %v", r.Diagnostics)
	}
	for body, why := range map[string]string{
		"area(width, 3)":       "area as it is written here, because shown calls it at shown.sa:3:",
		"twice(width)":         "area as it is written here, because shown calls twice at shown.sa:3:",
		"width + twice(width)": "area as it is written here, because shown calls twice at shown.sa:3:",
	} {
		r := check(t, map[string]string{"spec.sa": spec, "shown.sa": "fn shown(width: int) -> int:\n    require 0 <= width < 1000\n    return " + body + "\n"})
		said := 0
		for _, d := range r.Diagnostics {
			if strings.Contains(d.Note, "code runs "+why) && strings.Contains(d.Note, "an impl of it in another file may compute the same another way") {
				said++
			}
		}
		if len(r.Diagnostics) < 2 || said != 1 {
			t.Errorf("%s: it says %d times what runs in %v", body, said, r.Diagnostics)
		}
	}
	r := check(t, map[string]string{"spec.sa": spec, "shown.sa": "impl area(width: int, height: int) -> int:\n    return width * height\n"})
	if len(r.Diagnostics) == 0 || strings.Contains(r.Diagnostics[0].Note, "code runs") {
		t.Errorf("it is an impl that fails: %v", r.Diagnostics)
	}
}

func TestLemmasInCodeAreSentToAProof(t *testing.T) {
	t.Parallel()
	r := check(t, map[string]string{"a.sa": "lemma one(n: int):\n    ensure n == n\n    pass\n\nfn f(n: int) -> int:\n    one(n)\n    return n\n"})
	if len(r.Diagnostics) != 1 || !strings.Contains(r.Diagnostics[0].Message, "one is a lemma, which only a proof can call: write it in a block that begins with proof:") {
		t.Errorf("%v", r.Diagnostics)
	}
}

func TestDocHasTheTypesOfTheLanguage(t *testing.T) {
	t.Parallel()
	for word, want := range map[string]string{"Option": "type Option[T] = Some(value: T) | None", "Result": "type Result[T, E] = Ok(value: T) | Err(why: E)", "Sender": "pub type Channel[T]()"} {
		if r, err := Doc(word, ""); err != nil || len(r.Exports) == 0 || !strings.Contains(r.Exports[0].Text, want) {
			t.Errorf("%s: %v, %v", word, r, err)
		}
	}
}
