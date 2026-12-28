package toolchain

import (
	"slices"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/core"
)

// Nothing asks for the impl of a function of spec.sa that no code calls, nor whether what
// it reads is there, so a check says both of the functions that nothing uses.
func TestFunctionsThatNothingUses(t *testing.T) {
	t.Parallel()
	const spec = `
use deep

type Shape(n: int) implements Sized:
    fn size(self) -> int:
        return sum(x for x in [self.n, 1])

interface Sized:
    fn size(self) -> int

fn first(s: bytes, at: int) -> int:
    return s[at]

fn lookUp(xs: List[int], i: int) -> int:
    require 0 <= i < len(xs)
    return xs[i]

fn third(xs: List[int]) -> int:
    return lookUp(xs, 2)

fn guarded(xs: List[int], i: int) -> int:
    return xs[i] if 0 <= i < len(xs) else 0

fn both[T](a: List[T], b: List[T]) -> List[T]:
    return a + b

law bothKeep(xs: List[int]):
    ensure len(both(xs, xs)) == 2 * len(xs)

fn more(xs: List[int]) -> List[int]:
    return both(xs, [1])

fn copied(xs: List[int]) -> List[int]:
    return helper(xs, len(xs))

fn helper(xs: List[int], n: int) -> List[int]:
    decreases n
    return [] if n <= 0 else helper(xs, n - 1) + [xs[n - 1]]
`
	const deep = `
pub fn shown(xs: List[int]) -> List[int]:
    return hidden(xs) + [xs[0]]

fn hidden(xs: List[int]) -> List[int]:
    return xs + xs

fn alone(xs: List[int]) -> List[int]:
    return xs + [xs[0]]
`
	const code = `
impl copied(xs: List[int]) -> List[int]:
    mut out: List[int] = []
    for i, x in xs:
        invariant out == helper(xs, i)
        out.push(x)
    return out
proof bothKeep(xs: List[int]):
    pass
`
	r := check(t, map[string]string{"spec.sa": spec, "a.sa": code, "deep/spec.sa": deep})
	for _, d := range r.Diagnostics {
		t.Errorf("%s", d)
	}
	if want := []string{"both", "more", "deep.alone"}; !slices.Equal(r.Unmade, want) {
		t.Errorf("without an impl are %v, not %v", r.Unmade, want)
	}
	var outside []string
	for _, o := range r.Outside {
		outside = append(outside, OutsideText(o))
	}
	want := []string{"first reads outside of a list at spec.sa:12:13", "third reads outside of a list at spec.sa:19:12 in the call of lookUp", "deep.alone reads outside of a list at deep/spec.sa:9:20"}
	if !slices.EqualFunc(outside, want, strings.HasPrefix) {
		t.Errorf("outside are\n%s\nnot\n%s", strings.Join(outside, "\n"), strings.Join(want, "\n"))
	}
}

// A helper that nobody calls may be meant for promises, so one that cannot be code is accepted.
// A check says so, unless a proof uses it.
func TestHelpersThatAreNoCode(t *testing.T) {
	t.Parallel()
	const code = `type Box(word: string)

fn put(word: string) -> Box:
    return Box(word)

fn copied(word: string) -> Box:
    return Box(word.clone())

fn total(xs: List[int]) -> int:
    return sum(x for x in xs)

fn helped(xs: List[int]) -> int:
    return total(xs) + 1

lemma helpedByOne(x: int):
    ensure helped([x]) == x + 1
    pass
`
	r := check(t, map[string]string{"a.sa": code})
	if len(r.Diagnostics) > 0 {
		t.Fatal(r.Diagnostics)
	}
	if len(r.NotCode) != 1 || r.NotCode[0].Function != "put" || r.NotCode[0].Why.Pos.Line != 4 || !strings.Contains(r.NotCode[0].Why.Message, "word is borrowed") {
		t.Errorf("%+v", r.NotCode)
	}
}

// No impl can be shown to do what a spec says where that reads outside of a list, so the
// message is about the spec there, and only there.
func TestAnImplOfWhatReadsOutside(t *testing.T) {
	t.Parallel()
	const code = "impl first(s: bytes, at: int) -> int:\n    return s[at] if 0 <= at < len(s) else 1\n"
	for name, c := range map[string]struct {
		spec string
		says bool
	}{
		"outside":                     {"fn first(s: bytes, at: int) -> int:\n    return s[at]\n", true},
		"in range, but another value": {"fn first(s: bytes, at: int) -> int:\n    return s[at] if 0 <= at < len(s) else 0\n", false},
	} {
		t.Run(name, func(t *testing.T) {
			r := check(t, map[string]string{"spec.sa": c.spec, "a.sa": code})
			if len(r.Diagnostics) == 0 {
				t.Fatal("accepted")
			}
			says := slices.ContainsFunc(r.Diagnostics, func(d *core.Diagnostic) bool {
				return strings.Contains(d.Lacks, "s[at] reads place ") && strings.Contains(d.Lacks, "at spec.sa:2:13. No code can make up for that")
			})
			if says != c.says {
				t.Errorf("got %v with the note %q", r.Diagnostics[0], r.Diagnostics[0].Lacks)
			}
		})
	}
}

// A parameter with the name of a module stands ahead of it, in promises as in code, and
// whoever reads that something is missing has to know which of the two was asked.
func TestValuesAheadOfAModule(t *testing.T) {
	t.Parallel()
	const module = `
pub type Member(name: string)

pub type Value = Null | Object(members: List[Member])

pub fn put(members: List[Member], name: string, value: Value) -> List[Member]:
    return members + [Member(name)]
`
	const says = "value is a value here, which stands ahead of the module value, so give the value another name"
	for name, c := range map[string]struct{ text, code, says string }{
		"a call in a promise":           {"lemma l(xs: List[value.Member], value: value.Value):\n    ensure len(value.put(xs, \"x\", value)) == len(xs) + 1\n", "unknown-name", says},
		"a call of a list in a promise": {"lemma l(value: List[value.Member]):\n    ensure len(value.put(value, \"x\")) > 0\n", "unknown-name", says},
		"a case in a promise":           {"lemma l(value: value.Value):\n    require value == value.Null\n    ensure true\n", "type", says},
		"a case of a number":            {"lemma l(value: int):\n    require value == value.Null\n    ensure true\n", "type", says},
		"a call in code":                {"fn f(xs: List[value.Member], value: value.Value) -> int:\n    ensure true\n    mut n = 0\n    n = min(len(value.put(xs, \"x\", value)), 5)\n    return n\n", "unknown-name", says},
		"a case in code":                {"fn f(value: value.Value) -> bool:\n    ensure true\n    mut b = false\n    b = value == value.Null\n    return b\n", "type", says},
		"what the module lacks too":     {"lemma l(value: value.Value):\n    ensure value.isGone()\n", "private", "does not declare Value.isGone"},
	} {
		t.Run(name, func(t *testing.T) {
			refusedFor(t, map[string]string{"value/spec.sa": module, "a.sa": "use value\n\n" + c.text}, c.code, c.says)
		})
	}
}
