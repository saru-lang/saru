package toolchain

import (
	"maps"
	"slices"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/core"
)

// Each line that check proposes was tried, so with all of them the package passes.
//
// [spec: proving/lines-that-help]
func TestLinesThatCheckProposes(t *testing.T) {
	t.Parallel()
	for name, c := range map[string]struct {
		spec, code string
		lines      []string
	}{
		"how a loop ends": {"fn count(n: int) -> int:\n    require 0 <= n\n    ensure result >= 0\n",
			"impl count(n: int) -> int:\n    mut left = n\n    while left > 0:\n        left -= 1\n    return 0\n", []string{"decreases left"}},
		"how a recursion ends": {"fn f() -> int:\n    return 1\n",
			"lemma same(xs: List[int], n: int):\n    ensure n == n\n    if 0 < n:\n        same(xs, n - 1)\n", []string{"decreases n"}},
		"what a loop keeps to": {"fn ones(xs: List[int]) -> int:\n    return sum(1 for x in xs if x == 1)\n",
			"impl ones(xs: List[int]) -> int:\n    mut out = 0\n    for i, x in xs:\n        if x == 1:\n            out += 1\n    return out\n", []string{"invariant out == ones(xs[:i])"}},
		"what a helper asks for": {"fn first(xs: List[int]) -> int:\n    require len(xs) > 0\n    return xs[0]\n",
			"impl first(xs: List[int]) -> int:\n    return at(xs, 0)\n\nfn at(xs: List[int], n: int) -> int:\n    ensure result == xs[n]\n    mut out = 0\n    out = xs[n]\n    return out\n", []string{"require 0 <= n", "require n < len(xs)"}},
		"a proof": {"fn twice(n: int) -> int:\n    return n * 2\n\nlaw twiceIsMore(n: int):\n    require n >= 0\n    ensure twice(n) >= n\n",
			"fn other() -> int:\n    return 1\n", []string{"proof twiceIsMore(n: int):\n    pass"}},
		"several at once": {"fn ones(xs: List[int]) -> int:\n    return sum(1 for x in xs if x == 1)\n",
			"impl ones(xs: List[int]) -> int:\n    mut out = 0\n    for i, x in xs:\n        if x == 1:\n            out += 1\n    return out\n\nfn down(n: int) -> int:\n    mut left = n\n    while left > 0:\n        left -= 1\n    return left\n", []string{"invariant out == ones(xs[:i])", "decreases left"}},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			files := map[string]string{"spec.sa": c.spec, "a.sa": c.code}
			r := check(t, files)
			if r.OK || !r.Enough {
				t.Fatalf("passes %v, enough %v: %v", r.OK, r.Enough, r.Diagnostics)
			}
			var got []string
			var all []core.Edit
			for _, d := range r.Diagnostics {
				for _, e := range d.Edits {
					got, all = append(got, strings.TrimSpace(e.Text)), append(all, e)
				}
			}
			slices.Sort(got)
			slices.Sort(c.lines)
			if !slices.Equal(got, c.lines) {
				t.Errorf("%q, not %q", got, c.lines)
			}
			if r := check(t, edited(files, all)); !r.OK {
				t.Errorf("with the lines: %v", r.Diagnostics)
			}
		})
	}
}

func edited(files map[string]string, edits []core.Edit) map[string]string {
	out := maps.Clone(files)
	slices.SortStableFunc(edits, func(a, b core.Edit) int { return b.Line - a.Line })
	for _, e := range edits {
		lines := strings.Split(out[e.File], "\n")
		out[e.File] = strings.Join(slices.Insert(lines, min(e.Line-1, len(lines)), e.Text), "\n")
	}
	return out
}

// Where nothing helps, or the code is wrong, no line is proposed.
func TestNoLineForWhatIsWrong(t *testing.T) {
	t.Parallel()
	for _, files := range []map[string]string{
		{"spec.sa": "fn more(n: int) -> int:\n    require 0 <= n <= 9\n    ensure result > n\n", "a.sa": "impl more(n: int) -> int:\n    return n\n"},
		{"spec.sa": "fn half(n: int) -> int:\n    require 0 <= n <= 100\n    ensure 0 <= result <= n\n\nlaw halfOfTen():\n    ensure half(10) == 5\n", "a.sa": "impl half(n: int) -> int:\n    return n // 2\n"},
	} {
		r := check(t, files)
		if r.OK || r.Enough {
			t.Errorf("%v", r.Diagnostics)
		}
		for _, d := range r.Diagnostics {
			if len(d.Edits) > 0 {
				t.Errorf("%v: %v", d, d.Edits)
			}
		}
	}
}

// What has no code or no proof yet says how it begins.
func TestHowWhatIsMissingBegins(t *testing.T) {
	t.Parallel()
	const spec = `type Queue(items: List[int]):
    fn push(mut self, x: int):
        ensure self.items == old(self).items + [x]

fn largest[T: Ordered](
    xs: List[T], first: T
) -> T:
    require len(xs) > 0
    ensure result in xs
`
	want := []string{
		"impl Queue:\n    impl push(mut self, x: int):",
		"impl largest[T: Ordered](\n    xs: List[T], first: T\n) -> T:",
	}
	var got []string
	for _, d := range check(t, map[string]string{"spec.sa": spec, "a.sa": "fn one() -> int:\n    return 1\n"}).Diagnostics {
		got = append(got, d.Write)
	}
	if !slices.Equal(got, want) {
		t.Errorf("%q, not %q", got, want)
	}
}

// A bare case Ok stands beside patterns within Err.
func TestBareOkBesidePatterns(t *testing.T) {
	t.Parallel()
	const code = "type Why = Bad(text: bytes) | Other\n\nfn code(r: Result[Void, Why]) -> int:\n    match r:\n        case OK:\n            return 0\n        case Err(Bad(_)):\n            return 1\n        case Err(_):\n            return 2\n"
	accepted(t, map[string]string{"a.sa": strings.Replace(code, "OK", "Ok", 1)})
	refusedFor(t, map[string]string{"a.sa": strings.Replace(code, "OK", "Ok(x)", 1)}, "type", "write case Ok")
}
