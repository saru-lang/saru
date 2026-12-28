package toolchain

import (
	"strings"
	"testing"
)

// A claim that fails without them uses lemmas that no step calls.
func TestLemmasAreFound(t *testing.T) {
	t.Parallel()
	for name, code := range map[string]string{
		"twice": `
lemma joined(a: List[int], b: List[int]):
    ensure total(a + b) == total(a) + total(b)
    decreases len(a)
    if len(a) > 0:
        assert (a + b)[1:] == a[1:] + b
        joined(a[1:], b)

lemma three(a: List[int], b: List[int], c: List[int]):
    ensure total(a + b + c) == total(a) + total(b) + total(c)
    pass
`,
		"with what it requires": `
lemma grows(n: int, k: int):
    require 0 <= n <= k
    ensure power(n) <= power(k)
    decreases k
    pass

lemma below(n: int, k: int):
    require 0 <= n < k and power(k) < 100
    ensure power(n + 1) < 100
    pass
`,
		"inside an induction": `
lemma joined(a: List[int], b: List[int]):
    ensure total(a + b) == total(a) + total(b)
    decreases len(a)
    if len(a) > 0:
        assert (a + b)[1:] == a[1:] + b
        joined(a[1:], b)

fn doubled(n: int, xs: List[int]) -> List[int]:
    decreases n
    return [] if n <= 0 else doubled(n - 1, xs) + (xs + xs)

lemma sums(n: int, xs: List[int]):
    require total(xs) >= 0
    ensure total(doubled(n, xs)) >= 0
    decreases n
    pass
`,
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			files := map[string]string{"spec.sa": counting, "a.sa": code}
			for _, d := range check(t, files).Diagnostics {
				t.Errorf("%s\n goal %s\n facts %s", d, d.Goal, strings.Join(d.Facts, "\n  "))
			}
			if again := check(t, files); again.Reused != again.Proved {
				t.Errorf("another check proves %d claims anew", again.Proved-again.Reused)
			}
		})
	}
}

// What a lemma says of its types when it calls another holds for each type that it is
// used with, and not for the first alone.
func TestLemmaForSeveralTypesCallsAnother(t *testing.T) {
	t.Parallel()
	r := check(t, map[string]string{
		"spec.sa": "fn run(n: int) -> int:\n    return n\n\nlaw twice(n: int):\n    ensure run(n) == n\n",
		"a.sa": `
lemma inner[T](x: T):
    ensure x == x
    pass

lemma outer[T](x: T):
    ensure x == x
    inner[T](x)

proof twice(n: int):
    outer(1)
    outer([2])
`})
	for _, d := range r.Diagnostics {
		t.Error(d)
	}
}

// Each of these is false, and its lemmas prove each other if the order of them is
// not kept. All of them say of a def what it takes an induction to refute.
func TestLemmasThatWouldProveEachOther(t *testing.T) {
	t.Parallel()
	for name, code := range circles {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			files := map[string]string{"spec.sa": counting, "a.sa": code}
			// Another check finds the proofs of the first one.
			for range 2 {
				r := check(t, files)
				if len(r.Diagnostics) == 0 {
					t.Fatal("it was proved")
				}
				for _, d := range r.Diagnostics {
					if d.Code != "unproved" {
						t.Errorf("another reason than the lemmas: %s", d)
					}
				}
			}
		})
	}
}

// Which lemma comes first does not follow from the names of files, but from which functions
// call which: what is said of one that others call helps wherever these come up.
func TestLemmasAreFoundInOtherFiles(t *testing.T) {
	t.Parallel()
	const spec = counting + "\nfn whole(n: int) -> int:\n    return down(n) + down(n)\n"
	const nothing = "lemma downIsNothing(n: int):\n    ensure down(n) == 0\n    decreases n\n    pass\n"
	const whole = "lemma wholeIsNothing(n: int):\n    ensure whole(n) == 0\n    pass\n"
	for name, files := range map[string]map[string]string{
		"a lemma":              {"spec.sa": spec, "a.sa": whole, "b.sa": nothing},
		"below in the file":    {"spec.sa": spec, "a.sa": whole + "\n" + nothing},
		"the proof of a law":   {"spec.sa": spec + "\nlaw wholeIsNone(n: int):\n    ensure whole(n) == 0\n", "a.sa": "proof wholeIsNone(n: int):\n    pass\n", "b.sa": nothing},
		"by the name of files": {"spec.sa": spec, "b.sa": whole, "a.sa": nothing},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			for _, d := range check(t, files).Diagnostics {
				t.Error(d)
			}
		})
	}
}

// All of these say what is false, of functions of which one calls the other, so each lemma
// would come first by one rule or another. No two of them may prove each other.
func TestLemmasOfSeveralFilesDoNotProveEachOther(t *testing.T) {
	t.Parallel()
	const spec = counting + "\nfn over(n: int) -> int:\n    return down(n)\n"
	low, high := says("low", "%s"), strings.ReplaceAll(says("high", "%s"), "down(n)", "over(n)")
	with := func(lemma, body string) string { return strings.Replace(lemma, "%s", body, 1) }
	const law = "\nlaw one(n: int):\n    ensure over(n) == 1\n"
	for name, files := range map[string]map[string]string{
		"apart":                     {"a.sa": with(high, "pass"), "b.sa": with(low, "pass")},
		"the other way round":       {"b.sa": with(high, "pass"), "a.sa": with(low, "pass")},
		"the lower calls":           {"a.sa": with(high, "pass"), "b.sa": with(low, "high(n)")},
		"the higher calls":          {"a.sa": with(high, "low(n)"), "b.sa": with(low, "pass")},
		"the lower speaks of both":  {"a.sa": with(high, "pass"), "b.sa": with(low, "assert over(n) == down(n)")},
		"both speak of both":        {"a.sa": with(high, "assert down(n) == over(n)"), "b.sa": with(low, "assert over(n) == down(n)")},
		"through a law":             {"spec.sa": spec + law, "a.sa": "proof one(n: int):\n    pass\n", "b.sa": with(low, "one(n)")},
		"through a law for all":     {"spec.sa": spec + strings.Replace(law, "(n: int):", "(n: int) for over:", 1), "a.sa": "proof one(n: int):\n    pass\n", "b.sa": with(low, "pass")},
		"through a generic lemma":   {"a.sa": "lemma every[T](x: T, n: int):\n    ensure over(n) == 1\n    pass\n", "b.sa": with(low, "every(1, n)")},
		"through one for two types": {"a.sa": "lemma every[T](x: T, n: int):\n    ensure over(n) == 1\n    low(n)\n", "b.sa": with(low, "every([1], n)\n    every(1, n)")},
		"through another module": {
			"stock/spec.sa": "pub opaque fn left(n: int) -> int:\n    decreases n\n    return 0 if n <= 0 else left(n - 1)\n\npub law oneIsLeft(n: int):\n    ensure left(n) == 1\n",
			"stock/a.sa":    "proof oneIsLeft(n: int):\n    pass\n\nlemma below(n: int):\n    ensure left(n) == 1\n    pass\n",
			"spec.sa":       "use stock\n\npub law isOne(n: int):\n    ensure stock.left(n) == 1\n", "a.sa": "proof isOne(n: int):\n    pass\n",
		},
	} {
		if files["spec.sa"] == "" {
			files["spec.sa"] = spec
		}
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			for range 2 {
				r := check(t, files)
				if len(r.Diagnostics) == 0 {
					t.Fatal("it was proved")
				}
				for _, d := range r.Diagnostics {
					if d.Code != "unproved" && d.Code != "termination" {
						t.Errorf("another reason than the lemmas: %s", d)
					}
				}
			}
		})
	}
}

// says gives a lemma that is false for each n.
func says(name, body string) string {
	return "\nlemma " + name + "(n: int):\n    ensure down(n) == 1\n    " + body + "\n"
}

var circles = map[string]string{
	"one":                      says("a", "pass"),
	"two":                      says("a", "pass") + says("b", "pass"),
	"three":                    says("a", "pass") + says("b", "pass") + says("c", "pass"),
	"a call of a later one":    says("a", "b(n)") + says("b", "pass"),
	"a call of the first":      says("a", "pass") + says("b", "a(n)"),
	"a call of the last":       says("a", "c(n)") + says("b", "pass") + says("c", "pass"),
	"an induction":             says("a", "decreases n\n    pass") + says("b", "pass"),
	"two inductions":           says("a", "decreases n\n    pass") + says("b", "decreases n\n    pass"),
	"an induction with a call": says("a", "decreases n\n    b(n)") + says("b", "decreases n\n    pass"),
	"two that call each other": says("a", "decreases n\n    if n > 0:\n        b(n - 1)") +
		says("b", "decreases n\n    if n > 0:\n        a(n - 1)") + says("c", "pass"),
	// b comes first by itself, and only that it calls a puts it behind a.
	"a call for one type": says("b", "a(1, n)") + "\nlemma a[T](x: T, n: int):\n    ensure down(n) == 1\n    pass\n",
	// a calls b on paper only, and b calls a.
	"a call that is never made": says("a", "decreases 0, 0\n    if n != n:\n        b(n)") + says("b", "decreases 0, 1\n    a(n)"),
}

// What a law for a function says is known to every proof but those that it rests
// on, and so is what is promised of a function without a body.
func TestPromisesDoNotProveThemselves(t *testing.T) {
	t.Parallel()
	for name, files := range map[string]map[string]string{
		"a law": {
			"spec.sa": counting + "\nlaw one(n: int) for down:\n    ensure down(n) == 1\n",
			"a.sa":    says("a", "pass") + "\nproof one(n: int):\n    pass\n",
		},
		"no body": {
			"spec.sa": counting + "\nfn some(n: int) -> r: int:\n    require 0 <= n <= 100\n    ensure down(n) == 1\n\nfn uses(n: int) -> r: int:\n    require 0 <= n <= 100\n    ensure r == some(n)\n",
			"a.sa":    "\nlemma a(n: int):\n    require 0 <= n <= 100\n    ensure down(n) == 1 or some(n) == some(n) + 1\n    pass\n\nimpl some(n: int) -> int:\n    return 0\n\nimpl uses(n: int) -> int:\n    return some(n)\n",
		},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			r := check(t, files)
			if len(r.Diagnostics) == 0 {
				t.Fatal("it was proved")
			}
			for _, d := range r.Diagnostics {
				if d.Code != "unproved" {
					t.Errorf("another reason than the promise: %s", d)
				}
			}
		})
	}
}

// The proof of what an interface asks for cannot rest on a lemma that takes it from
// the interface.
func TestLawsOfInterfacesDoNotProveThemselves(t *testing.T) {
	t.Parallel()
	const spec = counting + `
interface Odd:
    fn val(self) -> int

    law one(self):
        ensure down(self.val()) == 1

type A(n: int) implements Odd:
    fn val(self) -> int:
        return self.n
`
	const impl = `
impl A:
    impl val(self) -> int:
        return self.n

    proof one(self):
        pass
`
	for name, lemmas := range map[string]string{
		"by its name":  "lemma a(x: A):\n    ensure down(x.val()) == 1\n    x.one()\n",
		"for a number": "lemma a(n: int):\n    ensure down(n) == 1\n    A(n).one()\n",
		"for any type": "lemma every[T: Odd](x: T):\n    ensure down(x.val()) == 1\n    x.one()\n\nlemma a(x: A):\n    ensure down(x.val()) == 1\n    every(x)\n",
		"as a value":   "lemma every(x: Odd):\n    ensure down(x.val()) == 1\n    x.one()\n\nlemma a(x: A):\n    ensure down(x.val()) == 1\n    every(x)\n",
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			r := check(t, map[string]string{"spec.sa": spec, "a.sa": lemmas + impl})
			if len(r.Diagnostics) == 0 {
				t.Fatal("it was proved")
			}
			for _, d := range r.Diagnostics {
				if d.Code != "unproved" {
					t.Errorf("another reason than the law: %s", d)
				}
			}
		})
	}
}

// A proof that was kept rests on lemmas that may come later after an edit.
func TestKeptProofsKeepToTheOrder(t *testing.T) {
	t.Setenv("SARU_CACHE", t.TempDir())
	const (
		first  = "\nlemma first(n: int):\n    require n >= 0\n    ensure down(n) == 0\n    decreases n\n    if n > 0:\n        first(n - 1)\n"
		second = "\nlemma second(n: int):\n    require n >= 0\n    ensure down(n) == 0\n    %s\n"
	)
	// Another lemma may always be used, so that the proof is looked at again.
	const other = "\nlemma other(n: int):\n    ensure power(n) >= 1\n    decreases n\n    pass\n"
	put := func(a, b string) map[string]string {
		return map[string]string{"spec.sa": counting, "a.sa": other + a + b}
	}
	if r := check(t, put(first, strings.Replace(second, "%s", "pass", 1))); len(r.Diagnostics) > 0 {
		t.Fatal(r.Diagnostics)
	}
	// Now the first one calls the second, whose proof was kept with the first.
	calls := "\nlemma first(n: int):\n    require n >= 0\n    ensure down(n) == 0\n    second(n)\n"
	r := check(t, put(calls, strings.Replace(second, "%s", "pass", 1)))
	if len(r.Diagnostics) != 1 || r.Diagnostics[0].Function != "second" {
		t.Errorf("the two prove each other: %v", r.Diagnostics)
	}
	// And here they stand the other way round.
	r = check(t, put(strings.Replace(second, "%s", "pass", 1), "\nlemma first(n: int):\n    require n >= 0\n    ensure down(n) == 0\n    pass\n"))
	if len(r.Diagnostics) == 0 {
		t.Error("the two prove each other")
	}
}

// A law that a module offers is known where the module is used, and not the other way round.
//
// [spec: proving/laws-of-other-modules]
func TestLawsOfOtherModules(t *testing.T) {
	t.Parallel()
	const down = "pub opaque fn down(n: int) -> int:\n    decreases n\n    if n <= 0:\n        return 0\n    return down(n - 1)\n\n"
	const nothing = "law downIsNothing(n: int):\n    ensure down(n) == 0\n"
	const shown = "proof downIsNothing(n: int):\n    decreases n\n    if n > 0:\n        downIsNothing(n - 1)\n"
	const uses = "use stock\n\npub law noneIsLeft(n: int):\n    ensure stock.down(n) == 0\n"
	const pass = "proof noneIsLeft(n: int):\n    pass\n"
	for name, c := range map[string]struct {
		files map[string]string
		fails string // the file of the claim that stays open
	}{
		"a law for others":         {map[string]string{"stock/spec.sa": down + "pub " + nothing, "stock/a.sa": shown, "spec.sa": uses, "a.sa": pass}, ""},
		"a law of its own":         {map[string]string{"stock/spec.sa": down + nothing, "stock/a.sa": shown, "spec.sa": uses, "a.sa": pass}, "a.sa"},
		"a law of whoever uses it": {map[string]string{"stock/spec.sa": down + "pub " + nothing, "stock/a.sa": "proof downIsNothing(n: int):\n    pass\n", "spec.sa": uses, "a.sa": pass}, "stock/a.sa"},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			ds := check(t, c.files).Diagnostics
			if c.fails == "" && len(ds) > 0 || c.fails != "" && (len(ds) != 1 || ds[0].Pos.File != c.fails) {
				t.Errorf("%v, not one in %q", ds, c.fails)
			}
		})
	}
}

// The laws for a function of a built-in type are known without a call or a use line, so a plain
// program that reads a file can promise that it connects to nothing.
func TestLawsForBuiltInFunctions(t *testing.T) {
	t.Parallel()
	for name, files := range map[string]map[string]string{
		"text": {"a.sa": `lemma noBlankAhead(data: bytes):
    require data.trim(" ") != ""
    ensure data.trim(" ")[0] != ' '
    pass
`},
		"files": {"spec.sa": `use std::errors

fn sizeOf(paths: List[bytes]) -> Result[int, errors.Problem]:
    ensure effects.connectCount() == 0 and effects.sent() == [] and effects.programs() == []
`, "a.sa": `use std::errors
use std::fs

impl sizeOf(paths: List[bytes]) -> Result[int, errors.Problem]:
    mut most = 0
    for path in paths:
        invariant effects.areFileAccesses()
        data = try fs.read(path)
        most = max(most, len(data))
    return Ok(most)
`},
		"one file": {"spec.sa": `use std::errors

fn load(path: bytes) -> Result[bytes, errors.Problem]:
    ensure result is Err or effects.hasOnlyRead(path, result.value)
`, "a.sa": `use std::errors
use std::fs

impl load(path: bytes) -> Result[bytes, errors.Problem]:
    return fs.read(path)
`},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			if r := check(t, files); len(r.Diagnostics) > 0 {
				t.Error(r.Diagnostics)
			}
		})
	}
}
