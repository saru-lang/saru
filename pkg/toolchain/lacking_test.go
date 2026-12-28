package toolchain

import (
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/core"
)

const (
	noCode  = "No code can make up for that"
	noSteps = "Code that takes these steps cannot make up for that"
	owners  = "That is for the person who owns the spec to decide"
)

// lacks gives the messages of a check that name what a spec lacks.
func lacks(r *Result) (out []*core.Diagnostic) {
	for _, d := range r.Diagnostics {
		if d.Lacks != "" {
			out = append(out, d)
		}
	}
	return out
}

// Where a function of a spec allows an input for which what it says goes wrong, the first message
// shows that input and the require that is missing, and the package passes with this one.
//
// [spec: proving/lacks-a-require]
func TestSpecsThatLackARequire(t *testing.T) {
	t.Parallel()
	const clock = "type Clock(year: int, month: int) implements Clone:\n    invariant 1 <= self.month <= 12\n\n"
	for name, c := range map[string]struct {
		spec, code string
		says       []string
		require    string // or "" where none is known
	}{
		"a sum in the spec that runs": {"fn weekday(year: int) -> int:\n    return (year + year // 4) % 7\n",
			"fn main(args: List[bytes]) -> int:\n    return weekday(3)\n",
			[]string{"weekday at spec.sa:1 allows year = ", "year + year // 4 is ", "which no int of code can be, at spec.sa:2:18", noSteps}, "-1_000_000_000 <= year <= 1_000_000_000"},
		"a sum in an impl": {"fn both(a: int, b: int) -> int:\n    require 0 <= a and 0 <= b <= 50\n    return a + b\n",
			"impl both(a: int, b: int) -> int:\n    return a + b\n",
			[]string{"both at spec.sa:1 allows ", "a + b is ", noCode}, "a <= 1_000_000_000"},
		"a sum that a promise judges": {"fn both(a: int) -> int:\n    ensure result == a + 7\n",
			"impl both(a: int) -> int:\n    return a + 7\n",
			[]string{"a + 7 is ", "at spec.sa:2:24", noCode}, "a <= 1_000_000_000"},
		"a sum in a call of itself": {"fn count(n: int, most: int) -> int:\n    decreases most - n\n    if n > most:\n        return 0\n    return count(n + 1, most)\n",
			"impl count(n: int, most: int) -> int:\n    decreases most - n\n    return 0 if n > most else count(n + 1, most)\n",
			[]string{"n + 1 is 9223372036854775808"}, "most <= 1_000_000_000"},
		"a place": {"fn at(xs: List[int], i: int) -> int:\n    return 0 if i >= len(xs) else xs[i]\n",
			"impl at(xs: List[int], i: int) -> int:\n    return 0 if i >= len(xs) else xs[i]\n",
			[]string{"i = -1, and then xs[i] reads place -1 of a list of length 0, at spec.sa:2:37", noCode}, "0 <= i"},
		"each of many places": {"fn arePositive(xs: List[int], at: List[int]) -> bool:\n    return all(xs[i] > 0 for i in at)\n",
			"impl arePositive(xs: List[int], at: List[int]) -> bool:\n    return all(xs[i] > 0 for i in at)\n",
			[]string{"reads place 0 of a list of length 0", noCode}, "all(0 <= i < len(xs) for i in at)"},
		"a place that is set": {"fn put(mut xs: List[int], i: int, x: int):\n    ensure xs == set(old(xs), i, x)\n",
			"impl put(mut xs: List[int], i: int, x: int):\n    xs[i] = x\n",
			[]string{"put at spec.sa:1 allows ", "set(old(xs), i, x) sets place ", noCode}, "0 <= i < len(xs)"},
		"a slice": {"fn part(xs: bytes, i: int, j: int) -> bytes:\n    return xs[i:j]\n",
			"impl part(xs: bytes, i: int, j: int) -> bytes:\n    return xs[i:j].clone()\n",
			[]string{"xs[i:j] goes from ", noSteps}, "0 <= i <= j <= len(xs)"},
		"a divisor": {"fn share(a: int, b: int) -> int:\n    return a // b\n",
			"impl share(a: int, b: int) -> int:\n    return a // b\n",
			[]string{"share at spec.sa:1 allows a = ", "a // b divides by ", "at spec.sa:2:14", noCode}, "0 < b"},
		"a divisor in one case": {"fn share(a: Option[int], b: int) -> int:\n    match a:\n        case Some(n): return n // b\n        case None: return b\n",
			"impl share(a: Option[int], b: int) -> int:\n    return a.value // b if a is Some else b\n",
			[]string{"divides by "}, "a is Some implies 0 < b"},
		"numbers of one case": {"type Shape = Dot | Box(w: int, h: int)\n\nfn area(s: Shape) -> int:\n    match s:\n        case Dot: return 0\n        case Box(w, h): return w * h\n",
			"impl area(s: Shape) -> int:\n    match s:\n        case Dot: return 0\n        case Box(w, h): return w * h\n",
			[]string{"w * h is ", noCode}, "s is Box implies -1_000_000_000 <= s.w <= 1_000_000_000 and -1_000_000_000 <= s.h <= 1_000_000_000"},
		"places in a list made with for": {"fn sums(xs: List[int], ys: List[int]) -> List[int]:\n    require all(-9 <= x <= 9 for x in xs) and all(-9 <= y <= 9 for y in ys)\n    return [xs[i] + ys[i] for i in range(len(xs))]\n",
			"impl sums(xs: List[int], ys: List[int]) -> List[int]:\n    return [xs[i] + ys[i] for i in range(len(xs))]\n",
			[]string{"reads place 0 of a list of length 0, at spec.sa:3:23", noCode, "It takes a require that limits xs and ys"}, ""},
		"a call": {"fn weeks(year: int) -> int:\n    require 0 <= year <= 9999\n    return year * 52\n\nfn twice(year: int) -> int:\n    return weeks(year) + weeks(year - 1)\n",
			"fn main(args: List[bytes]) -> int:\n    return twice(3) % 7\n",
			[]string{"twice at spec.sa:5 allows ", "which weeks requires", noSteps}, "1 <= year <= 9999"},
		"a call of what only judges its answer": {"fn half(n: int) -> int:\n    require n > 0\n    ensure 0 <= result < n\n\nfn quarter(n: int) -> int:\n    return half(n)\n",
			"impl half(n: int) -> int:\n    return n // 2\n\nimpl quarter(n: int) -> int:\n    return half(n)\n",
			[]string{"half(n) does not meet 0 < n, which half requires", noCode}, "0 < n"},
		"an invariant": {clock + "fn inMonth(clock: Clock, month: int) -> Clock:\n    return clock.with(month = month)\n",
			"impl inMonth(clock: Clock, month: int) -> Clock:\n    return clock.clone().with(month = month)\n",
			[]string{"breaks the invariant 1 <= self.month of Clock", noCode}, "1 <= month <= 12"},
		"a field, by what the library requires": {"use std::time\n\ntype Clock(year: int, month: int) implements Clone:\n    invariant 1 <= self.year <= 9999\n\nfn weekday(clock: Clock) -> int:\n    day = time.Date(clock.year, clock.month, 1)\n    return day.weekday()\n",
			"fn main(args: List[bytes]) -> int:\n    return weekday(Clock(2000, 2))\n",
			[]string{"day.weekday() does not meet ", "self.month, which time.Date.weekday requires", ", or the same as an invariant of Clock"}, "1 <= clock.month <= 12"},
		"a field that a helper passes on": {"type Clock(year: int, month: int, day: int) implements Clone\n\nfn length(clock: Clock) -> int:\n    return monthLength(dated(clock).month)\n\nfn dated(clock: Clock) -> Clock:\n    return clock if clock.day > 0 else clock.with(month = 1)\n\nfn monthLength(month: int) -> int:\n    require 1 <= month <= 12\n    return 28 if month == 2 else 31\n",
			"impl length(clock: Clock) -> int:\n    return monthLength(dated(clock).month)\n\nimpl dated(clock: Clock) -> Clock:\n    return clock.clone() if clock.day > 0 else clock.clone().with(month = 1)\n",
			[]string{"monthLength(dated(clock).month) does not meet ", "or the same as an invariant of Clock"}, "1 <= clock.month <= 12"},
		"a number beside a function that is given": {"fn at(size: int, n: int, most: int, nameOf: fn(int) -> string) -> int:\n    decreases most - n\n    if n > most:\n        return 0\n    name = nameOf(n)\n    if size == name.countBytes():\n        return n\n    return at(size, n + 1, most, nameOf)\n",
			"fn main(args: List[bytes]) -> int:\n    return at(3, 0, 6, fn(k) = \"abc\") % 5\n",
			[]string{"n + 1 is 9223372036854775808"}, "most <= 1_000_000_000"},
		"two parameters of a value with an invariant": {"type Clock(year: int, month: int, day: int, yearDay: int, hour: int, minute: int, second: int, isLate: bool) implements Clone:\n    invariant 0 <= self.year <= 9999 and 1 <= self.month <= 12\n    invariant 0 <= self.day <= 366 and 0 <= self.yearDay <= 366\n\nfn inMonth(clock: Clock, month: int, day: int) -> Clock:\n    decreases 12 - month\n    if month >= 12 or day <= 30:\n        return clock.with(month = month, day = day)\n    return inMonth(clock, month + 1, day - 30)\n",
			"fn main(args: List[bytes]) -> int:\n    clock = inMonth(Clock(2000, 1, 1, 1, 1, 1, 1, true), 1, 1)\n    return clock.month\n",
			[]string{"breaks the invariant ", noCode}, "1 <= month <= 12 and 0 <= day <= 366"},
		"a function that grows": {"fn power(n: int) -> int:\n    decreases n\n    if n <= 0:\n        return 1\n    return 2 * power(n - 1)\n",
			"impl power(n: int) -> int:\n    decreases n\n    return 1 if n <= 0 else 2 * power(n - 1)\n",
			[]string{"power at spec.sa:1 allows n = ", "2 * power(n - 1) is ", noCode}, "n <= 62"},
		"a list of any numbers": {"fn total(xs: List[int]) -> int:\n    return sum(x for x in xs)\n",
			"impl total(xs: List[int]) -> int:\n    mut out = 0\n    for i, x in xs:\n        invariant out == sum(x for x in xs[:i])\n        out += x\n    return out\n",
			[]string{"its answer is ", noCode, "It takes a require that limits xs"}, ""},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			file := "a.sa"
			if strings.HasPrefix(c.code, "fn main") {
				file = "main.sa"
			}
			r := check(t, map[string]string{"spec.sa": c.spec, file: c.code})
			found := lacks(r)
			if len(found) != 1 || r.Diagnostics[0] != found[0] {
				t.Fatalf("%d messages say it, and the first one is %v", len(found), r.Diagnostics)
			}
			d := found[0]
			says := append(c.says, owners)
			if c.require != "" {
				says = append(says, "`require "+c.require+"` would do")
			}
			for _, s := range says {
				if !strings.Contains(d.Lacks, s) {
					t.Errorf("%q is not in %q", s, d.Lacks)
				}
			}
			for _, d := range r.Diagnostics {
				if d.Counterexample != "" {
					t.Errorf("the code is blamed too: %s", d.Counterexample)
				}
			}
			if c.require == "" {
				return
			}
			var lines []string
			for line := range strings.Lines(c.spec) {
				lines = append(lines, line)
				if strings.HasPrefix(line, "fn "+strings.Fields(d.Lacks)[0]+"(") {
					lines = append(lines, "    require "+c.require+"\n")
				}
			}
			for _, d := range lacks(check(t, map[string]string{"spec.sa": strings.Join(lines, ""), file: c.code})) {
				t.Errorf("with the require it still says %s", d.Lacks)
			}
		})
	}
}

// Where a function is limited enough, or has a right answer that the code gets to in a wrong way,
// the code is to be repaired, and nothing is said of the spec.
func TestCodeAtFaultIsNoLackOfARequire(t *testing.T) {
	t.Parallel()
	for name, c := range map[string]struct {
		spec, code string
		wrong      bool // whether an input shows it
	}{
		"too large on the way": {"fn mean(a: int, b: int) -> int:\n    require 0 <= a <= 1000 and 0 <= b <= 1000\n    return (a + b) // 2\n",
			"impl mean(a: int, b: int) -> int:\n    return (a + b) * 50_000_000_000_000_000 // 100_000_000_000_000_000\n", true},
		"a difference that the spec has not": {"fn least(a: int, b: int) -> int:\n    return min(a, b)\n",
			"impl least(a: int, b: int) -> int:\n    return a if a - b < 0 else b\n", true},
		"a place that the spec looks at first": {"fn first(xs: List[int]) -> int:\n    return xs[0] if len(xs) > 0 else 0\n",
			"impl first(xs: List[int]) -> int:\n    return xs[0]\n", true},
		"a divisor that the spec looks at first": {"fn share(a: int, b: int) -> int:\n    return a // b if b > 0 else 0\n",
			"impl share(a: int, b: int) -> int:\n    return a // b\n", true},
		"a call that the spec does not make": {"fn weeks(year: int) -> int:\n    require 0 <= year <= 9999\n    return year * 52\n\nfn known(year: int) -> int:\n    return weeks(year) if 0 <= year <= 9999 else 0\n",
			"impl weeks(year: int) -> int:\n    return year * 52\n\nimpl known(year: int) -> int:\n    return weeks(year)\n", false},
		"another answer": {"fn next(n: int) -> int:\n    require 0 <= n <= 1000\n    return n + 1\n",
			"impl next(n: int) -> int:\n    return n + 2\n", true},
		"a step of the proof": {"fn total(xs: List[int]) -> int:\n    require len(xs) <= 1000 and all(0 <= x <= 1000 for x in xs)\n    return sum(x for x in xs)\n",
			"impl total(xs: List[int]) -> int:\n    mut out = 0\n    for i in range(len(xs)):\n        out += xs[len(xs) - 1 - i]\n    return out\n", false},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			r := check(t, map[string]string{"spec.sa": c.spec, "a.sa": c.code})
			if len(r.Diagnostics) == 0 {
				t.Fatal("accepted")
			}
			for _, d := range lacks(r) {
				t.Errorf("the spec is blamed: %s", d.Lacks)
			}
			if c.wrong && r.Diagnostics[0].Counterexample == "" {
				t.Errorf("no input shows what is wrong: %v", r.Diagnostics[0])
			}
		})
	}
}

// An input that goes wrong by the code alone is shown beside what the spec lacks.
func TestCodeAtFaultBesideALack(t *testing.T) {
	t.Parallel()
	r := check(t, map[string]string{
		"spec.sa": "fn share(a: int, b: int) -> int:\n    return a // b\n",
		"a.sa":    "impl share(a: int, b: int) -> int:\n    assert b != 3\n    return a // b + 1\n",
	})
	if len(lacks(r)) != 1 {
		t.Errorf("%v", r.Diagnostics)
	}
	shown := false
	for _, d := range r.Diagnostics {
		shown = shown || strings.Contains(d.Counterexample, "but the spec says")
	}
	if !shown {
		t.Error("nothing shows that the code is wrong too")
	}
}
