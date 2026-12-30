package toolchain

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/verify"
)

// What somebody finds plain passes without a step and without a search: elements in lists that are
// cut and put together again, numbers that are taken apart into places, claims for a few numbers.
//
// [spec: proving/steps-that-help]
func TestPlainClaimsPassByRule(t *testing.T) {
	t.Parallel()
	files, err := filepath.Glob("testdata/by_rule/*.sa")
	if err != nil || len(files) == 0 {
		t.Fatal(files, err)
	}
	for _, file := range files {
		t.Run(filepath.Base(file), func(t *testing.T) {
			t.Parallel()
			r := check(t, map[string]string{"a.sa": ruleFile(t, filepath.Base(file))})
			if !r.OK {
				t.Error(r.Diagnostics)
			}
			for _, c := range r.Searched {
				if verify.IsWritten(c.Function) {
					t.Errorf("searched for %v", c)
				}
			}
		})
	}
}

func ruleFile(t *testing.T, name string) string {
	t.Helper()
	text, err := os.ReadFile(filepath.Join("testdata/by_rule", name))
	if err != nil {
		t.Fatal(err)
	}
	return string(text)
}

// One condition less, or a number that is one off, and the same claim is wrong and stays so.
func TestPlainClaimsThatAreWrong(t *testing.T) {
	t.Parallel()
	for _, c := range []struct{ file, of, was, now string }{
		{"cuts.sa", "shorterPlain", " and x != xs[at]", ""},
		{"cuts.sa", "longerBack", " and x != new", ""},
		{"cuts.sa", "longerAfterCut", "+ xs[at:]\n    pass", "+ xs[at + 1:]\n    pass"},
		{"cuts.sa", "rowsLongerBack", "    require row.name != name\n", ""},
		{"cuts.sa", "rowsShorter", "    require rows[k].name != name\n", ""},
		{"cuts.sa", "allShorterBack", "    require rows[k].name != name\n", ""},
		{"cuts.sa", "allLonger", "    require row.name != name\n", ""},
		{"cuts.sa", "replacedStays", "    require rows[k].name != name\n", ""},
		{"cuts.sa", "replacedAll", "    require row.name != name\n", ""},
		{"cuts.sa", "replacedSum", "    require row.isOpen == rows[k].isOpen\n", ""},
		{"cuts.sa", "sumShorter", "rows[k + 1:]) + (1 if", "rows[k + 1:]) - (1 if"},
		{"numbers.sa", "sameDay", "0 <= b < 1440", "0 <= b <= 1440"},
		{"numbers.sa", "places", "0 <= k < 64", "0 <= k <= 64"},
		{"numbers.sa", "placesSame", "0 <= j < 64", "-1 <= j < 64"},
		{"numbers.sa", "restNamed", "0 <= a < 60", "0 <= a"},
		{"numbers.sa", "tensAt", "len(s) <= 9", "len(s) <= 10"},
		{"numbers.sa", "nestedMore", " and all(x < n for x in y)", ""},
		{"numbers.sa", "nestedAny", "ys + [y]) for x in xs)", "ys[1:] + [y]) for x in xs)"},
		{"more.sa", "twoTakenOut", " and ys[k + 1] != y", ""},
		{"more.sa", "twoTakenOut", " and ys[k] != y", ""},
		{"more.sa", "moved", "+ ys[:i]", "+ ys[:i - 1]"},
		{"more.sa", "everyStayIsPaid", " and stay.isPaid", ""},
		{"more.sa", "onePaid", " and stays[at].isPaid", ""},
		{"more.sa", "onePays", " and not stays[at].isPaid", ""},
		{"more.sa", "hourAndMinute", "0 <= s < 60", "0 <= s <= 60"},
		{"more.sa", "cellsDiffer", "0 <= place < 9", "0 <= place <= 9"},
		{"more.sa", "sameWeek", "b < 7 * w + 7", "b < 7 * w + 8"},
		{"more.sa", "larger", "min(n, least) == least", "min(n, least) == n"},
		{"more.sa", "priced", "<= 13", "<= 12"},
		{"more.sa", "smallPower", "for k in range(2, 7))", "for k in range(2, 6))"},
		{"more.sa", "ofThree", "n in [1, 4, 6]", "n in [1, 4, 7]"},
		{"more.sa", "lowestIsOne", "in xs\n", "in xs[1:]\n"},
		{"puts.sa", "putHeld", " is None", " is Some"},
		{"puts.sa", "putHeld", "held(taken)[at:]", "held(taken)[at + 1:]"},
		{"puts.sa", "putHeldInline", "    require sorted.index(taken, minute) is None\n", ""},
		{"puts.sa", "putHeldReplaced", "    require sorted.index(taken, minute) is Some\n", ""},
		{"puts.sa", "putHave", " and stay.locker >= 0", ""},
		{"puts.sa", "putHave", "stay.locker >= 0", "stay.locker >= -1"},
		{"puts.sa", "putRecent", "0 <= minute <= now", "0 <= minute"},
		{"puts.sa", "putCount", "    require sorted.index(taken, minute) is None\n", ""},
		{"puts.sa", "putCount", "count(id) + (1 if", "count(id) - (1 if"},
		{"puts.sa", "removeHeld", "held(taken)[at + 1:]", "held(taken)[at:]"},
		{"puts.sa", "removeHave", "    require haveLockers(taken)\n", ""},
		{"puts.sa", "removeCount", "count(id) - (1 if", "count(id) + (1 if"},
		{"puts.sa", "servedParcels", "    require sorted.index(station.taken, minute) is None\n", ""},
		{"puts.sa", "servedParcels", "    require isParcelCounted(station, id)\n", ""},
		{"puts.sa", "vacatedLockers", " and station.taken[at].value.locker != id", ""},
		{"puts.sa", "vacatedParcels", " and held(station.taken)[at] != id", ""},
		{"more.sa", "rowsOfRows", " and all(0 <= cell < most for cell in more)", ""},
		{"sums.sa", "fieldOfEqual", "    require len(ids) == len(t)\n", "    require len(ids) >= len(t)\n"},
		{"sums.sa", "fieldOfEqual", "[k].tally == tallyOf(ms, ids[k])", "[k].tally.conceded == tallyOf(ms, ids[k]).conceded"},
		{"sums.sa", "throughMade", "range(len(t))", "range(len(t) - 1)"},
		{"sums.sa", "throughMade", "range(len(t))", "range(1, len(t))"},
		{"sums.sa", "throughMadeByRow", "for x in [r.team for r in t]", "for x in [r.team + 1 for r in t]"},
		{"sums.sa", "throughNamed", "x in idsOf(t)", "x in idsOf(t)[1:]"},
		{"sums.sa", "twoTables", "    require len(a) == len(b)\n", ""},
		{"sums.sa", "twoTables", "[k].tally == b[k].tally", "[k].tally.conceded == b[k].tally.conceded"},
		{"sums.sa", "twoTables", "<= scoredBy(b)", "< scoredBy(b)"},
		{"sums.sa", "twoLists", "    require len(a) == len(b)\n", ""},
		{"sums.sa", "twoLists", "[k].tally == b[k].tally", "[k].tally.conceded == b[k].tally.conceded"},
		{"sums.sa", "onlySome", " and a[k].isOpen == b[k].isOpen", ""},
		{"sums.sa", "withMore", "sum(2 *", "sum(3 *"},
		{"sums.sa", "asserted", "for x in ids)\n    assert all", "for x in ids[1:])\n    assert all"},
		{"sums.sa", "ofEach", "for row in ahead)", "for row in ahead[1:])"},
		{"sums.sa", "truths", "range(len(a))", "range(len(a) - 1)"},
		{"blocks.sa", "halves", "for k in range(len(xs)) if isEven(xs[k]))\n    assert", "for k in range(len(xs)))\n    assert"},
		{"blocks.sa", "halves", "    assert all(xs[k] // 2 * 2 == xs[k] for k", "    assert all(xs[k] // 2 * 2 != xs[k] for k"},
		{"blocks.sa", "halves", "        assert isEven(xs[k])\n", "        assert not isEven(xs[k])\n"},
		{"blocks.sa", "halves", "        assert isEven(xs[k])\n", "        assert isEven(k)\n"},
		{"blocks.sa", "otherwise", "        assert not isEven(x)\n", "        assert isEven(x)\n"},
		{"blocks.sa", "otherwise", "    ensure all(x % 2 == 1 for x in xs if not isEven(x))", "    ensure all(x % 2 == 1 for x in xs if isEven(x))"},
		{"blocks.sa", "ofOneCase", "shape.length > 3 for", "shape.length > 1 for"},
		{"blocks.sa", "nested", "            assert isEven(x) and len(row) > most", "            assert isEven(x) and len(row) > most + 1"},
		{"blocks.sa", "nested", "in row if isEven(x)) for row in rows if len(row) > most)\n    assert", "in row) for row in rows if len(row) > most)\n    assert"},
		{"blocks.sa", "noneOf", "    ensure not any(x % 2 == 1 for x in xs if isEven(x))", "    ensure not any(x % 2 == 1 for x in xs)"},
		{"blocks.sa", "eitherClaim", "for x in xs if isEven(x)):", "for x in xs if x > 0):"},
		{"places.sa", "otherColumn", " and j != k", ""},
		{"places.sa", "otherColumn", "0 <= j < 64", "0 <= j <= 64"},
		{"places.sa", "laterColumn", "0 <= j < k", "0 <= j <= k"},
		{"places.sa", "laterColumn", "< 64", "<= 64"},
		{"places.sa", "otherRow", " and i != q", ""},
		{"places.sa", "otherRow", "0 <= k < 64", "0 <= k <= 64"},
		{"lengths.sa", "sameLength", "    require len(a) == len(b)\n", ""},
		{"lengths.sa", "sameLength", "range(len(a))", "range(len(a) - 1)"},
		{"lengths.sa", "sameLength", "range(len(a))", "range(1, len(a))"},
		{"lengths.sa", "sameLength", "for x in b if x > 0]", "for x in b if x > 1]"},
		{"lengths.sa", "lengthIsSum", "sum(1 for x in a if x > 0)", "sum(1 for x in a if x >= 0)"},
		{"lengths.sa", "lengthIsSum", "sum(1 for", "sum(2 for"},
		{"lengths.sa", "lengthIsSum", "for x in a if x > 0)\n", "for x in a[1:] if x > 0)\n"},
		{"lengths.sa", "lengthsThroughNames", "[k].isOpen == b[k].isOpen", "[k].team == b[k].team"},
		{"lengths.sa", "otherElements", "openCount(a)\n", "openCount(a[1:])\n"},
		{"lengths.sa", "lengthsWithMore", "<= sum(1", "< sum(1"},
		{"lengths.sa", "lengthsWithMore", "== 1 + 2 *", "== 2 + 2 *"},
		{"lengths.sa", "lengthOverPlaces", "range(len(a)) if", "range(1, len(a)) if"},
		{"lengths.sa", "lengthOfMade", "if r.points > 3", "if r.points > 4"},
		{"parts.sa", "cutsBehind", "xs + ys[i:] +", "xs + ys[i - 1:] +"},
		{"parts.sa", "cutsBehind", "for z in zs[j:])\n    ensure", "for z in zs[j + 1:])\n    ensure"},
		{"parts.sa", "cutHead", "[2 * x for x in xs[i + 1:]]", "[2 * x for x in xs[i:]]"},
		{"parts.sa", "cutHead", "[2 * x for x in xs[i + 1:]]", "[2 * x for x in xs[i + 2:]]"},
		{"parts.sa", "cutHead", "== xs[i] + sum", "== xs[i + 1] + sum"},
		{"parts.sa", "cutHead", "(xs[i] > 0 and all", "(xs[i] > 0 or all"},
		{"parts.sa", "cutHead", "i < len(xs)", "i <= len(xs)"},
		{"parts.sa", "cutHeadOfSome", "if xs[i] > 2", "if xs[i] > 3"},
		{"parts.sa", "cutEnd", "xs[i:j - 1]", "xs[i:j]"},
		{"parts.sa", "cutStart", "xs[i:j]", "xs[i + 1:j]"},
		{"parts.sa", "cutTwice", "xs[j:k]", "xs[j:k - 1]"},
		{"parts.sa", "cutTwice", "i <= j <= k", "i <= j and i <= k"},
	} {
		t.Run(c.of+strings.ReplaceAll(c.now, "\n", " "), func(t *testing.T) {
			t.Parallel()
			text := ruleFile(t, c.file)
			from := strings.Index(text, "lemma "+c.of+"(")
			if from < 0 || !strings.Contains(text[from:], c.was) {
				t.Fatalf("%s has no %q", c.of, c.was)
			}
			r := check(t, map[string]string{"a.sa": text[:from] + strings.Replace(text[from:], c.was, c.now, 1)})
			if r.OK {
				t.Fatal("it passes")
			}
			for _, d := range r.Diagnostics {
				if d.Function != c.of || d.Code != "unproved" && d.Code != "too-much" {
					t.Errorf("another mistake: %v", d)
				}
			}
		})
	}
}

// A list that code makes is the one that its spec makes, by whatever name, also of a field of a value
// that stands for another. The names of a proof and those of code are no different.
func TestListsOfCodeAndSpecAreOne(t *testing.T) {
	t.Parallel()
	const spec = `type Queue(items: List[int]):
    fn new() -> Queue:
        ensure result == Queue([])

type Order(name: string, waiting: Queue)

fn placesOf(order: Order) -> List[int]:
    return [n for n in range(len(order.name.bytes))]

fn label(name: string, places: List[int], i: int) -> int:
    require 0 <= i < len(places)
    return places[i] % 7 + len(name.bytes) % 7

fn labels(order: Order) -> List[int]:
    places = placesOf(order)
    return [label(order.name, places, i) for i in range(len(places))] + [len(places)]
`
	const code = `impl Queue:
    kept: List[int]
    taken: int

    represents Queue(self.kept[self.taken:])
    invariant 0 <= self.taken <= len(self.kept)

    impl new() -> Queue:
        return Queue([], 0)

impl placesOf(order: Order) -> List[int]:
    return [n for n in range(len(order.name.bytes))]

impl label(name: string, places: List[int], i: int) -> int:
    return places[i] % 7 + len(name.bytes) % 7

impl labels(order: Order) -> List[int]:
    found = placesOf(order)
    mut out = [label(order.name, found, i) for i in range(len(found))]
    out.push(len(found))
    proof:
        assert labels(order) == [label(order.name, found, i) for i in range(len(found))] + [len(found)]
    return out
`
	r := check(t, map[string]string{"spec.sa": spec, "a.sa": code})
	if !r.OK {
		t.Error(r.Diagnostics)
	}
	for _, c := range r.Searched {
		if c.Function == "labels" {
			t.Errorf("searched for %v", c)
		}
	}
	for _, now := range []string{"range(len(found) - 1)", "range(1, len(found))"} {
		r := check(t, map[string]string{"spec.sa": spec, "a.sa": strings.Replace(code, "range(len(found))", now, 1)})
		if r.OK {
			t.Errorf("%s passes", now)
		}
	}
}

// The steps of an assertion can change a variable of the proof, and what they show is still what was
// said ahead of them.
func TestStepsDoNotChangeTheirClaim(t *testing.T) {
	t.Parallel()
	for _, claim := range []string{"seen == 1", "all(seen == 1 for x in [1, 2])", "all(seen == x for x in [1] if seen == 0)"} {
		code := `fn f() -> int:
    ensure result == 1
    proof:
        mut seen: int = 0
        assert ` + claim + `:
            seen = 1
        assert 0 == 1
    return 0
`
		r := check(t, map[string]string{"a.sa": code})
		if r.OK || len(r.Diagnostics) == 0 || r.Diagnostics[0].Code != "unproved" {
			t.Errorf("%s: %v", claim, r.Diagnostics)
		}
	}
}
