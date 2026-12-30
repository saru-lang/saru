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
