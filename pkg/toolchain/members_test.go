package toolchain

import (
	"fmt"
	"strings"
	"testing"
)

// That all numbers of a range are in a list says it of each: no call and no read has the
// number in it, only the comparison with the elements does.
func TestAllAreInAList(t *testing.T) {
	t.Parallel()
	const all, given = "all(i in xs for i in range(n))", " and 0 <= k < n"
	for name, c := range map[string]struct {
		require, ensure string
		wrong           bool
	}{
		"one of them":               {all + given, "k in xs", false},
		"in a list that is equal":   {all + given + " and ys == xs", "k in ys", false},
		"the one after it":          {"all(i + 1 in xs for i in range(n)) and 0 < k <= n", "k in xs", false},
		"twice the number":          {"all(2 * i in xs for i in range(n))" + given, "2 * k in xs", false},
		"in both lists":             {"all(i in xs and i in ys for i in range(n))" + given, "k in xs and k in ys", false},
		"in one of two":             {"all(i in xs or i in ys for i in range(n))" + given, "k in xs or k in ys", false},
		"in none":                   {"all(not i in xs for i in range(n))" + given, "not k in xs", false},
		"so what is in it is none":  {"all(not i in xs for i in range(n)) and k in xs", "k < 0 or k >= n", false},
		"fewer of them":             {all + " and 0 <= k <= n", "all(i in xs for i in range(k))", false},
		"in what has all of it":     {all + " and all(x in ys for x in xs)", "all(i in ys for i in range(n))", false},
		"one too many":              {all + " and 0 <= k <= n", "k in xs", true},
		"another list":              {all + given, "k in ys", true},
		"what is in it may be less": {"all(not i in xs for i in range(n)) and k in xs", "k >= n", true},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			const head = "holds(xs: List[int], ys: List[int], n: int, k: int):\n"
			r := check(t, map[string]string{
				"spec.sa": "fn " + head + "    require " + c.require + "\n    ensure " + c.ensure + "\n",
				"a.sa":    "impl " + head + "    pass\n",
			})
			if c.wrong != (len(r.Diagnostics) > 0) || c.wrong && !strings.Contains(r.Diagnostics[0].Message, "a promise of holds") {
				t.Fatalf("%v", r.Diagnostics)
			}
			if !c.wrong && r.Steps > 500 {
				t.Errorf("%d steps", r.Steps)
			}
		})
	}
}

// Each list that has all numbers has an element for each of these, which is equal to the number.
// So nothing more is to be said of the element, and with many lists there is no end otherwise.
func TestAllAreInManyLists(t *testing.T) {
	t.Parallel()
	const lists = 16
	head, require := "f(", ""
	for i := range lists {
		head += fmt.Sprintf("l%d: List[int], ", i)
		require += fmt.Sprintf("    require all(i in l%d for i in range(n))\n", i)
	}
	head += "other: List[int], n: int, k: int):\n"
	for ensure, c := range map[string]struct {
		holds bool
		most  int
	}{"k in l15": {true, 1500}, "k in other": {false, 20000}, "n in l15": {false, 8000}} {
		t.Run(ensure, func(t *testing.T) {
			t.Parallel()
			r := check(t, map[string]string{
				"spec.sa": "fn " + head + require + "    require 0 <= k < n\n    ensure " + ensure + "\n",
				"a.sa":    "impl " + head + "    pass\n",
			})
			if c.holds != (len(r.Diagnostics) == 0) || r.Steps > c.most {
				t.Errorf("%d steps, %v", r.Steps, r.Diagnostics)
			}
		})
	}
}
