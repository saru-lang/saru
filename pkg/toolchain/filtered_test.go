package toolchain

import (
	"strings"
	"testing"
)

// The numbers of a range that pass a condition are in the range, whatever the condition is.
func TestNumbersThatPass(t *testing.T) {
	t.Parallel()
	const list = "[i for i in range(a, b) if marks[i]]"
	for name, c := range map[string]struct {
		ensure string
		wrong  bool
	}{
		"in the range":       {"all(a <= x < b for x in " + list + ")", false},
		"from the start":     {"all(0 <= x < b for x in [i for i in range(b) if marks[i]])", false},
		"many conditions":    {"all(x < b for x in [i for i in range(b) if marks[i] and all(marks[j] or others[j] for j in range(i)) and others[i]])", false},
		"none of an empty":   {"b > a or len(" + list + ") == 0", false},
		"above the start":    {"all(a < x for x in " + list + ")", true},
		"each fails":         {"all(not marks[x] for x in " + list + ")", true},
		"another list":       {"all(others[x] for x in " + list + ")", true},
		"the start is there": {"len(" + list + ") > 0", true},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			const head = " holds(marks: List[bool], others: List[bool], a: int, b: int):\n"
			r := check(t, map[string]string{
				"spec.sa": "law" + head + "    require 0 <= a <= b <= len(marks) and len(others) == len(marks)\n    ensure " + c.ensure + "\n",
				"a.sa":    "proof" + head + "    pass\n",
			})
			if c.wrong != (len(r.Diagnostics) > 0) || c.wrong && !strings.Contains(r.Diagnostics[0].Message, "a check of spec holds") {
				t.Fatalf("%v", r.Diagnostics)
			}
			if !c.wrong && r.Steps > 60000 {
				t.Errorf("%d steps", r.Steps)
			}
		})
	}
}
