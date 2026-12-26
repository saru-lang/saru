package toolchain

import (
	"fmt"
	"strings"
	"testing"
)

// updates gives a function that changes twelve fields of two elements of a
// list, each with what the other one has by then. The claim follows them.
func updates(kind, loops, a, b, change, claim string) map[string]string {
	var fields []string
	code := "impl move(mut ps: List[P]):\n" + loops
	indent := "    " + strings.Repeat("    ", strings.Count(loops, "for "))
	for i := range 12 {
		f := fmt.Sprintf("f%d", i)
		fields = append(fields, f+": "+kind)
		code += fmt.Sprintf("%[1]s%[2]s.%[4]s %[5]s %[3]s.%[4]s\n%[1]s%[3]s.%[4]s %[5]s %[2]s.%[4]s\n", indent, a, b, f, change)
	}
	return map[string]string{
		"spec.sa": "type P(" + strings.Join(fields, ", ") + ")\n\nfn move(mut ps: List[P]):\n    require len(ps) > 1\n    ensure len(ps) == len(old(ps))\n",
		"a.sa":    code + indent + "assert " + claim + "\n",
	}
}

const pairs = `    n = len(ps)
    for i in range(n):
        invariant len(ps) == n
        for j in range(i + 1, n):
            invariant len(ps) == n
`

// [spec: proving/time-follows-updates]
func TestManyUpdatesOfTwoElements(t *testing.T) {
	t.Parallel()
	for name, files := range map[string]map[string]string{
		"in a loop":       updates("float", pairs, "ps[i]", "ps[j]", "+=", "len(ps) == n"),
		"at given places": updates("int", "", "ps[0]", "ps[1]", "=", "ps[0].f3 == ps[1].f3"),
	} {
		t.Run(name, func(t *testing.T) {
			dir := write(t, files)
			for range 2 { // the second time with the proofs of the first
				r, err := Check(dir)
				if err != nil {
					t.Fatal(err)
				}
				for _, d := range r.Diagnostics {
					t.Error(d)
				}
			}
		})
	}
}

// [spec: proving/names-the-claim-that-fails]
func TestFailureAfterManyUpdates(t *testing.T) {
	t.Parallel()
	r := check(t, updates("float", pairs, "ps[i]", "ps[j]", "+=", "len(ps) == 3"))
	if len(r.Diagnostics) != 1 {
		t.Fatalf("%d claims failed: %v", len(r.Diagnostics), r.Diagnostics)
	}
	d := r.Diagnostics[0]
	if d.Pos.Line != 31 || !strings.HasSuffix(d.Goal, " == 3") || len(d.Goal) > 2000 {
		t.Errorf("%s has the goal %.2000s", d, d.Goal)
	}
	for _, f := range d.Facts {
		if len(f) > 5000 {
			t.Errorf("a fact is shown in %d bytes", len(f))
		}
	}
}
