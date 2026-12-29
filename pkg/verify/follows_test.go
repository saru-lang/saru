package verify

import (
	"slices"
	"testing"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/std"
)

// Where a loop changes a variable that no invariant of it speaks of and a claim does, invariants are
// looked for ahead of what takes long.
func TestLoopsThatLackAnInvariant(t *testing.T) {
	const about, all = "        invariant out == n * i\n", "        invariant 0 <= seen <= i\n"
	for _, c := range []struct {
		invariants string
		unspoken   []string
	}{{"", []string{"out", "seen"}}, {about, []string{"seen"}}, {all, []string{"out"}}, {about + all, nil}} {
		code := `fn f(n: int) -> int:
    require 0 <= n < 1000
    mut out = 0
    mut seen = 0
    for i in range(n):
` + c.invariants + `        more = n + i - i
        out += more
        if more > 5:
            seen += 1
    return out + seen
`
		prog, d := frontend.Load(&frontend.Package{Shown: true, Files: map[string]string{"a.sa": code}}, std.Module)
		if d != nil {
			t.Fatal(d)
		}
		i := slices.IndexFunc(prog.Fns, func(f *core.Fn) bool { return core.Plain(f.Name) == "f" })
		got := map[string]bool{}
		if unspoken(prog.Fns[i].Body, got); !slices.Equal(sortedNames(got), c.unspoken) {
			t.Errorf("nothing is said of %v, with\n%s", got, code)
		}
	}
}
