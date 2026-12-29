package toolchain

import (
	"testing"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/interp"
	"github.com/saru-lang/saru/std"
)

// A Map that keeps as many keys, and gets others all the time, finds a key in as many steps as
// a new one. No promise can say so. When the places of removed keys were not taken again, each
// lookup of a key that is not there went over the whole table after a thousand changes, which
// took 7700 steps and not 70. The interpreter runs the code of Map with a hash that is the same
// in each run, so the steps are as well.
func TestAMapThatChangesFindsKeysInAsManySteps(t *testing.T) {
	prog, d := frontend.Load(&frontend.Package{Files: map[string]string{
		"spec.sa": `fn run(changes: int, lookups: int) -> int:
    require 0 <= changes < 1000000 and 0 <= lookups < 1000000
    ensure true
`,
		"a.sa": `impl run(changes: int, lookups: int) -> int:
    mut held: Map[int, int] = Map.new()
    for i in range(48):
        held.put(i, i)
    for i in range(changes):
        held.put(i + 48, i)
        _ = held.remove(i)
    mut found = held.len()
    for i in range(lookups):
        if held.has(-1 - i):
            found += 1
    return found
`}, Shown: true}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	defer func(n int) { interp.Budget = n }(interp.Budget)
	takes := func(steps int, changes, lookups int64) bool {
		interp.Budget = steps
		out, err := interp.Run(prog, prog.Fn("run"), []*interp.Value{interp.IntValue(changes), interp.IntValue(lookups)})
		if err == nil && out.String() != "48" {
			t.Fatalf("the map has %s keys, not 48", out)
		}
		return err == nil
	}
	const changes, lookups = 1000, 1000
	if !takes(500*changes, changes, 0) {
		t.Errorf("a change takes more than 500 steps")
	}
	if !takes(500*changes+200*lookups, changes, lookups) {
		t.Errorf("a lookup takes more than 200 steps after %d changes", changes)
	}
}
