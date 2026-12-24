package toolchain

import "testing"

// A value may hold a truth that takes more steps to compute than a search has.
// Then the search does without it.
func TestTruthsTooFarToCompute(t *testing.T) {
	r := check(t, map[string]string{"spec.sa": `
type Box(on: bool, n: int)

private fn even(n: int) -> bool:
    decreases n
    return true if n <= 0 else not even(n - 1)

private fn box(k: int) -> Box:
    return Box(even(40000000), k)

law keeps(k: int):
    ensure box(k).n == k and box(3) == Box(even(40000000), 3)
`, "a.sa": `
proof keeps(k: int):
    b = Box(even(40000000), 3)
    assert b == box(3) or b.n == 4
`})
	for _, d := range r.Diagnostics {
		t.Error(d)
	}
}
