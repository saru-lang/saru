package toolchain

import (
	"strings"
	"testing"
	"time"
)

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

// A long text written out is one value: neither the search nor the kernel
// takes it apart byte by byte.
func TestLongTextsAreCheckedAtOnce(t *testing.T) {
	text := strings.Repeat("bzxz", 12500)
	begun := time.Now()
	r := check(t, map[string]string{"spec.sa": `
fn long_() -> int:
    ensure result == 50000
`, "a.sa": `
fn long() -> view Bytes:
    return "` + text + `"

impl long_() -> int:
    return len(long())
`})
	for _, d := range r.Diagnostics {
		t.Error(d)
	}
	if took := time.Since(begun); took > 20*time.Second {
		t.Errorf("a text of %d bytes took %v", len(text), took)
	}
}
