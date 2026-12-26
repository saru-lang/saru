package toolchain

import (
	"strings"
	"testing"
	"time"
)

// A value may hold a truth that takes more steps to compute than a search has.
// Then the search does without it.
func TestTruthsTooFarToCompute(t *testing.T) {
	t.Parallel()
	r := check(t, map[string]string{"spec.sa": `
type Box(on: bool, n: int)

fn even(n: int) -> bool:
    decreases n
    return true if n <= 0 else not even(n - 1)

fn box(k: int) -> Box:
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

// What is told of a claim that failed has no more of a long list than one can
// read.
func TestLongListsAreShownInPart(t *testing.T) {
	t.Parallel()
	for code, part := range map[string]string{
		"fn f() -> view List[int]:\n    ensure result[0] == 7\n    return [" + strings.Repeat("500, ", 1000) + "9]\n":                     "500, ..., 500, 500, 500, 9]",
		"fn f(b: Bytes):\n    require b == \"" + strings.Repeat("a", 300) + "\"\n    assert b == \"" + strings.Repeat("a", 299) + "b\"\n": `aaa"..."aaab"`,
	} {
		r := check(t, map[string]string{"a.sa": code})
		if len(r.Diagnostics) != 1 {
			t.Fatalf("%d claims failed", len(r.Diagnostics))
		}
		d := r.Diagnostics[0]
		if len(d.Goal) > 1000 || !strings.Contains(d.Goal, part) {
			t.Errorf("%d characters: %.1000s", len(d.Goal), d.Goal)
		}
		if len(d.Counterexample) > 1100 {
			t.Errorf("a counterexample of %d characters", len(d.Counterexample))
		}
	}
}
