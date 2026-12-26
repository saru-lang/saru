package toolchain

import (
	"strings"
	"testing"
)

// A function gives the same for truths that are the same, however they are
// written and wherever that is known from.
func TestTruthsAsArguments(t *testing.T) {
	t.Parallel()
	r := check(t, map[string]string{"spec.sa": `fn f(n: int, b: bool, c: bool) -> int:
    decreases n
    return 0 if n <= 0 else (f(n - 1, c, b) + 1 if b else f(n - 1, b, c) * 2)

law plain(i: int, j: int, a: bool, b: bool):
    require i == j and a == b
    ensure f(i, a, false) == f(j, b, false)

law joined(i: int, a: bool, b: bool, c: bool):
    require a or c
    ensure f(i, a or c, b) == f(i, true, b)

law other(i: int, x: int, y: int):
    require x == y
    ensure f(i, x > 3, y < 2) == f(i, y > 3, x < 2)

law swapped(i: int, a: bool, c: bool):
    ensure f(i, a or c, c) == f(i, c or a, c)
`, "a.sa": `proof plain(i: int, j: int, a: bool, b: bool):
    pass
proof joined(i: int, a: bool, b: bool, c: bool):
    pass
proof other(i: int, x: int, y: int):
    pass
proof swapped(i: int, a: bool, c: bool):
    pass
`})
	for _, d := range r.Diagnostics {
		t.Error(d)
	}
	r = check(t, map[string]string{"spec.sa": `
fn f(n: int, b: bool) -> int:
    decreases n
    return 0 if n <= 0 else f(n - 1, b) + (1 if b else 2)

law wrong(i: int, a: bool, c: bool):
    ensure f(i, a or c) == f(i, a)
`, "a.sa": "proof wrong(i: int, a: bool, c: bool):\n    pass\n"})
	if len(r.Diagnostics) != 1 || r.Diagnostics[0].Code != "unproved" {
		t.Error(r.Diagnostics)
	}
}

// What is written with not becomes a comparison with two sides, and yet has one.
func TestNotWithinARange(t *testing.T) {
	t.Parallel()
	exe := program(t, `impl f(x: int, n: int) -> int:
    if 0 <= x and not (n <= x):
        return 1
    return 0
`, `fn f(x: int, n: int) -> int:
    ensure result == (1 if 0 <= x < n else 0)
`, "f")
	for _, c := range [][3]string{{"-1", "5", "0"}, {"0", "5", "1"}, {"4", "5", "1"}, {"5", "5", "0"}, {"0", "-5", "0"}} {
		if got, err := output(t, exe, c[0], c[1]); err != nil || strings.TrimSpace(got) != c[2] {
			t.Errorf("f(%s, %s) gives %s, %v, not %s", c[0], c[1], got, err, c[2])
		}
	}
}
