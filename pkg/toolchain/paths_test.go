package toolchain

import (
	"fmt"
	"strings"
	"testing"
)

// choices is a function with n choices one after the other, and then what rest
// says of what they left.
func choices(n int, promise, rest string) map[string]string {
	var b strings.Builder
	b.WriteString(`fn f(xs: List[int], most: int) -> int:
    require 0 <= most <= 1000
    ` + promise + `
    mut sum = 0
    mut big = false
    mut out: List[int] = []
`)
	for i := range n {
		fmt.Fprintf(&b, "    if len(xs) > %d and xs[%d] > %d:\n        sum += 1\n        big = true\n        out.push(sum)\n", i, i, i)
	}
	b.WriteString("    assert len(out) >= 0 and (big or not big)\n" + rest)
	return map[string]string{"a.sa": b.String()}
}

// What follows many choices is proved for all ways through them at once. It
// must lose nothing that is true, and take nothing for true that is wrong in
// a single way.
func TestManyWays(t *testing.T) {
	t.Parallel()
	for _, c := range []struct {
		name, promise, rest string
		right               bool
	}{
		{"a number", "ensure 0 <= result <= 9", "    return sum\n", true},
		{"a number that is one too large", "ensure 0 <= result <= 8", "    return sum\n", false},
		{"a truth", "ensure result >= 0", "    if big:\n        assert sum > 0\n    else:\n        assert sum == 0\n    return sum\n", true},
		{"a wrong truth", "ensure result >= 0", "    if big:\n        assert sum > 1\n    return sum\n", false},
		{"a truth turned around", "ensure result >= 0", "    if not big:\n        assert sum > 0\n    return sum\n", false},
		{"a list", "ensure 0 <= result", "    assert len(out) == sum\n    return len(out)\n", true},
		{"a wrong list", "ensure 0 <= result", "    assert len(out) < 9\n    return len(out)\n", false},
		{"a loop after them", "ensure result == most", `    for i in range(most):
        invariant 0 <= sum <= 9 + i
        sum += 1
    assert sum <= 1009
    return most
`, true},
		{"a loop that is left in two ways", "ensure 0 <= result", `    mut i = 0
    while i < most:
        invariant 0 <= i <= most
        decreases most - i
        if i == sum:
            break
        i += 1
    assert i == sum
    return i
`, false},
		{"a use beyond the end", "ensure true", "    return out[sum]\n", false},
	} {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			n := 9 // of which the ninth is proved for all ways at once
			if strings.Contains(c.rest, "invariant 0 <= sum") {
				n = 8 // a loop after nine is more than one function may take
			}
			r := check(t, choices(n, c.promise, c.rest))
			if r.OK != c.right {
				t.Fatalf("proved is %v: %v", r.OK, r.Diagnostics)
			}
		})
	}
}

// Each choice more adds claims, and does not double them.
func TestClaimsGrowSlowly(t *testing.T) {
	t.Parallel()
	few := check(t, choices(8, "ensure result >= 0", "    return sum\n"))
	many := check(t, choices(9, "ensure result >= 0", "    return sum\n"))
	if !few.OK || !many.OK || many.Proved >= 2*few.Proved {
		t.Errorf("%d claims for 8 choices and %d for 9", few.Proved, many.Proved)
	}
}
