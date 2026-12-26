package toolchain

import (
	"strings"
	"testing"
)

const fixedValues = `
type Kind = Plain | Sized(n: int)

fn kind(n: int) -> Kind:
    if n % 3 == 0:
        return Plain
    return Sized(n % 3)

impl f(n: int) -> int:
    mut count = 0
    for i in range(n):
        invariant 0 <= count <= i
        k = kind(i)
        if k is Sized and k != Sized(1) or i > 10 and k == Plain:
            count += 1
    mut left = n
    mut at = kind(left)
    while left > 0 and at != Sized(2):
        decreases left
        left -= 1
        at = kind(left)
    return count * 100 + left
`

// A value that is written out in full can be compared where it may not be
// needed.
func TestFixedValuesNeedNoName(t *testing.T) {
	t.Parallel()
	exe := program(t, fixedValues, "fn f(n: int) -> int:\n    require 0 <= n < 1000\n    ensure true\n", "f")
	if out, err := output(t, exe, "19"); err != nil || strings.TrimSpace(out) != "917" {
		t.Fatal(out, err)
	}
}
