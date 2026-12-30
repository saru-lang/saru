package toolchain

import (
	"path/filepath"
	"testing"

	"github.com/saru-lang/saru/pkg/native"
)

// A division stays behind the question whether its divisor is above 0, also where both are the same
// in every round of a loop. x86-64 ends a program that divides by 0.
func TestDivisorsOfLoops(t *testing.T) {
	t.Parallel()
	const code = `impl f(xs: List[int]) -> List[int]:
    mut out: List[int] = []
    for d in range(-1, 3):
        out.push(shares(xs, 100, d))
        out.push(rests(xs, 100, d))
        if d >= 0:
            out.push(words(xs, 100, d) % 1000003)
    return out
fn shares(xs: List[int], n: int, d: int) -> int:
    mut sum = 0
    for x in xs:
        if d > 0:
            sum += n // d + x
        else:
            sum += 1
    return sum
fn rests(xs: List[int], n: int, d: int) -> int:
    mut sum = 0
    for x in xs:
        if x > 1 and d > 0:
            sum += n % d
            sum = sum % 1001
        sum += x
    return sum
fn words(xs: List[int], n: u64, d: u64) -> u64:
    mut sum: u64 = 0
    for x in xs:
        if d != 0:
            sum = (sum * 3 + n // d) % 0x10000000000000000
        if x > 2:
            sum = sum ^ 5
    return sum
`
	if says, ran := unlike(t, filepath.Join(t.TempDir(), "f"), code, []int64{1, 2, 3, 4}, false, native.Options{Target: tested(t)}); !ran || says != "" {
		t.Error(says)
	}
}
