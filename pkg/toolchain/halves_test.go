package toolchain

import (
	"fmt"
	"path/filepath"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/native"
)

// A product of which one place takes the lower half and another one the upper half is made from
// numbers that keep their own upper halves, or their lack of them.
func TestBothHalvesOfOneNumber(t *testing.T) {
	t.Parallel()
	const code = `impl f(xs: List[int]) -> List[int]:
    mut out: List[int] = []
    for n in xs:
        x: u64 = ((n + 7) & 0xffff) * 0x9e3779b97f4a7c15 % 0x10000000000000000
        halves(x, x >> 7, mut out)
    return out
fn halves(x: u64, y: u64, mut out: List[int]):
    p: u64 = ((x & 0xffffffff) + y) * 0x9e3779b97f4a7c15 % 0x10000000000000000
    out.push(p >> 32)
    out.push(p & 0xffffffff)
    q: u64 = ((x & 0xffffffff) * (y >> 32) + (y ^ 0xffffffffffffffff)) % 0x10000000000000000
    out.push(((q & 0xffffffff) * (q >> 32) % 0x10000000000000000) >> 1)
    r: u64 = ((x & 0xffffffff) ^ (y & 0xffffffff)) + (y >> 3)
    out.push(r >> 32)
    out.push((r * 5 & 0xffffffff) + (r & 0xffffffff))
`
	exe := filepath.Join(t.TempDir(), "f")
	for _, spills := range []int{0, 1} {
		if says, ran := unlike(t, exe, code, []int64{0, 1, 2, 3, 12345, 1 << 40}, false, native.Options{Target: tested(t), Spills: spills}); !ran || says != "" {
			t.Errorf("spills %d: %s", spills, says)
		}
	}
}

// What is computed modulo 2^32 stays below that where it becomes a part of something that has all
// 64 bits: a sum with a product, a choice made of products, and bits that are turned or left out.
func TestLowerHalvesWithinWholeNumbers(t *testing.T) {
	t.Parallel()
	const whole = " % 0x10000000000000000"
	var code strings.Builder
	code.WriteString("impl f(xs: List[int]) -> List[int]:\n    mut out: List[int] = []\n    for n in xs:\n        a: u64 = (n + 7) * 0x9e3779b97f4a7c15" + whole + "\n        b: u64 = (n + 5) * 0xbf58476d1ce4e5b9" + whole + "\n")
	var parts strings.Builder
	for i, says := range []string{
		"((a * b" + whole + ") & 0xffffffff) + (a >> 5)",
		"(a >> 5) + ((a * b" + whole + ") & 0xffffffff)",
		"(a >> 5) - ((a * b" + whole + ") & 0xffffffff)",
		"((a * (n & 1)" + whole + ") & 0xffffffff) + ((b * (1 - (n & 1))" + whole + ") & 0xffffffff)",
		"b & (((0xffffffffffffffff - a)" + whole + ") & 0xffffffff)",
		"b & ((a ^ 0xffffffffffffffff) & 0xffffffff)",
		"((a >> 3 | (a << 61)" + whole + ") ^ b) & 0xffffffff",
		"((a ^ (b >> 3 | (b << 61)" + whole + ")) & 0xffffffff) + (a >> 7)",
		"((((a & 0xffffffff) >> 3 | ((a & 0xffffffff) << 29)) & 0xffffffff) ^ b) & 0xffffffff",
		"(((a & 0xffffffff) >> 3 | ((a & 0xffffffff) << 29)) & 0xffffffff) ^ b",
		"((a << 5)" + whole + " & 0xffffffff) + (b >> 9)",
	} {
		fmt.Fprintf(&code, "        x%d = part%[1]d(a, b, n)\n        out.push(x%[1]d >> 32)\n        out.push(x%[1]d & 0xffffffff)\n", i)
		fmt.Fprintf(&parts, "fn part%d(a: u64, b: u64, n: u64) -> u64:\n    return %s\n", i, says)
	}
	code.WriteString("    return out\n" + parts.String())
	exe := filepath.Join(t.TempDir(), "f")
	for _, spills := range []int{0, 1} {
		if says, ran := unlike(t, exe, code.String(), []int64{0, 1, 2, 3, 12345, 1 << 40}, false, native.Options{Target: tested(t), Spills: spills}); !ran || says != "" {
			t.Errorf("spills %d: %s", spills, says)
		}
	}
}
