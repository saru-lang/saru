package toolchain

import (
	"path/filepath"
	"strconv"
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
// Each has a program of its own that uses the result once, since what two of them need is joined to
// neither.
func TestLowerHalvesWithinWholeNumbers(t *testing.T) {
	t.Parallel()
	for i, says := range []string{
		"((a * b % W) & 0xffffffff) + (a >> 5)",
		"(a >> 5) + ((a * b % W) & 0xffffffff)",
		"(a >> 5) - ((a * b % W) & 0xffffffff)",
		"((a * (n & 1) % W) & 0xffffffff) + ((b * (1 - (n & 1)) % W) & 0xffffffff)",
		"k: u64 = 1 if n > 3 else 0; ((a * k % W) & 0xffffffff) + ((b * (1 - k) % W) & 0xffffffff)",
		"b & (((0xffffffffffffffff - a) % W) & 0xffffffff)",
		"b & ((a ^ 0xffffffffffffffff) & 0xffffffff)",
		"((a >> 3 | (a << 61) % W) ^ b) & 0xffffffff",
		"((a ^ (b >> 3 | (b << 61) % W)) & 0xffffffff) + (a >> 7)",
		"((((a & 0xffffffff) >> 3 | ((a & 0xffffffff) << 29)) & 0xffffffff) ^ b) & 0xffffffff",
		"(((a & 0xffffffff) >> 3 | ((a & 0xffffffff) << 29)) & 0xffffffff) ^ b",
		"((a << 5) % W & 0xffffffff) + (b >> 9)",
		"h: u64 = ((a >> 3 & 0xffffffff) ^ (b >> 5 & 0xffffffff)) & 0xffffffff; (h >> 1) + ((h + a) % W & 0xffffffff)",
		"h: u64 = ((a >> 3 & 0xffffffff) | (b >> 5 & 0xffffffff)) & 0xffffffff; (h >> 1) + (h * a % W & 0xffffffff)",
	} {
		t.Run(strconv.Itoa(i), func(t *testing.T) {
			t.Parallel()
			first, says, isTwo := strings.Cut(says, "; ")
			if isTwo {
				first = "    " + first + "\n"
			} else {
				first, says = "", first
			}
			code := strings.ReplaceAll(`impl f(xs: List[int]) -> List[int]:
    mut out: List[int] = []
    for n in xs:
        a: u64 = (n + 7) * 0x9e3779b97f4a7c15 % W
        b: u64 = (n + 5) * 0xbf58476d1ce4e5b9 % W
        out.push(part(a, b, n) % 1000003)
    return out
fn part(a: u64, b: u64, n: u64) -> u64:
`+first+"    return "+says+"\n", "W", "0x10000000000000000")
			for _, spills := range []int{0, 1} {
				if wrong, ran := unlike(t, filepath.Join(t.TempDir(), "f"), code, []int64{0, 1, 2, 3, 12345, 1 << 40}, false, native.Options{Target: tested(t), Spills: spills}); !ran || wrong != "" {
					t.Errorf("%s, spills %d: %s", says, spills, wrong)
				}
			}
		})
	}
}
