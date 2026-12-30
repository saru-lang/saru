package toolchain

import (
	"path/filepath"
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
