package toolchain

import (
	"encoding/binary"
	"fmt"
	"strings"
	"testing"
)

// Bytes of a number that lie side by side are stored in one go, in either
// order, and nothing else is.
func TestBytesStoredTogether(t *testing.T) {
	t.Parallel()
	exe := program(t, `impl f(n: int) -> Bytes:
    x: u64 = n
    y: u64 = x * 0x9e3779b97f4a7c15 % 0x10000000000000000
    mut out: Bytes = []
    out.append([y % 256, (y >> 8) % 256, (y >> 16) % 256, (y >> 24) % 256, (y >> 32) % 256, (y >> 40) % 256, (y >> 48) % 256, y >> 56])
    out.append([y >> 56, (y >> 48) % 256, (y >> 40) % 256, (y >> 32) % 256, (y >> 24) % 256, (y >> 16) % 256, (y >> 8) % 256, y % 256])
    out.append([(y >> 24) % 256, (y >> 32) % 256, (y >> 40) % 256, (y >> 48) % 256, (y >> 56) % 256])
    out.append([1, 2, 3, 4, 5, 6, 7, (y >> 40) % 256, (y >> 32) % 256])
    out.append([(y >> 8) % 256, y % 256, y % 256, (y >> 8) % 256, (y >> 16) % 128, (y >> 24) % 256])
    mut a: Bytes = [9, 9, 9, 9, 9, 9, 9, 9]
    a[1] = y % 256
    a[2] = (y >> 8) % 256
    b = a[1]
    a[3] = b
    a[4] = (y >> 24) % 256
    a[2] = (y >> 32) % 256
    a[3] = (y >> 40) % 256
    out.append(a)
    return out
`, "fn f(n: int) -> Bytes:\n    require 0 <= n\n    ensure true\n", "f")
	for _, n := range []uint64{0, 1, 2, 77, 1 << 40, 1<<62 + 12345} {
		y := n * 0x9e3779b97f4a7c15
		at := func(k int) byte { return byte(y >> k) }
		want := binary.LittleEndian.AppendUint64(nil, y)
		want = binary.BigEndian.AppendUint64(want, y)
		want = append(want, at(24), at(32), at(40), at(48), at(56))
		want = append(want, 1, 2, 3, 4, 5, 6, 7, at(40), at(32))
		want = append(want, at(8), at(0), at(0), at(8), at(16)&127, at(24))
		want = append(want, 9, at(0), at(32), at(40), at(24), 9, 9, 9)
		out, err := output(t, exe, fmt.Sprint(n))
		if err != nil || strings.TrimSuffix(out, "\n") != strings.TrimSuffix(string(want), "\n") {
			t.Errorf("%d gives %x, not %x, %v", n, out, want, err)
		}
	}
}
