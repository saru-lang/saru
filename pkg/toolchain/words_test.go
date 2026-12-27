package toolchain

import (
	"fmt"
	"os"
	"path/filepath"
	"testing"

	"github.com/saru-lang/saru/pkg/native"
)

// Words that are read at places next to each other share most of their bytes,
// and of some only the lower half is asked for.
func TestWordsThatOverlap(t *testing.T) {
	t.Parallel()
	dir := write(t, map[string]string{"spec.sa": `fn run(s: bytes) -> int:
    ensure true
`, "run.sa": `use std::encoding::binary

impl run(s: bytes) -> int:
    mut x: u64 = 1
    mut i = 0
    while i + 9 <= len(s):
        invariant 0 <= i <= len(s)
        decreases len(s) - i
        a = binary.readLittle64(s, i)
        b = binary.readLittle64(s, i + 1)
        c = binary.readBig64(s, i)
        x = (x * 31 + a) % 0x10000000000000000
        if binary.readLittle32(s, i // 2) == a % 0x100000000:
            x = x ^ b
        else:
            x = (x * 7 + b + c % 0x100000000) % 0x10000000000000000
        i += 1
    return x >> 1
`})
	exe, file := filepath.Join(t.TempDir(), "run"), filepath.Join(t.TempDir(), "in")
	if r, err := Build(dir, "run", exe, native.Options{Target: tested(t)}); err != nil || !r.OK {
		t.Fatal(err, r)
	}
	s := make([]byte, 100)
	for i := range s {
		s[i] = byte(i*i*7 + i>>2)
	}
	if err := os.WriteFile(file, s, 0o644); err != nil {
		t.Fatal(err)
	}
	word := func(at, step int) (w uint64) {
		for k := range 8 {
			w |= uint64(s[at+k]) << (56*(1-step)/2 + 8*k*step)
		}
		return w
	}
	x := uint64(1)
	for i := 0; i+9 <= len(s); i++ {
		a, b, c := word(i, 1), word(i+1, 1), word(i, -1)
		x = x*31 + a
		if uint32(word(i/2, 1)) == uint32(a) {
			x ^= b
		} else {
			x = x*7 + b + c%(1<<32)
		}
	}
	if out, err := output(t, exe, file); err != nil || out != fmt.Sprintln(x>>1) {
		t.Errorf("%q, %v, not %d", out, err, x>>1)
	}
}
