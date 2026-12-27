package toolchain

import (
	"encoding/binary"
	"fmt"
	"math/rand"
	"os"
	"path/filepath"
	"testing"

	"github.com/saru-lang/saru/pkg/native"
)

// Products with constants that are all ones in parts, as the words of primes
// are, become shifts.
const productsCode = `use std::encoding::binary

const wide = 0x10000000000000000

impl run(s: bytes) -> int:
    mut sum: u64 = 7
    mut at = 0
    while at + 8 <= len(s):
        invariant 0 <= at <= len(s)
        decreases len(s) - at
        x = binary.readLittle64(s, at)
        sum = (sum * 31 + (x * 0xffffffffffffffff) % wide) % wide
        sum = (sum * 31 + (x * 0xfffffffffffffffe) % wide) % wide
        sum = (sum * 31 + (x * 0xffffffff00000000) % wide) % wide
        sum = (sum * 31 + (x * 0x8000000000000000) % wide) % wide
        sum = (sum * 31 + (x * 0xffffffff) % wide) % wide
        sum = (sum * 31 + (x * 0x7fffffffffffffff) % wide) % wide
        sum = (sum * 31 + (x * 0x1ff) % wide) % wide
        at += 8
    return sum >> 1
`

func TestProductsOfConstants(t *testing.T) {
	t.Parallel()
	dir := write(t, map[string]string{"spec.sa": "fn run(s: bytes) -> int:\n    ensure true\n", "run.sa": productsCode})
	r := rand.New(rand.NewSource(5))
	var s []byte
	sum := uint64(7)
	for range 500 {
		x := []uint64{0, 1, 1<<64 - 1, 1 << 63, 1<<32 - 1, r.Uint64(), r.Uint64()}[r.Intn(7)]
		s = binary.LittleEndian.AppendUint64(s, x)
		for _, c := range []uint64{1<<64 - 1, 1<<64 - 2, 0xffffffff00000000, 1 << 63, 1<<32 - 1, 1<<63 - 1, 0x1ff} {
			sum = sum*31 + x*c
		}
	}
	file := filepath.Join(t.TempDir(), "in")
	if err := os.WriteFile(file, s, 0o644); err != nil {
		t.Fatal(err)
	}
	exe := filepath.Join(t.TempDir(), "run")
	if r, err := Build(dir, "run", exe, native.Options{Target: tested(t)}); err != nil || !r.OK {
		t.Fatal(err, r)
	}
	if got, err := output(t, exe, file); err != nil || got != fmt.Sprintln(sum>>1) {
		t.Errorf("%v %s, not %d", err, got, sum>>1)
	}
}

// The upper half of a product is also what a function without a promise of its
// own gives, whose code then stands for its promise.
func TestUpperHalfWithoutAPromise(t *testing.T) {
	t.Parallel()
	const code = `fn word(n: int) -> u64:
    require 0 <= n < 1000
    return n + 1
fn small(x: u64) -> int:
    return x % 1001
fn upper(n: int) -> int:
    require 0 <= n < 999
    return small(word(n) * word(n + 1) >> 64)
impl h(n: int) -> int:
    return upper(n)
`
	r := check(t, map[string]string{
		"spec.sa": "fn h(n: int) -> int:\n    require 0 <= n < 999\n    ensure result >= 0\n",
		"a.sa":    code,
	})
	if len(r.Diagnostics) > 0 {
		t.Errorf("%+v", r.Diagnostics)
	}
}
