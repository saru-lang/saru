package toolchain

import (
	"fmt"
	"os"
	"path/filepath"
	"testing"

	"github.com/saru-lang/saru/pkg/native"
)

// A list that is filled with one value gets exactly the room it asked for, and
// the fill writes nothing past it: not into the list made after it either.
const fillsCode = `const p = 1000000007

impl run(s: Bytes) -> int:
    mut h = 7
    for n in range(80):
        invariant 0 <= h < p
        mut a: Bytes = []
        a.reserve(n + 1)
        mut b: Bytes = []
        b.reserve(n + 1)
        for _ in range(n + 1):
            b.push(3)
        a.push(5)
        for _ in range(n):
            a.push(200)
        h = mixBytes(mixBytes(h, a), b)
        mut c: List[u32] = []
        c.reserve(n + 1)
        mut d: List[u32] = []
        d.reserve(n + 1)
        for _ in range(n + 1):
            d.push(0x01020304)
        c.push(5)
        for _ in range(n):
            c.push(0xdeadbeef)
        h = mixWords(mixWords(h, c), d)
        mut e: List[u64] = []
        e.reserve(n + 1)
        mut f: List[u64] = []
        f.reserve(n + 1)
        for _ in range(n + 1):
            f.push(0x0102030405060708)
        e.push(5)
        for _ in range(n):
            e.push(0xfedcba9876543210)
        h = mixLongs(mixLongs(h, e), f)
    return h

fn mixBytes(h: int, a: Bytes) -> int:
    require 0 <= h < p
    ensure 0 <= result < p
    mut x = (h * 31 + len(a)) % p
    for i in range(len(a)):
        invariant 0 <= x < p
        x = (x * 31 + a[i]) % p
    return x

fn mixWords(h: int, a: List[u32]) -> int:
    require 0 <= h < p
    ensure 0 <= result < p
    mut x = (h * 31 + len(a)) % p
    for i in range(len(a)):
        invariant 0 <= x < p
        x = (x * 31 + a[i]) % p
    return x

fn mixLongs(h: int, a: List[u64]) -> int:
    require 0 <= h < p
    ensure 0 <= result < p
    mut x = (h * 31 + len(a)) % p
    for i in range(len(a)):
        invariant 0 <= x < p
        x = (x * 31 + a[i] % p) % p
    return x
`

func TestFillsWriteNoMore(t *testing.T) {
	t.Parallel()
	dir := write(t, map[string]string{"spec.sa": "fn run(s: Bytes) -> int:\n    ensure true\n", "run.sa": fillsCode})
	const p = 1000000007
	mix := func(h uint64, xs []uint64) uint64 {
		x := (h*31 + uint64(len(xs))) % p
		for _, v := range xs {
			x = (x*31 + v%p) % p
		}
		return x
	}
	list := func(n int, first, rest uint64) []uint64 {
		xs := []uint64{first}
		for range n {
			xs = append(xs, rest)
		}
		return xs
	}
	h := uint64(7)
	for n := range 80 {
		h = mix(mix(h, list(n, 5, 200)), list(n, 3, 3))
		h = mix(mix(h, list(n, 5, 0xdeadbeef)), list(n, 0x01020304, 0x01020304))
		h = mix(mix(h, list(n, 5, 0xfedcba9876543210)), list(n, 0x0102030405060708, 0x0102030405060708))
	}
	file := filepath.Join(t.TempDir(), "in")
	if err := os.WriteFile(file, nil, 0o644); err != nil {
		t.Fatal(err)
	}
	exe := filepath.Join(t.TempDir(), "run")
	if r, err := Build(dir, "run", exe, native.Options{Target: tested(t)}); err != nil || !r.OK {
		t.Fatal(err, r)
	}
	if got, err := output(t, exe, file); err != nil || got != fmt.Sprintln(h) {
		t.Errorf("%v %s, not %d", err, got, h)
	}
}
