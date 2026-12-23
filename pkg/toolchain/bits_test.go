package toolchain

import (
	"math/rand"
	"os"
	"testing"

	"github.com/saltbo/attest/pkg/frontend"
	"github.com/saltbo/attest/pkg/interp"
	"github.com/saltbo/attest/std"
)

const mixed = `
const SIDE = 7
fn turn(x: u32, n: i64) -> u32 { return (x >> n | x << 32 - n) % 0x100000000 }
fn pick(xs: [u16], i: i64) -> u16 { return xs[i] }
fn mixed(xs: [i64]) -> [i64] implements mixed {
    let mut out: [i64] = []
    let mut last = 0x5a
    let mut small: [u32] = []
    let keys: view [u32] = [0x428a2f98, 0xffffffff, SIDE]
    let mut wide = [-1, 0x7fffffffffffffff, 3]
    let halves = [0.5, -2.25]
    out.push(float.trunc(halves[1] * 4.0) + pick([9, 8, 7], 1) + keys[0] + keys[1])
    wide[1] += -5
    out.append(wide)
    for i in range(len(xs)) {
        let x = xs[i]
        let y = x ^ last
        let low = x & 0x3fffffff
        let word = x & 0xffffffff
        out.push(y)
        out.push(x & last | y & -256)
        out.push(x | low ^ 5 & 6)
        out.push(low << SIDE + 1)
        out.push(low >> SIDE)
        out.push(low << i & 0xffff)
        out.push(low >> i)
        out.push(-1 - x ^ -1)
        for n in range(1, 32) {
            out.push(turn(word, n))
        }
        out.push(turn(word, 7) ^ turn(word, 18) ^ word >> 3)
        if x & 1 != 0 and (x ^ 1) & 2 == 0 {
            out.push(1)
        }
        if (x & 6) == 6 {
            out.push(2)
        }
        if x & low == low {
            out.push(3)
        }
        small.push(word)
        last = x
    }
    for i in range(len(small)) {
        small[i] = small[i] ^ 0xa5a5a5a5 & small[0]
    }
    for i in range(len(small)) {
        out.push(small[i])
    }
    let mut octets = "a loop over bytes that works on sixteen or more at a time".own()
    for i in range(len(octets)) {
        octets[i] = octets[i] ^ 0x5c & 0x7f | 0x80
    }
    for i in range(len(octets)) {
        out.push(octets[i])
    }
    return out
}
`

// The operators on bits do what the defs of std.bits say.
func TestBitsMeanWhatTheyAreSaidTo(t *testing.T) {
	spec, err := os.ReadFile("../../std/bits/bits.spec")
	if err != nil {
		t.Fatal(err)
	}
	prog, d := frontend.Load(&frontend.Package{Files: map[string]string{"bits.spec": string(spec) + `
law operators(a: int, b: int, n: int):
    require both(a, b) == (a & b) and either(a, b) == (a | b) and differ(a, b) == (a ^ b)
    require a << n == a * two(n) and a >> n == a // two(n)
    check True
`}}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	defer func(n int) { interp.Budget = n }(interp.Budget)
	interp.Budget *= 100
	r := rand.New(rand.NewSource(3))
	edge := []int64{0, -1, 1, -2, 1 << 62, -1 << 63, 1<<63 - 1, 0xffffffff}
	for i := range 2000 {
		a, b := int64(r.Uint64())>>r.Intn(64), int64(r.Uint64())>>r.Intn(64)
		if i < len(edge)*len(edge) {
			a, b = edge[i%len(edge)], edge[i/len(edge)]
		}
		n := r.Int63n(63)
		if ok, err := interp.Admits(prog, prog.Spec("operators"), []*interp.Value{interp.IntValue(a), interp.IntValue(b), interp.IntValue(n)}); !ok || err != nil {
			t.Fatalf("%d and %d, %d: %v", a, b, n, err)
		}
	}
}
