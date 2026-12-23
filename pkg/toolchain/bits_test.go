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
        out.push(low >> 40 >> SIDE * 4)
        out.push(low >> 1 >> 2)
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

const longs = `
const WHOLE = 0x10000000000000000
const EVERY = 0xffffffffffffffff
struct Two { long: u64, short: u32 }
fn word_of(x: i64) -> u64 {
    let low: u64 = x & 0x7fffffffffffffff
    if x < 0 { return low | 0x8000000000000000 }
    return low
}
fn turn_long(x: u64, n: i64) -> u64 { return x >> n | (x << 64 - n) % WHOLE }
fn mix_long(x: u64, y: u64) -> u64 {
    return (x >> 14 | (x << 50) % WHOLE) ^ (y >> 41 | (y << 23) % WHOLE) ^ (EVERY - x) & y ^ (x ^ EVERY) & 0xff00ff00ff00ff00
}
fn show_long(mut out: [i64], x: u64) {
    out.push(x >> 32)
    out.push(x & 0xffffffff)
}
fn as_number(b: bool) -> i64 {
    if b { return 1 }
    return 0
}
fn longs(xs: [i64]) -> [i64] implements longs {
    let mut out: [i64] = []
    let mut every: [u64] = [EVERY, 0, 0x8000000000000000]
    let keys: view [u64] = [0x428a2f98d728ae22, 0xffffffffffffffff, 9]
    let mut last: u64 = keys[0]
    let mut pairs: [Two] = []
    for i in range(len(xs)) {
        let x = word_of(xs[i])
        every.push(x)
        pairs.push(Two((x * keys[1]) % WHOLE, x & 0xffffffff))
        show_long(mut out, (x + last) % WHOLE)
        show_long(mut out, (x - last) % WHOLE)
        show_long(mut out, (x * last + -x * 3 + (x << 9)) % WHOLE)
        show_long(mut out, x * last // WHOLE)
        show_long(mut out, x * keys[0] >> 64)
        show_long(mut out, x // 10)
        show_long(mut out, x % 10)
        show_long(mut out, x // (last // 2 + 1))
        show_long(mut out, x % (last | 1))
        show_long(mut out, x // 0x8000000000000000 + x % 0x4000000000000000)
        show_long(mut out, x >> 63)
        show_long(mut out, (x << i % 64) % WHOLE)
        show_long(mut out, mix_long(x, last))
        for n in range(1, 64) {
            show_long(mut out, turn_long(x, n))
        }
        out.push(as_number(x < last) + 2 * as_number(x <= last) + 4 * as_number(x == last) + 8 * as_number(x > 0x7fffffffffffffff) + 16 * as_number(x < 5 or x > EVERY - 5))
        if x < 0x8000000000000000 and x > last {
            let y: i64 = x
            out.push(y)
        }
        last = x
    }
    let mut sum: u64 = 0
    let mut largest: u64 = 0
    for i in range(len(every)) {
        sum = (sum + every[i]) % WHOLE
        if every[i] > largest {
            largest = every[i]
        }
        every[i] = every[i] ^ EVERY
    }
    show_long(mut out, sum)
    show_long(mut out, largest)
    for i in range(len(every)) {
        show_long(mut out, every[i])
    }
    for i in range(len(pairs)) {
        show_long(mut out, pairs[i].long)
        out.push(pairs[i].short)
    }
    return out
}
`

// The operators on bits do what the defs of std.math.bits say.
func TestBitsMeanWhatTheyAreSaidTo(t *testing.T) {
	spec, err := os.ReadFile("../../std/math/bits/bits.spec")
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
