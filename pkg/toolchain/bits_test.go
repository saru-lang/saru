package toolchain

import (
	"math/rand"
	"os"
	"testing"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/interp"
	"github.com/saru-lang/saru/std"
)

const mixed = `
const side = 7
fn turn(x: u32, n: int) -> u32:
    return (x >> n | x << 32 - n) % 0x100000000
fn pick(xs: List[u16], i: int) -> u16:
    return xs[i]
impl mixed(xs: List[int]) -> List[int]:
    mut out: List[int] = []
    mut last = 0x5a
    mut small: List[u32] = []
    keys: view List[u32] = [0x428a2f98, 0xffffffff, side]
    mut wide = [-1, 0x7fffffffffffffff, 3]
    halves = [0.5, -2.25]
    out.push(f64.trunc(halves[1] * 4.0) + pick([9, 8, 7], 1) + keys[0] + keys[1])
    wide[1] += -5
    out.append(wide)
    for i in range(len(xs)):
        x = xs[i]
        y = x ^ last
        low = x & 0x3fffffff
        word = x & 0xffffffff
        out.push(y)
        out.push(x & last | y & -256)
        out.push(x | low ^ 5 & 6)
        out.push(low << side + 1)
        out.push(low >> side)
        out.push(low << i & 0xffff)
        out.push(low >> i)
        out.push(low >> 40 >> side * 4)
        out.push(low >> 1 >> 2)
        out.push(-1 - x ^ -1)
        for n in range(1, 32):
            out.push(turn(word, n))
        out.push(turn(word, 7) ^ turn(word, 18) ^ word >> 3)
        if x & 1 != 0 and (x ^ 1) & 2 == 0:
            out.push(1)
        if (x & 6) == 6:
            out.push(2)
        if x & low == low:
            out.push(3)
        small.push(word)
        last = x
    for i in range(len(small)):
        small[i] = small[i] ^ 0xa5a5a5a5 & small[0]
    for i in range(len(small)):
        out.push(small[i])
    mut octets: bytes = "a loop over bytes that works on sixteen or more at a time".clone()
    for i in range(len(octets)):
        octets[i] = octets[i] ^ 0x5c & 0x7f | 0x80
    for i in range(len(octets)):
        out.push(octets[i])
    return out
`

const longs = `
const whole = 0x10000000000000000
const whole64 = 0xffffffffffffffff
type Two(long: u64, short: u32)
fn wordOf(x: int) -> u64:
    low: u64 = x & 0x7fffffffffffffff
    if x < 0:
        return low | 0x8000000000000000
    return low
fn turnLong(x: u64, n: int) -> u64:
    return x >> n | (x << 64 - n) % whole
fn mixLong(x: u64, y: u64) -> u64:
    return (x >> 14 | (x << 50) % whole) ^ (y >> 41 | (y << 23) % whole) ^ (whole64 - x) & y ^ (x ^ whole64) & 0xff00ff00ff00ff00
fn showLong(mut out: List[int], x: u64):
    out.push(x >> 32)
    out.push(x & 0xffffffff)
fn asNumber(b: bool) -> int:
    if b:
        return 1
    return 0
impl longs(xs: List[int]) -> List[int]:
    mut out: List[int] = []
    mut every: List[u64] = [whole64, 0, 0x8000000000000000]
    keys: view List[u64] = [0x428a2f98d728ae22, 0xffffffffffffffff, 9]
    mut last: u64 = keys[0]
    mut pairs: List[Two] = []
    for i in range(len(xs)):
        x = wordOf(xs[i])
        every.push(x)
        pairs.push(Two((x * keys[1]) % whole, x & 0xffffffff))
        showLong(mut out, (x + last) % whole)
        showLong(mut out, (x - last) % whole)
        showLong(mut out, (x * last + -x * 3 + (x << 9)) % whole)
        showLong(mut out, x * last // whole)
        showLong(mut out, x * keys[0] >> 64)
        showLong(mut out, x // 10)
        showLong(mut out, x % 10)
        showLong(mut out, x // (last // 2 + 1))
        showLong(mut out, x % (last | 1))
        showLong(mut out, x // 0x8000000000000000 + x % 0x4000000000000000)
        showLong(mut out, x >> 63)
        showLong(mut out, (x << i % 64) % whole)
        showLong(mut out, mixLong(x, last))
        for n in range(1, 64):
            showLong(mut out, turnLong(x, n))
        out.push(asNumber(x < last) + 2 * asNumber(x <= last) + 4 * asNumber(x == last) + 8 * asNumber(x > 0x7fffffffffffffff) + 16 * asNumber(x < 5 or x > whole64 - 5))
        if x < 0x8000000000000000 and x > last:
            y: int = x
            out.push(y)
        last = x
    mut sum: u64 = 0
    mut largest: u64 = 0
    for i in range(len(every)):
        sum = (sum + every[i]) % whole
        if every[i] > largest:
            largest = every[i]
        every[i] = every[i] ^ whole64
    showLong(mut out, sum)
    showLong(mut out, largest)
    for i in range(len(every)):
        showLong(mut out, every[i])
    for i in range(len(pairs)):
        showLong(mut out, pairs[i].long)
        out.push(pairs[i].short)
    return out
`

// The operators on bits do what the defs of std::math::bits say.
func TestBitsMeanWhatTheyAreSaidTo(t *testing.T) {
	spec, err := os.ReadFile("../../std/math/bits/spec.sa")
	if err != nil {
		t.Fatal(err)
	}
	prog, d := frontend.Load(&frontend.Package{Files: map[string]string{"spec.sa": string(spec) + `
law operators(a: int, b: int, n: int):
    require both(a, b) == (a & b) and either(a, b) == (a | b) and differ(a, b) == (a ^ b)
    require a << n == a * two(n) and a >> n == a // two(n)
    ensure true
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
