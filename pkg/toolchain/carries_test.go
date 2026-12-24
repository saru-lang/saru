package toolchain

import (
	"encoding/binary"
	"math/bits"
	"math/rand/v2"
	"testing"
)

// Sums and differences whose carry goes on, in the ways that programs write it.
const carries = `
use std.encoding.binary

const word = 0x10000000000000000

type Pair(first: u64, second: u64)

fn plus(a: u64, b: u64, c: u64) -> Pair:
    ensure true
    s = (a + b) % word
    over: u64 = 1 if s < a else 0
    t = (s + c) % word
    more: u64 = 1 if t < c else 0
    return Pair(t, (over + more) % word)

fn minus(a: u64, b: u64, c: u64) -> Pair:
    ensure true
    s = (a - b) % word
    under: u64 = 1 if a < b else 0
    t = (s - c) % word
    more: u64 = 1 if s < c else 0
    return Pair(t, (more + under) % word)

fn onto(a: u64, b: u64, high: u64) -> Pair:
    ensure true
    s = (a + b) % word
    over: u64 = 1 if s < b else 0
    return Pair(s, (high + over) % word)

# The comparison is far from the sum, and of other numbers than it seems.
fn late(a: u64, b: u64, high: u64) -> Pair:
    ensure true
    s = (a + b) % word
    x = (high * 3) % word
    less: u64 = 1 if a < s else 0
    y = (x + less) % word
    t = (s - high) % word
    under: u64 = 1 if high < s else 0
    return Pair(y, (t + under) % word)

fn put(mut out: Bytes, p: Pair):
    ensure true
    for x in range(8):
        out.push((p.first >> 8 * x) % 256)
    for x in range(8):
        out.push((p.second >> 8 * x) % 256)

fn at(s: Bytes, i: int) -> u64:
    ensure true
    if i < 0 or i + 8 > len(s):
        return 0
    return binary.little64(s, i)

impl f(s: Bytes) -> Bytes:
    mut out: Bytes = []
    # Many numbers at once, so that some have no register.
    mut carry: u64 = 0
    mut borrow: u64 = 0
    for k in range(len(s) // 24):
        a = at(s, k * 24)
        b = at(s, k * 24 + 8)
        c = at(s, k * 24 + 16)
        put(mut out, plus(a, b, c))
        put(mut out, minus(a, b, c))
        put(mut out, onto(a, b, c))
        put(mut out, late(a, b, c))
        p = plus(a, b, carry)
        q = minus(a, b, borrow)
        carry = p.second
        borrow = q.second
        put(mut out, p)
        put(mut out, q)
    return out
`

func TestCarries(t *testing.T) {
	edges := []uint64{0, 1, 2, 1<<63 - 1, 1 << 63, 1<<64 - 2, 1<<64 - 1}
	var given [][3]uint64
	for _, a := range edges {
		for _, b := range edges {
			for _, c := range edges {
				given = append(given, [3]uint64{a, b, c})
			}
		}
	}
	r := rand.New(rand.NewPCG(3, 4))
	for range 500 {
		given = append(given, [3]uint64{r.Uint64(), r.Uint64(), r.Uint64()})
	}
	var in, want []byte
	put := func(a, b uint64) {
		want = binary.LittleEndian.AppendUint64(binary.LittleEndian.AppendUint64(want, a), b)
	}
	below := func(a, b uint64) uint64 {
		if a < b {
			return 1
		}
		return 0
	}
	var carry, borrow uint64
	for _, g := range given {
		a, b, c := g[0], g[1], g[2]
		for _, x := range g {
			in = binary.LittleEndian.AppendUint64(in, x)
		}
		s, over := bits.Add64(a, b, 0)
		x, more := bits.Add64(s, c, 0)
		put(x, over+more)
		d, under := bits.Sub64(a, b, 0)
		y, less := bits.Sub64(d, c, 0)
		put(y, under+less)
		put(s, c+over)
		put(c*3+below(a, s), s-c+below(c, s))
		x, more = bits.Add64(s, carry, 0)
		carry = over + more
		put(x, carry)
		y, less = bits.Sub64(d, borrow, 0)
		borrow = under + less
		put(y, borrow)
	}
	alike(t, carries, in, want)
}
