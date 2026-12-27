package toolchain

import (
	"encoding/binary"
	"fmt"
	"math/big"
	"math/rand"
	"os"
	"path/filepath"
	"testing"

	"github.com/saru-lang/saru/pkg/native"
)

const carriesCode = `use std::encoding::binary

const wide = 0x10000000000000000

type Two(lo: u64, hi: u64)

fn plus(x: u64, y: u64, c: u64) -> Two:
    require c <= 1
    ensure result.hi <= 1
    s = (x + y) % wide
    one: u64 = 1 if s < x else 0
    lo = (s + c) % wide
    two: u64 = 1 if lo < s else 0
    proof:
        if one == 1:
            assert s == x + y - wide
    carry = one + two
    return Two(lo, carry)

fn less(x: u64, y: u64, b: u64) -> Two:
    require b <= 1
    ensure result.hi <= 1
    d = (x - y) % wide
    one: u64 = 1 if x < y else 0
    lo = (d - b) % wide
    two: u64 = 1 if d < b else 0
    proof:
        if x < y:
            assert d == x - y + wide
    borrow = one + two
    return Two(lo, borrow)

fn put(mut out: List[u64], a: u64, b: u64, c: u64, d: u64, e: u64):
    out.push(a)
    out.push(b)
    out.push(c)
    out.push(d)
    out.push(e)

fn mixed(before: u64, w: List[u64]) -> u64:
    mut sum = before
    for i in range(len(w)):
        sum = (sum * 0x100000001b3) % wide ^ w[i]
    return sum

impl run(s: bytes) -> int:
    mut sum: u64 = 7
    mut at = 0
    while at + 64 <= len(s):
        invariant 0 <= at <= len(s)
        decreases len(s) - at
        a = binary.readLittle64(s, at)
        b = binary.readLittle64(s, at + 8)
        c = binary.readLittle64(s, at + 16)
        d = binary.readLittle64(s, at + 24)
        e = binary.readLittle64(s, at + 32)
        f = binary.readLittle64(s, at + 40)
        g = binary.readLittle64(s, at + 48)
        h = binary.readLittle64(s, at + 56)
        mut out: List[u64] = []
        # Four words and the carry.
        p0 = plus(a, e, 0)
        p1 = plus(b, f, p0.hi)
        p2 = plus(c, g, p1.hi)
        p3 = plus(d, h, p2.hi)
        put(mut out, p0.lo, p1.lo, p2.lo, p3.lo, p3.hi)
        # The same with borrows, whose middle one is wanted too.
        m0 = less(a, e, 0)
        m1 = less(b, f, m0.hi)
        m2 = less(c, g, m1.hi)
        m3 = less(d, h, m2.hi)
        put(mut out, m0.lo, m1.lo, m2.lo, m3.lo, m3.hi + 2 * m1.hi)
        # A step that needs the word below it, so that the two cannot be neighbours.
        q0 = plus(a, b, 0)
        q1 = plus(q0.lo ^ c, d, q0.hi)
        q2 = plus(q1.lo * 3 % wide, q0.lo, q1.hi)
        put(mut out, q0.lo, q1.lo, q2.lo, q1.hi, q2.hi)
        # A borrow goes into a sum, a carry into a difference.
        r0 = less(a, b, 0)
        r1 = plus(c, d, r0.hi)
        r2 = less(e, f, r1.hi)
        r3 = plus(g, h, 1 if a < h else 0)
        put(mut out, r0.lo, r1.lo, r2.lo, r3.lo, r2.hi + 4 * r3.hi)
        # Constants, and words that are 0 or full.
        k0 = less(a, 0xffffffffffffffff, 0)
        k1 = less(b, 0xffffffff, k0.hi)
        k2 = less(c, 0, k1.hi)
        k3 = less(d, 0xffffffff00000001, k2.hi)
        put(mut out, k0.lo, k1.lo, k2.lo, k3.lo, k3.hi)
        j0 = plus(a, 1, 0)
        j1 = plus(b, 0, j0.hi)
        j2 = plus(c, 0xfffffffffffffffe, j1.hi)
        j3 = plus(0, 0, j2.hi)
        put(mut out, j0.lo, j1.lo, j2.lo, j3.lo, (j3.hi + e + j2.hi) % wide)
        # All of a number from itself.
        z0 = less(a, a, 0)
        z1 = less(b, b, k3.hi)
        z2 = plus(z1.lo, z1.lo, z1.hi)
        put(mut out, z0.lo, z0.hi, z1.lo, z1.hi, z2.lo)
        # The carry of one chain added to that of another, and to a word.
        u0 = plus(a, b, 0)
        u1 = plus(c, d, u0.hi)
        v0 = plus(e, f, 0)
        v1 = plus(g, h, v0.hi)
        put(mut out, u0.lo, u1.lo, v0.lo, v1.lo, u1.hi + v1.hi + (a >> 1))
        sum = mixed(sum, out)
        at += 8
    return sum >> 1
`

// Numbers of several words, whose carries the compiler leaves to the processor
// where it can.
func TestCarriesOfWords(t *testing.T) {
	t.Parallel()
	dir := write(t, map[string]string{"spec.sa": "fn run(s: bytes) -> int:\n    ensure true\n", "run.sa": carriesCode})
	r := rand.New(rand.NewSource(3))
	var s []byte
	for range 3000 {
		s = binary.LittleEndian.AppendUint64(s, []uint64{0, 1, 1<<64 - 1, 1<<64 - 2, 1<<32 - 1, 1 << 63, r.Uint64(), r.Uint64()}[r.Intn(8)])
	}
	file := filepath.Join(t.TempDir(), "in")
	if err := os.WriteFile(file, s, 0o644); err != nil {
		t.Fatal(err)
	}
	mask := new(big.Int).SetUint64(1<<64 - 1)
	split := func(n *big.Int) (lo, hi uint64) {
		return new(big.Int).And(n, mask).Uint64(), new(big.Int).Abs(new(big.Int).Rsh(n, 64)).Uint64()
	}
	num := func(x uint64) *big.Int { return new(big.Int).SetUint64(x) }
	plus := func(x, y, c uint64) (lo, hi uint64) {
		n := num(x)
		return split(n.Add(n, num(y)).Add(n, num(c)))
	}
	less := func(x, y, b uint64) (lo, hi uint64) {
		n := num(x)
		return split(n.Sub(n, num(y)).Sub(n, num(b)))
	}
	truth := func(b bool) uint64 {
		if b {
			return 1
		}
		return 0
	}
	sum := uint64(7)
	put := func(ws ...uint64) {
		for _, w := range ws {
			sum = sum*0x100000001b3 ^ w
		}
	}
	for at := 0; at+64 <= len(s); at += 8 {
		var w [8]uint64
		for i := range w {
			w[i] = binary.LittleEndian.Uint64(s[at+8*i:])
		}
		a, b, c, d, e, f, g, h := w[0], w[1], w[2], w[3], w[4], w[5], w[6], w[7]
		p0, x := plus(a, e, 0)
		p1, x := plus(b, f, x)
		p2, x := plus(c, g, x)
		p3, x := plus(d, h, x)
		put(p0, p1, p2, p3, x)
		m0, x := less(a, e, 0)
		m1, mid := less(b, f, x)
		m2, x := less(c, g, mid)
		m3, x := less(d, h, x)
		put(m0, m1, m2, m3, x+2*mid)
		q0, x := plus(a, b, 0)
		q1, x1 := plus(q0^c, d, x)
		q2, x2 := plus(q1*3, q0, x1)
		put(q0, q1, q2, x1, x2)
		r0, x := less(a, b, 0)
		r1, x := plus(c, d, x)
		r2, x := less(e, f, x)
		r3, y := plus(g, h, truth(a < h))
		put(r0, r1, r2, r3, x+4*y)
		k0, x := less(a, 1<<64-1, 0)
		k1, x := less(b, 1<<32-1, x)
		k2, x := less(c, 0, x)
		k3, k := less(d, 0xffffffff00000001, x)
		put(k0, k1, k2, k3, k)
		j0, x := plus(a, 1, 0)
		j1, x := plus(b, 0, x)
		j2, x := plus(c, 1<<64-2, x)
		put(j0, j1, j2, x, e+x)
		z1, x := less(b, b, k)
		z2, _ := plus(z1, z1, x)
		put(0, 0, z1, x, z2)
		u0, x := plus(a, b, 0)
		u1, x := plus(c, d, x)
		v0, y := plus(e, f, 0)
		v1, y := plus(g, h, y)
		put(u0, u1, v0, v1, x+y+a>>1)
	}
	for _, without := range [][]string{nil, {"carry"}, {"combine"}} {
		exe := filepath.Join(t.TempDir(), "run")
		if r, err := Build(dir, "run", exe, native.Options{Target: tested(t), Without: without}); err != nil || !r.OK {
			t.Fatal(err, r)
		}
		if got, err := output(t, exe, file); err != nil || got != fmt.Sprintln(sum>>1) {
			t.Errorf("without %v: %v %s, not %d", without, err, got, sum>>1)
		}
	}
}
