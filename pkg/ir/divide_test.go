package ir

import (
	"math"
	"math/rand/v2"
	"testing"
)

// What a division by a constant becomes gives the same as the division, for numbers at the
// limits and beside multiples, whatever the constant.
func TestWordsDividedByConstants(t *testing.T) {
	rnd := rand.New(rand.NewPCG(1, 2))
	bys := []uint64{math.MaxUint64, math.MaxUint64 - 1, 1<<63 + 1, 1 << 63, 1<<63 - 1, 10_000_000_000_000_000_000, 1_000_000_007}
	for by := range uint64(3000) {
		bys = append(bys, by+1)
	}
	for n := range 64 {
		bys = append(bys, 1<<n, max(uint64(1)<<n-1, 1), 1<<n+1)
	}
	for range 20000 {
		bys = append(bys, max(rnd.Uint64()>>rnd.IntN(64), 1))
	}
	forms := map[int]int{}
	for _, by := range bys {
		b := &builder{Func: &Func{}}
		b.cur = b.block()
		x, y := b.emit(Param, 0), b.num(int64(by))
		quotient, rest := b.op(Udiv, x, y), b.op(Umod, x, y)
		forms[len(b.cur.Values)]++
		for _, v := range b.cur.Values {
			if v.Op == Div || v.Op == Mod || v.Op == Udiv || v.Op == Umod {
				t.Fatalf("a division by %d is left", by)
			}
		}
		many := math.MaxUint64 / by
		numbers := []uint64{0, 1, math.MaxUint64, math.MaxUint64 - 1, 1 << 63, 1<<63 - 1, 1<<63 + 1}
		for _, k := range []uint64{1, 2, many / 2, many - 1, many, rnd.Uint64N(many) + 1, rnd.Uint64N(many) + 1} {
			numbers = append(numbers, k*by-1, k*by, k*by+1)
		}
		for _, n := range numbers {
			if q, r := uint64(eval(quotient, int64(n))), uint64(eval(rest, int64(n))); q != n/by || r != n%by {
				t.Fatalf("%d by %d is %d and %d are left, not %d and %d", n, by, q, r, n/by, n%by)
			}
		}
	}
	if len(forms) < 4 {
		t.Errorf("only these forms are tried: %v", forms)
	}
}
