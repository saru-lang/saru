package kernel

import (
	"math"
	"math/big"
	"math/rand"
	"testing"
)

// What is computed of floats is what the processor at hand gives.
func TestFloatsAreThoseOfTheProcessor(t *testing.T) {
	const real Sort = "float"
	of := func(name string, sort Sort, a *Term) *Term {
		t.Helper()
		is, _, err := Value(&Env{}, App(name, sort, a), 1000)
		if err != nil {
			t.Fatalf("%s(%v): %v", name, a, err)
		}
		switch {
		case is.Op == OpEq:
			return is.Args[1]
		case is.Op == OpNot:
			return False()
		}
		return True()
	}
	word := func(f float64) *Term {
		return App("float", real, BigNum(new(big.Int).SetUint64(math.Float64bits(f))))
	}
	int64Of := func(x *Term) int64 { return x.Num.Int64() }
	r := rand.New(rand.NewSource(7))
	floats := []float64{0, math.Copysign(0, -1), 0.5, -0.5, 1, 1.5, -300, 1 << 52, 1<<53 - 1, 1 << 62, 0x1p63, -0x1p63, math.Nextafter(0x1p63, 0),
		math.MaxFloat64, math.SmallestNonzeroFloat64, 0x1p-1022, math.Inf(1), math.Inf(-1), math.NaN()}
	ints := []int64{0, 1, -1, math.MaxInt64, math.MinInt64, 1<<53 + 1, 1<<53 + 3, -(1<<53 + 1), 1<<62 + 1<<9, 1<<62 + 3<<9, 1<<54 - 1}
	for range 200000 {
		floats = append(floats, math.Float64frombits(r.Uint64()), math.Ldexp(r.Float64()-0.5, r.Intn(70)))
		ints = append(ints, int64(r.Uint64())>>r.Intn(64))
	}
	for i, n := range ints {
		if got := of("float.", real, Num(n)); got.Key() != word(float64(n)).Key() {
			t.Fatalf("the float of %d is %v, not %v", n, got, word(float64(n)))
		}
		if i > 20000 {
			ints = ints[:i]
			break
		}
	}
	for i, f := range floats {
		if i > 40000 {
			break
		}
		x := word(f)
		if got := of("float is a number", Bool, x).Op == OpTrue; got != !math.IsNaN(f) {
			t.Fatalf("%v is a number: %v", f, got)
		}
		if math.IsNaN(f) {
			if of("float.trunc", Int, x).Num.Sign() != 0 {
				t.Fatal("the whole part of a NaN")
			}
			if _, _, err := Value(&Env{}, App("float neg", real, x), 1000); err == nil {
				t.Fatal("the sign of a NaN is told")
			}
			continue
		}
		if got := of("float neg", real, x); got.Key() != word(-f).Key() {
			t.Fatalf("-(%v) is %v", f, got)
		}
		whole := int64(math.MaxInt64)
		if f < 0 {
			whole = math.MinInt64
		}
		if math.Abs(f) < 0x1p63 {
			whole = int64(f)
		}
		if got := int64Of(of("float.trunc", Int, x)); got != whole {
			t.Fatalf("the whole part of %v is %d, not %d", f, got, whole)
		}
		g := floats[r.Intn(len(floats))]
		if math.IsNaN(g) {
			continue
		}
		a, b := int64Of(of("float place", Int, x)), int64Of(of("float place", Int, word(g)))
		if (a < b) != (f < g) || (a <= b) != (f <= g) {
			t.Fatalf("%v and %v are at %d and %d", f, g, a, b)
		}
	}
	for _, bad := range []*Term{App("float", real, Num(-1)), App("float.ofBits", real, BigNum(new(big.Int).Lsh(big.NewInt(1), 64))),
		App("float.", real, BigNum(new(big.Int).Lsh(big.NewInt(1), 63))), App("float +", real, word(1), word(2)), App("float.trunc", Int, Num(3))} {
		if is, _, err := Value(&Env{}, bad, 1000); err == nil {
			t.Errorf("%v is told", is)
		}
	}
}
