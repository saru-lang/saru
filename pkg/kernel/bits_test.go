package kernel

import (
	"math/big"
	"math/rand"
	"testing"
)

// bitsBy gives a definition as std::math::bits has it, under some name.
func bitsBy(name string, atZero, atMinusOne, bit func(a, b *Term) *Term) *Def {
	a, b := Var("a", Int), Var("b", Int)
	more := App(name, Int, Div(a, Num(2)), Div(b, Num(2)))
	return &Def{Name: name, Params: []*Term{a, b}, Sort: Int, Body: Ite(Eq(a, Num(0)), atZero(a, b),
		Ite(Eq(a, Num(-1)), atMinusOne(a, b), Add(Mul(Num(2), more), Ite(bit(a, b), Num(1), Num(0)))))}
}

func powerOfTwo(least int64) *Def {
	n := Var("n", Int)
	return &Def{Name: "two", Params: []*Term{n}, Sort: Int, Body: Ite(Le(n, Num(0)), Num(least), Mul(Num(2), App("two", Int, Sub(n, Num(1)))))}
}

func theThree() []*Def {
	number := func(n int64) func(a, b *Term) *Term { return func(a, b *Term) *Term { return Num(n) } }
	other := func(a, b *Term) *Term { return b }
	odd := func(x *Term) *Term { return Eq(Mod(x, Num(2)), Num(1)) }
	return []*Def{
		bitsBy("both", number(0), other, func(a, b *Term) *Term { return And(odd(a), odd(b)) }),
		bitsBy("either", other, number(-1), func(a, b *Term) *Term { return Or(odd(a), odd(b)) }),
		bitsBy("differ", other, func(a, b *Term) *Term { return Sub(Num(-1), b) },
			func(a, b *Term) *Term { return Not(Eq(Mod(a, Num(2)), Mod(b, Num(2)))) }),
	}
}

// bitByBit computes a call by the definition alone.
func bitByBit(t *testing.T, d *Def, x ...*big.Int) *big.Int {
	t.Helper()
	args := make([]*Term, len(x))
	for i, n := range x {
		args[i] = BigNum(n)
	}
	m := &machine{env: &Env{Defs: map[string]*Def{d.Name: d}}, left: MaxSteps, bits: map[*Def]atOnce{d: nil}}
	v, err := m.value(App(d.Name, Int, args...), &frame{})
	if err != nil {
		t.Fatal(err)
	}
	return v.(*big.Int)
}

// What math/big gives for the bits of two numbers is what the definitions give.
func TestBitsAreAsDefined(t *testing.T) {
	r := rand.New(rand.NewSource(1))
	large := func() *big.Int {
		n := new(big.Int).Rand(r, new(big.Int).Lsh(big.NewInt(1), uint(1+r.Intn(300))))
		if r.Intn(2) == 0 {
			n.Neg(n)
		}
		return n
	}
	for _, d := range theThree() {
		compute := bitwise(d)
		if compute == nil {
			t.Fatalf("%s is not known by its body", d.Name)
		}
		same := func(x, y *big.Int) {
			if is, says := compute(x, y), bitByBit(t, d, x, y); is.Cmp(says) != 0 {
				t.Fatalf("%s(%s, %s) is %s, and its definition says %s", d.Name, x, y, is, says)
			}
		}
		for x := int64(-70); x <= 70; x++ {
			for y := int64(-70); y <= 70; y++ {
				same(big.NewInt(x), big.NewInt(y))
			}
		}
		for range 2000 {
			same(large(), large())
		}
		for _, k := range []uint{31, 32, 63, 64, 128} { // where a word ends
			for i := range int64(9) {
				at := new(big.Int).Lsh(big.NewInt(1), k)
				x, y := new(big.Int).Add(at, big.NewInt(i%3-1)), new(big.Int).Add(at, big.NewInt(i/3-1))
				same(x, y)
				same(new(big.Int).Neg(x), y)
				same(x, new(big.Int).Neg(y))
				same(new(big.Int).Neg(x), new(big.Int).Neg(y))
			}
		}
	}
}

func TestPowersOfTwoAreAsDefined(t *testing.T) {
	d := powerOfTwo(1)
	compute := bitwise(d)
	if compute == nil {
		t.Fatal("two is not known by its body")
	}
	for i := int64(-20); i <= 600; i++ {
		n := big.NewInt(i)
		if is, says := compute(n, n), bitByBit(t, d, n); is.Cmp(says) != 0 {
			t.Fatalf("two(%s) is %s, and its definition says %s", n, is, says)
		}
	}
	low := new(big.Int).Neg(new(big.Int).Lsh(big.NewInt(1), 64)) // and one, whose last word is positive
	low.Add(low, big.NewInt(5))
	if is := compute(low, low); is.Cmp(big.NewInt(1)) != 0 {
		t.Errorf("two(%s) is %s", low, is)
	}
	if is := compute(big.NewInt(maxBits+1), nil); is != nil {
		t.Errorf("a power with %d bits is computed", is.BitLen())
	}
	if bitwise(powerOfTwo(2)) != nil {
		t.Error("a definition that begins with 2 is taken for that of two")
	}
}

// Only the body counts: another name changes nothing, and another body with the same name is
// computed as it says.
func TestOnlyTheKnownBodiesAreComputedAtOnce(t *testing.T) {
	x, y := Var("x", Int), Var("y", Int)
	for _, d := range theThree() {
		renamed := *d
		renamed.Name = "mine"
		renamed.Params = []*Term{x, y}
		renamed.Body = d.Body.Subst(map[string]*Term{"a": x, "b": y})
		if bitwise(&renamed) != nil {
			t.Errorf("a body that calls %s and not itself is taken for it", d.Name)
		}
		for i, change := range []func(body *Term) *Term{
			func(body *Term) *Term { return Ite(body.Args[0], Num(5), body.Args[2]) },
			func(body *Term) *Term {
				inner := body.Args[2]
				return Ite(body.Args[0], body.Args[1], Ite(inner.Args[0], Num(5), inner.Args[2]))
			},
			func(body *Term) *Term {
				inner := body.Args[2]
				return Ite(body.Args[0], body.Args[1], Ite(inner.Args[0], inner.Args[1], Add(inner.Args[2], Num(1))))
			},
			func(body *Term) *Term { return body.Args[2] },
		} {
			other := *d
			other.Body = change(d.Body)
			if bitwise(&other) != nil {
				t.Errorf("change %d of %s is taken for it", i, d.Name)
			}
		}
		turned := *d
		turned.Params = []*Term{d.Params[1], d.Params[0]}
		if bitwise(&turned) != nil {
			t.Errorf("%s with its parameters turned round is taken for it", d.Name)
		}
	}
	own := bitsBy("bits.differ", func(a, b *Term) *Term { return b }, func(a, b *Term) *Term { return Num(-1) },
		func(a, b *Term) *Term { return Eq(Mod(a, Num(2)), Mod(b, Num(2))) })
	f, _, err := Value(&Env{Defs: map[string]*Def{own.Name: own}}, App(own.Name, Int, Num(5), Num(3)), MaxSteps)
	if err != nil || f.Key() != Eq(App(own.Name, Int, Num(5), Num(3)), BigNum(bitByBit(t, own, big.NewInt(5), big.NewInt(3)))).Key() {
		t.Errorf("it says %v, %v", f, err)
	}
}
