package kernel

import "math/big"

// atOnce computes a function of one or two numbers. It gives nil for what is too large, and is
// nil itself where only the definition computes.
type atOnce func(x, y *big.Int) *big.Int

// bitwise says of a definition that it is exactly that of two to the power of a number, or that
// of &, | or ^, which go over the bits of two numbers one by one. It compares the whole body and
// takes nothing from the name.
//
// That math/big gives what the definition gives is taken as true: a number below zero has
// its sign in all the bits above, and to divide by two rounds down.
func bitwise(d *Def) atOnce {
	n := len(d.Params)
	if d.Sort != Int || d.Body.Op != OpIte || n < 1 || n > 2 || d.Params[0].Sort != Int || d.Params[n-1].Sort != Int {
		return nil
	}
	a, b, zero, one, two := d.Params[0], d.Params[n-1], Num(0), Num(1), Num(2)
	if n == 1 {
		if d.Body.Key() == Ite(Le(a, zero), one, Mul(two, App(d.Name, Int, Sub(a, one)))).Key() {
			return power
		}
		return nil
	}
	more := App(d.Name, Int, Div(a, two), Div(b, two))
	is := func(atZero, atMinusOne, bit *Term) bool {
		return a.Name != b.Name && d.Body.Key() == Ite(Eq(a, zero), atZero,
			Ite(Eq(a, Num(-1)), atMinusOne, Add(Mul(two, more), Ite(bit, one, zero)))).Key()
	}
	x, y := Mod(a, two), Mod(b, two)
	switch {
	case is(zero, b, And(Eq(x, one), Eq(y, one))):
		return func(x, y *big.Int) *big.Int { return new(big.Int).And(x, y) }
	case is(b, Num(-1), Or(Eq(x, one), Eq(y, one))):
		return func(x, y *big.Int) *big.Int { return new(big.Int).Or(x, y) }
	case is(b, Sub(Num(-1), b), Not(Eq(x, y))):
		return func(x, y *big.Int) *big.Int { return new(big.Int).Xor(x, y) }
	}
	return nil
}

func power(n, _ *big.Int) *big.Int {
	if n.Cmp(big.NewInt(maxBits)) > 0 {
		return nil
	}
	if n.Sign() <= 0 {
		return big.NewInt(1)
	}
	return new(big.Int).Lsh(big.NewInt(1), uint(n.Int64()))
}
