package prover

import (
	"math"
	"math/big"
	"math/bits"
)

// num is a rational number that takes no memory of its own while it is small.
type num struct {
	n, d int64 // d is positive, or 0 if big holds the value
	big  *big.Rat
}

func whole(n int64) num { return num{n: n, d: 1} }

func numOf(r *big.Rat) num {
	if r.Num().IsInt64() && r.Denom().IsInt64() && r.Num().Int64() != math.MinInt64 {
		return num{n: r.Num().Int64(), d: r.Denom().Int64()}
	}
	return num{big: r}
}

func numOfInt(n *big.Int) num {
	if n.IsInt64() && n.Int64() != math.MinInt64 {
		return whole(n.Int64())
	}
	return num{big: new(big.Rat).SetInt(n)}
}

func (a num) rat() *big.Rat {
	if a.d == 0 {
		return a.big
	}
	return big.NewRat(a.n, a.d)
}

func (a num) isInt() bool { return a.d == 1 || a.d == 0 && a.big.IsInt() }

func (a num) sign() int {
	switch {
	case a.d == 0:
		return a.big.Sign()
	case a.n > 0:
		return 1
	case a.n < 0:
		return -1
	}
	return 0
}

// times multiplies, unless the product is too large.
func times(a, b int64) (int64, bool) {
	hi, lo := bits.Mul64(uint64(max(a, -a)), uint64(max(b, -b)))
	if hi != 0 || lo > math.MaxInt64 {
		return 0, false
	}
	if (a < 0) != (b < 0) {
		return -int64(lo), true
	}
	return int64(lo), true
}

func gcd(a, b int64) int64 {
	a = max(a, -a)
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

func (a num) cmp(b num) int {
	if a.d != 0 && a.d == b.d {
		switch {
		case a.n < b.n:
			return -1
		case a.n > b.n:
			return 1
		}
		return 0
	}
	if a.d != 0 && b.d != 0 {
		x, ok := times(a.n, b.d)
		y, too := times(b.n, a.d)
		if ok && too {
			return whole(x).cmp(whole(y))
		}
	}
	return a.rat().Cmp(b.rat())
}

func (a num) add(b num) num {
	if a.d == 1 && b.d == 1 {
		if sum := a.n + b.n; (a.n < 0 != (b.n < 0) || sum < 0 == (a.n < 0)) && sum != math.MinInt64 {
			return num{n: sum, d: 1}
		}
	}
	if a.d != 0 && b.d != 0 {
		x, ok := times(a.n, b.d)
		y, too := times(b.n, a.d)
		d, three := times(a.d, b.d)
		if sum := x + y; ok && too && three && (x < 0 != (y < 0) || sum < 0 == (x < 0)) && sum != math.MinInt64 {
			if g := gcd(sum, d); g > 1 {
				return num{n: sum / g, d: d / g}
			}
			return num{n: sum, d: d}
		}
	}
	return numOf(new(big.Rat).Add(a.rat(), b.rat()))
}

func (a num) neg() num {
	if a.d != 0 {
		return num{n: -a.n, d: a.d}
	}
	return numOf(new(big.Rat).Neg(a.big))
}

func (a num) sub(b num) num { return a.add(b.neg()) }

func (a num) mul(b num) num {
	switch {
	case b.d == 1 && b.n == 1:
		return a
	case b.d == 1 && b.n == -1:
		return a.neg()
	case a.d == 1 && b.d == 1:
		if n, ok := times(a.n, b.n); ok {
			return num{n: n, d: 1}
		}
	}
	if a.d != 0 && b.d != 0 {
		g, h := max(1, gcd(a.n, b.d)), max(1, gcd(b.n, a.d))
		n, ok := times(a.n/g, b.n/h)
		d, too := times(a.d/h, b.d/g)
		if ok && too {
			return num{n: n, d: d}
		}
	}
	return numOf(new(big.Rat).Mul(a.rat(), b.rat()))
}

func (a num) inv() num {
	if a.d != 0 {
		if a.n < 0 {
			return num{n: -a.d, d: -a.n}
		}
		return num{n: a.d, d: a.n}
	}
	return numOf(new(big.Rat).Inv(a.big))
}

func (a num) abs() num {
	if a.sign() < 0 {
		return a.neg()
	}
	return a
}
