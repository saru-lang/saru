package kernel

import (
	"math"
	"math/big"
)

// word is a float, which is known by its 64 bits.
type word struct{ bits uint64 }

// The names of what is computed of floats. A verifier that uses them says the same of each: that
// "float" and "float.ofBits" give the float with the bits, "float.bits" gives these back, a float
// has a place in the line of all numbers, which is said below, and what the laws wholePartIsLeft
// and wholeIsRounded of std/builtin/f64 take for granted of the processor.
const (
	floatWith    = "float"
	floatOfBits  = "float.ofBits"
	floatBits    = "float.bits"
	floatIsValue = "float is a number"
	floatPlace   = "float place"
	floatOfInt   = "float."
	floatTrunc   = "float.trunc"
	floatNeg     = "float neg"
)

const (
	signOfFloat = uint64(1) << 63
	infinity    = 0x7ff << 52
)

// float computes a call of one of these, all with integers. It knows none for arithmetic, nor of what
// no program can ask, such as the float of a number that is no int. It says no if the call is none.
func (m *machine) float(t *Term, at *frame) (v any, is bool, err error) {
	switch t.Name {
	case floatWith, floatOfBits, floatOfInt:
	case floatBits, floatIsValue, floatPlace, floatTrunc, floatNeg:
	default:
		return nil, false, nil
	}
	if len(t.Args) != 1 {
		return nil, true, errOpen
	}
	given, err := m.value(t.Args[0], at)
	if err != nil {
		return nil, true, err
	}
	if n, ok := given.(*big.Int); ok {
		switch {
		case t.Name == floatOfInt && n.IsInt64():
			return word{floatNear(n)}, true, nil
		case (t.Name == floatWith || t.Name == floatOfBits) && n.IsUint64():
			return word{n.Uint64()}, true, nil
		}
		return nil, true, errOpen
	}
	x, ok := given.(word)
	if !ok {
		return nil, true, errOpen
	}
	size := x.bits &^ signOfFloat
	switch t.Name {
	case floatBits:
		return new(big.Int).SetUint64(x.bits), true, nil
	case floatIsValue:
		return size <= infinity, true, nil
	case floatPlace:
		place := new(big.Int).SetUint64(size)
		if x.bits >= signOfFloat {
			place.Neg(place)
		}
		return place, true, nil
	case floatNeg:
		if size <= infinity { // what becomes of the sign of a NaN is left open
			return word{x.bits ^ signOfFloat}, true, nil
		}
	case floatTrunc:
		return wholePart(x.bits), true, nil
	}
	return nil, true, errOpen
}

// floatNear gives the bits of the float that is nearest to n, and of two that are as near the even one.
func floatNear(n *big.Int) uint64 {
	size := new(big.Int).Abs(n)
	if size.Sign() == 0 {
		return 0
	}
	behind := size.BitLen() - 53 // how many bits there is no room for
	power := uint64(behind + 52 + 1023)
	digits := new(big.Int)
	if behind <= 0 {
		digits.Lsh(size, uint(-behind))
	} else {
		digits.Rsh(size, uint(behind))
		half := new(big.Int).Lsh(big.NewInt(1), uint(behind-1))
		rest := new(big.Int).Sub(size, new(big.Int).Lsh(digits, uint(behind)))
		if c := rest.Cmp(half); c > 0 || c == 0 && digits.Bit(0) == 1 {
			digits.Add(digits, big.NewInt(1)) // which may carry into the power, as it should
		}
	}
	bits := (power-1)<<52 + digits.Uint64()
	if n.Sign() < 0 {
		bits |= signOfFloat
	}
	return bits
}

// wholePart gives a float without what is behind its point, the last int on that side for what lies
// beyond, and 0 for a NaN.
func wholePart(bits uint64) *big.Int {
	size := bits &^ signOfFloat
	if size > infinity {
		return new(big.Int)
	}
	whole := new(big.Int)
	if power := int(size>>52) - 1023 - 52; size >= 0x43e<<52 {
		whole.SetUint64(math.MaxInt64)
		if bits >= signOfFloat {
			return big.NewInt(math.MinInt64)
		}
	} else if size>>52 > 0 { // all others are below 1
		whole.SetUint64(size&(1<<52-1) | 1<<52)
		if power >= 0 {
			whole.Lsh(whole, uint(power))
		} else {
			whole.Rsh(whole, uint(-power))
		}
	}
	if bits >= signOfFloat {
		whole.Neg(whole)
	}
	return whole
}
