package interp

import (
	"math"
	"math/big"

	"github.com/saru-lang/saru/pkg/core"
)

// There is one NaN that operations give. The processor is told to do the same.
var nan = math.Float64frombits(0x7FF8000000000000)

func FloatValue(f float64) *Value {
	if math.IsNaN(f) {
		f = nan
	}
	return &Value{Kind: core.Float, F: f}
}

// float computes an operation on floats, or gives nil when e means the same for
// every type.
func float(e *core.Expr, a []*Value) *Value {
	bits := func(n uint64) *Value { return &Value{Kind: core.Float, F: math.Float64frombits(n)} }
	switch e.Kind {
	case core.Real:
		return bits(e.Num.Uint64())
	case core.Neg:
		return bits(math.Float64bits(a[0].F) ^ 1<<63)
	case core.Add:
		return FloatValue(a[0].F + a[1].F)
	case core.Sub:
		return FloatValue(a[0].F - a[1].F)
	case core.Mul:
		return FloatValue(float64(a[0].F * a[1].F))
	case core.Div:
		return FloatValue(a[0].F / a[1].F)
	case core.Lt:
		return BoolValue(a[0].F < a[1].F)
	case core.Le:
		return BoolValue(a[0].F <= a[1].F)
	case core.Math:
	default:
		return nil
	}
	switch e.Name {
	case "":
		f, _ := new(big.Float).SetInt(a[0].I).Float64()
		return FloatValue(f)
	case "abs":
		return bits(math.Float64bits(a[0].F) &^ (1 << 63))
	case "sqrt":
		return FloatValue(math.Sqrt(a[0].F))
	case "floor":
		return FloatValue(math.Floor(a[0].F))
	case "ceil":
		return FloatValue(math.Ceil(a[0].F))
	case "fma":
		return FloatValue(math.FMA(a[0].F, a[1].F, a[2].F))
	case "isNan":
		return BoolValue(math.IsNaN(a[0].F))
	case "bits":
		return number(new(big.Int).SetUint64(math.Float64bits(a[0].F)))
	case "ofBits":
		// Only the lowest 64 bits of a number count.
		return bits(new(big.Int).And(a[0].I, new(big.Int).SetUint64(math.MaxUint64)).Uint64())
	}
	// trunc: what is too large gives the nearest i64, and NaN gives 0.
	switch f := a[0].F; {
	case math.IsNaN(f):
		return IntValue(0)
	case f >= 1<<63:
		return IntValue(math.MaxInt64)
	case f < -1<<63:
		return IntValue(math.MinInt64)
	default:
		return IntValue(int64(f))
	}
}
