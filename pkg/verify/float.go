package verify

import (
	"math"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/kernel"
)

// Proofs know of an operation on floats only that it gives one result, so code
// is right when it computes what its spec says, step by step. They know the
// order of floats: every float that is a number has a place in line, which is
// an integer, and one is less than another if its place is.
const real kernel.Sort = "float"

var operations = map[core.Kind]string{core.Add: "+", core.Sub: "-", core.Mul: "*", core.Div: "/", core.Neg: "neg"}

func literal(t *kernel.Term) (float64, bool) {
	if t.Op != kernel.OpApp || t.Name != "float" {
		return 0, false
	}
	return math.Float64frombits(t.Args[0].Num.Uint64()), true
}

// numeral says that t is no NaN.
func numeral(t *kernel.Term) *kernel.Term {
	if _, ok := literal(t); ok {
		return kernel.True() // no literal is one
	}
	return kernel.App("float is a number", kernel.Bool, t)
}

// place gives the place of t in the line of all numbers. Both zeros have one.
func place(t *kernel.Term) *kernel.Term {
	if f, ok := literal(t); ok {
		n := int64(math.Float64bits(math.Abs(f)))
		if f < 0 {
			n = -n
		}
		return kernel.Num(n)
	}
	return kernel.App("float place", kernel.Int, t)
}

// float gives the meaning of an operation on floats, or nil when e means the
// same for every type.
func float(e *core.Expr, args []*kernel.Term) *kernel.Term {
	switch e.Kind {
	case core.Real:
		return kernel.App("float", real, kernel.BigNum(e.Num))
	case core.Lt:
		return kernel.And(numeral(args[0]), numeral(args[1]), kernel.Lt(place(args[0]), place(args[1])))
	case core.Le:
		return kernel.And(numeral(args[0]), numeral(args[1]), kernel.Le(place(args[0]), place(args[1])))
	case core.Math:
		if e.Name == "isNan" {
			return kernel.Not(numeral(args[0]))
		}
		if from := args[0]; e.Name == "bits" && from.Op == kernel.OpApp && from.Name == "float.ofBits" {
			n := from.Args[0]
			return kernel.Ite(ranged(n, &core.Type{Kind: core.U64}), n, kernel.App("float.bits", kernel.Int, from))
		}
		return kernel.App("float."+e.Name, sortOf(e.Type), args...)
	}
	if op := operations[e.Kind]; op != "" {
		return kernel.App("float "+op, real, args...)
	}
	return nil
}

// floats gives what is known of the bits of a float: they are a number of 64
// bits, and each float has its own.
func floats() map[string]*kernel.Def {
	x := kernel.Var("x", real)
	bits := kernel.App("float.bits", kernel.Int, x)
	own := kernel.Eq(kernel.App("float.ofBits", real, bits), x)
	return map[string]*kernel.Def{"float.bits": {Name: "float.bits", Params: []*kernel.Term{x}, Sort: kernel.Int, Promise: kernel.And(ranged(bits, &core.Type{Kind: core.U64}), own)}}
}
