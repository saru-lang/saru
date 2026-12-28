package verify

import (
	"math"
	"math/big"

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

// The names of what proofs know of the order.
const (
	isNumeral = "float is a number"
	placed    = "float place"
)

// numeral says that t is no NaN.
func numeral(t *kernel.Term) *kernel.Term {
	if _, ok := literal(t); ok {
		return kernel.True() // no literal is one
	}
	return kernel.App(isNumeral, kernel.Bool, t)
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
	return kernel.App(placed, kernel.Int, t)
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
		if args[0].Op == kernel.OpApp && args[0].Name == "float" && e.Name == "bits" {
			return args[0].Args[0]
		}
		if from := args[0]; e.Name == "bits" && from.Op == kernel.OpApp && from.Name == "float.ofBits" {
			n := from.Args[0]
			return kernel.Ite(ranged(n, &core.Type{Kind: core.U64}), n, kernel.App("float.bits", kernel.Int, from))
		}
		return kernel.App("float."+e.Name, sortOf(e.Type), args...)
	}
	if e.Kind == core.Neg {
		if f, ok := literal(args[0]); ok {
			return kernel.App("float", real, kernel.BigNum(new(big.Int).SetUint64(math.Float64bits(-f))))
		}
	}
	if op := operations[e.Kind]; op != "" {
		return kernel.App("float "+op, real, args...)
	}
	return nil
}

// floats gives what is known of the bits of a float: they are a number of 64
// bits, each float has its own, and each such number is the bits of one. That a
// float has its own is said with a function that proofs know nothing else of,
// because with float.ofBits the two promises would call for each other for ever.
// A literal has the bits that it is written with, which a def asks for that is given one.
func floats() map[string]*kernel.Def {
	x, n := kernel.Var("x", real), kernel.Var("n", kernel.Int)
	word := &core.Type{Kind: core.U64}
	bits := kernel.App("float.bits", kernel.Int, x)
	own := kernel.Eq(kernel.App("float with the bits", real, bits), x)
	made := kernel.App("float.bits", kernel.Int, kernel.App("float.ofBits", real, n))
	written := kernel.App("float.bits", kernel.Int, kernel.App("float", real, n))
	least := kernel.BigNum(new(big.Int).Lsh(big.NewInt(1), 63)) // the bits of -0.0
	line := kernel.Ite(kernel.Lt(bits, least), bits, kernel.Sub(least, bits))
	most := kernel.BigNum(new(big.Int).SetUint64(math.Float64bits(math.Inf(1))))
	size := kernel.Mod(bits, least)
	return map[string]*kernel.Def{
		placed:         {Name: placed, Params: []*kernel.Term{x}, Sort: kernel.Int, Promise: kernel.Eq(kernel.App(placed, kernel.Int, x), line)},
		isNumeral:      {Name: isNumeral, Params: []*kernel.Term{x}, Sort: kernel.Bool, Promise: kernel.Iff(kernel.App(isNumeral, kernel.Bool, x), kernel.Le(size, most))},
		"float":        {Name: "float", Params: []*kernel.Term{n}, Sort: real, Promise: kernel.Implies(ranged(n, word), kernel.Eq(written, n))},
		"float.bits":   {Name: "float.bits", Params: []*kernel.Term{x}, Sort: kernel.Int, Promise: kernel.And(ranged(bits, word), own)},
		"float.ofBits": {Name: "float.ofBits", Params: []*kernel.Term{n}, Sort: real, Promise: kernel.Implies(ranged(n, word), kernel.Eq(made, n))},
	}
}
