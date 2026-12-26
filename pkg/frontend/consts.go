package frontend

import (
	"maps"
	"math"
	"math/big"
	"slices"
	"strconv"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// constants works out the constants that are a number or a text, written out or
// computed from numbers and other constants. These stand in the place of their
// names. All others are made when something uses them.
func constants(order []*module) {
	f := &folder{done: map[*core.Expr]bool{}, at: map[*core.Expr]bool{}}
	for _, m := range order {
		for _, n := range slices.Sorted(maps.Keys(m.consts)) {
			f.constant(m, n)
		}
	}
}

type folder struct{ done, at map[*core.Expr]bool }

func (f *folder) constant(m *module, name string) *core.Expr {
	e := m.consts[name]
	switch {
	case m.made[name] != nil:
		return nil
	case f.done[e] || e.Kind == core.Truth && m.typed[name] == nil:
		return e
	}
	if f.at[e] {
		core.Fail(e.Pos, "constant", "%s is made from itself", core.ConstantNamed(name))
	}
	f.at[e] = true
	out := f.fold(m, e)
	if t := m.typed[name]; out == nil || t != nil && !(out.Kind == core.Num && t == word64 && t.Has(out.Num) || out.Kind == core.Real && t == float || out.Kind == core.Text && t == ownBytes) {
		m.made[name] = &constant{mod: m, name: name, is: e, typed: t}
		return nil
	}
	if out.Kind == core.Text && m.typed[name] != nil {
		is := *out // the declaration says what it is, and no place does
		is.Index, out = byteText, &is
	}
	f.done[out], m.consts[name] = true, out
	return out
}

// fold gives the number or the text that e is, or nil if it is something else.
func (f *folder) fold(m *module, e *core.Expr) *core.Expr {
	switch e.Kind {
	case core.Num, core.Real, core.Text:
		return e
	case core.Var:
		if m.consts[e.Name] == nil {
			return nil
		}
		if promising(e.Pos) && !promising(m.consts[e.Name].Pos) {
			core.Fail(e.Pos, "weakened-spec", "a promise cannot use %s, which another file than %s declares", e.Name, specFile)
		}
		return f.constant(m, e.Name)
	case core.Field:
		of := m.seen[e.Args[0].Name]
		if e.Args[0].Kind != core.Var || of == nil || of.consts[e.Name] == nil {
			return nil
		}
		if shown, declared := of.open[e.Name]; !shown {
			if declared {
				core.Fail(e.Pos, "private", "only the module %s can use %s; it has no pub", of.prefix, e.Name)
			}
			core.Fail(e.Pos, "private", "%s of the module %s does not declare %s, so other modules cannot use it", specFile, of.prefix, e.Name)
		}
		return f.constant(of, e.Name)
	case core.Neg, core.Add, core.Sub, core.Mul, core.Div, core.Mod, core.BitAnd, core.BitOr, core.BitXor, core.Shl, core.Shr:
	default:
		return nil
	}
	args := make([]*core.Expr, len(e.Args))
	for i, a := range e.Args {
		args[i] = f.fold(m, a)
		if args[i] == nil || args[i].Kind != args[0].Kind || args[i].Kind == core.Text || args[i].Kind == core.Truth {
			return nil
		}
	}
	if args[0].Kind == core.Real {
		return folded(e, args)
	}
	out := node(core.Num, e.Pos)
	out.Num = new(big.Int)
	x, y := args[0].Num, args[len(args)-1].Num
	switch e.Kind {
	case core.Neg:
		out.Num.Neg(x)
	case core.Add:
		out.Num.Add(x, y)
	case core.Sub:
		out.Num.Sub(x, y)
	case core.Mul:
		out.Num.Mul(x, y)
	case core.Div, core.Mod:
		if e.Name == "/" {
			core.Fail(e.Pos, "type", "/ divides f64; write // for whole numbers")
		}
		if y.Sign() <= 0 {
			core.Fail(e.Pos, "constant", "the divisor is %s, and has to be above 0", y)
		}
		if rest := new(big.Int); e.Kind == core.Div {
			out.Num.DivMod(x, y, rest)
		} else {
			rest.DivMod(x, y, out.Num)
		}
	case core.BitAnd:
		out.Num.And(x, y)
	case core.BitOr:
		out.Num.Or(x, y)
	case core.BitXor:
		out.Num.Xor(x, y)
	case core.Shl, core.Shr:
		if y.Sign() < 0 || y.Cmp(big.NewInt(1<<16)) > 0 {
			core.Fail(e.Pos, "constant", "a shift by %s bits", y)
		}
		if e.Kind == core.Shl {
			out.Num.Lsh(x, uint(y.Int64()))
		} else {
			out.Num.Rsh(x, uint(y.Int64()))
		}
	}
	return out
}

// folded computes with floats as a program does, rounding after each step.
func folded(e *core.Expr, args []*core.Expr) *core.Expr {
	x, y := math.Float64frombits(args[0].Num.Uint64()), math.Float64frombits(args[len(args)-1].Num.Uint64())
	switch e.Kind {
	case core.Neg:
		x = -x
	case core.Add:
		x += y
	case core.Sub:
		x -= y
	case core.Mul:
		x *= y
	case core.Div:
		if e.Name != "/" {
			core.Fail(e.Pos, "type", "an f64 has no //; write / and f64.floor")
		}
		x /= y
	default:
		core.Fail(e.Pos, "type", "an f64 has no such operation")
	}
	if math.IsInf(x, 0) || math.IsNaN(x) {
		core.Fail(e.Pos, "constant", "this gives no number")
	}
	out := node(core.Real, e.Pos)
	out.Num = new(big.Int).SetUint64(math.Float64bits(x))
	if out.Name = strconv.FormatFloat(x, 'g', -1, 64); !strings.ContainsAny(out.Name, ".e") {
		out.Name += ".0"
	}
	return out
}
