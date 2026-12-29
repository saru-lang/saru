package ir

import (
	"math/big"
	"slices"

	"github.com/saru-lang/saru/pkg/core"
)

// Division rounds down, which for a dividend below zero takes some steps more.
// The text of a function often tells that a dividend is never below zero. What
// is proved tells more, but the library is compiled without its proofs.

// signs knows the variables of a function that are never below zero, and those
// that keep the value they begin with.
type signs struct {
	prog  *core.Program
	never map[string]bool
	still map[string]bool
	half  map[string]bool // the variables of type u64 whose highest bit is never set
}

func (c *compiler) signsOf(f *core.Fn) *signs {
	if s := c.signs[f]; s != nil {
		return s
	}
	s := &signs{c.prog, map[string]bool{}, map[string]bool{}, map[string]bool{}}
	c.signs[f] = s
	for n, p := range f.Locals {
		s.still[n] = p.Mode != core.MutRef
		s.never[n] = p.Type.IsInt() && p.Mode == core.Own
		s.half[n] = p.Type.Kind == core.U64 && p.Mode == core.Own
	}
	for i, p := range f.Params {
		s.still[p.Name] = p.Mode != core.MutRef
		s.never[p.Name] = p.Type.IsInt() && p.Mode == core.Own && required(f, i)
		s.half[p.Name] = p.Type.Kind == core.U64 && p.Mode == core.Own && atMostHalf(f, i)
	}
	statements(f.Body, func(b *core.Stmt) {
		if b.Kind == core.Assign && !b.Ghost {
			s.still[core.Root(b.Place).Name] = false
		}
		for _, a := range b.Arms {
			for _, n := range a.Binds {
				s.never[n], s.half[n] = false, false
			}
		}
	}, func(e *core.Expr) {
		if e.Kind == core.Borrow && e.Mut {
			n := core.Root(e.Args[0]).Name
			s.still[n], s.never[n], s.half[n] = false, false, false
		}
	})
	// What is left is true if each new value is, given that the values before are.
	for again := true; again; {
		again = false
		statements(f.Body, func(b *core.Stmt) {
			n := b.Name
			if b.Kind == core.Assign && !b.Ghost && b.Place.Kind == core.Var {
				n = b.Place.Name
			} else if b.Kind != core.Let || b.Ghost || b.Later {
				return
			}
			if s.never[n] && !s.natural(b.Expr) {
				s.never[n], again = false, true
			}
			if s.half[n] && !s.halved(b.Expr) {
				s.half[n], again = false, true
			}
		}, func(e *core.Expr) {
			switch e.Kind {
			case core.All, core.Any, core.Each:
				if s.half[e.Name] {
					s.half[e.Name], again = false, true
				}
				if s.never[e.Name] && f.Locals[e.Name].Type.Narrow() == 0 && (e.Args[0].Type.IsSeq() || !s.natural(e.Args[0])) {
					s.never[e.Name], again = false, true
				}
			}
		})
	}
	return s
}

// halved says that e, which is no number below zero, is below 2^63.
func (s *signs) halved(e *core.Expr) bool {
	if e.Wraps {
		return false
	}
	if e.Type != nil && e.Type.IsInt() && e.Type.Kind != core.U64 {
		return true
	}
	most := func(e *core.Expr, n int64) bool { return e.Kind == core.Num && e.Num.Cmp(big.NewInt(n)) >= 0 }
	switch e.Kind {
	case core.Num:
		return e.Num.IsInt64()
	case core.Fit:
		return s.halved(e.Args[0])
	case core.Var:
		return s.half[e.Name]
	case core.Div:
		return s.halved(e.Args[0]) || most(e.Args[1], 2)
	case core.Shr:
		return s.halved(e.Args[0]) || most(e.Args[1], 1)
	case core.Mod:
		return s.halved(e.Args[0]) || s.halved(e.Args[1])
	case core.BitAnd:
		return s.halved(e.Args[0]) || s.halved(e.Args[1])
	case core.Cond:
		return s.halved(e.Args[1]) && s.halved(e.Args[2])
	}
	return false
}

// atMostHalf says that a function takes only numbers below 2^63 for a parameter.
func atMostHalf(f *core.Fn, param int) bool {
	of := f.Implements
	return bounded(f.Requires, isVar(f.Params[param].Name)) ||
		of != nil && param < len(of.Params) && bounded(of.Requires, isVar(of.Params[param].Name))
}

// bounded says that one of the facts puts what is meant below 2^63.
func bounded(facts []*core.Expr, meant func(e *core.Expr) bool) bool {
	return slices.ContainsFunc(facts, func(e *core.Expr) bool {
		switch e.Kind {
		case core.And:
			return bounded(e.Args, meant)
		case core.Le, core.Lt:
			return meant(e.Args[0]) && e.Args[1].Kind == core.Num && e.Args[1].Num.IsInt64()
		}
		return false
	})
}

// required says that a function takes no number below zero for a parameter.
func required(f *core.Fn, param int) bool {
	if positive(f.Requires, isVar(f.Params[param].Name)) {
		return true
	}
	of := f.Implements
	return of != nil && param < len(of.Params) && positive(of.Requires, isVar(of.Params[param].Name))
}

func isVar(name string) func(e *core.Expr) bool {
	return func(e *core.Expr) bool { return e.Kind == core.Var && e.Name == name }
}

// positive says that one of the facts puts what is meant at zero or above.
func positive(facts []*core.Expr, meant func(e *core.Expr) bool) bool {
	return slices.ContainsFunc(facts, func(e *core.Expr) bool {
		switch e.Kind {
		case core.And:
			return positive(e.Args, meant)
		case core.Le, core.Lt:
			return e.Args[0].Kind == core.Num && e.Args[0].Num.Sign() >= 0 && meant(e.Args[1])
		}
		return false
	})
}

// natural says that e is never below zero.
func (s *signs) natural(e *core.Expr) bool {
	if e.Type != nil && (e.Type.Kind == core.U64 || e.Type.Narrow() > 0) {
		return true
	}
	switch e.Kind {
	case core.Num:
		return e.Num.Sign() >= 0
	case core.Len, core.Mod, core.Hash:
		return true
	case core.Var:
		return s.never[e.Name]
	case core.Fit, core.Div, core.Shr:
		return s.natural(e.Args[0])
	case core.Add, core.Mul, core.BitOr:
		return s.natural(e.Args[0]) && s.natural(e.Args[1])
	case core.BitAnd:
		return s.natural(e.Args[0]) || s.natural(e.Args[1])
	case core.Cond:
		return s.natural(e.Args[1]) && s.natural(e.Args[2])
	case core.Call:
		f := s.prog.Fn(e.Name)
		is := isVar("result")
		return f != nil && (positive(f.Ensures, is) || f.Implements != nil && positive(f.Implements.Checks, is))
	case core.Field:
		// What always holds of a value may not hold while a method changes it.
		of := e.Args[0]
		if root := core.Root(e); root == nil || !s.still[root.Name] || of.Type.Kind != core.Named {
			return false
		}
		return positive(s.prog.Type(of.Type.Name).Always, func(x *core.Expr) bool {
			return x.Kind == core.Field && x.Name == e.Name && x.Args[0].Kind == core.Var && x.Args[0].Name == "self"
		})
	}
	return false
}

// divided gives the quotient or the rest of two words, rounded down, where the
// divisor is above zero.
func (l *lowering) divided(op Op, e *core.Expr, x, y *Value) *Value {
	if l.signsOf(l.fn).natural(e.Args[0]) {
		return l.op(op, x, y)
	}
	if y = find(y); y.Op == Const {
		if n, ok := power(y.Imm); ok && op == Div {
			return l.op(Asr, x, l.num(n))
		} else if ok {
			return l.op(And, x, l.num(y.Imm-1))
		}
	}
	// For x below zero, x // y is ^(^x // y), and ^x is not below zero.
	sign := l.op(Asr, x, l.num(63))
	q := l.op(Xor, l.op(Div, l.op(Xor, x, sign), y), sign)
	if op == Div {
		return q
	}
	return l.emit(MulSub, 0, q, y, x)
}
