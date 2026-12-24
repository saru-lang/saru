package kernel

import "math/big"

// Reduce drops the branches that conditions on numbers alone rule out. The
// result means the same as t.
func Reduce(t *Term) *Term {
	if t.Op == OpForall || len(t.Args) == 0 {
		return t
	}
	if t.Op == OpIte {
		if yes, known := truth(t.Args[0]); known {
			if yes {
				return Reduce(t.Args[1])
			}
			return Reduce(t.Args[2])
		}
	}
	if t.Sort == Bool {
		if yes, known := truth(t); known {
			if yes {
				return True()
			}
			return False()
		}
	}
	args := make([]*Term, 0, len(t.Args))
	same := true
	for _, a := range t.Args {
		r := Reduce(a)
		if t.Op == OpOr && r.Op == OpFalse || t.Op == OpAnd && r.Op == OpTrue {
			same = false
			continue
		}
		same = same && r == a
		args = append(args, r)
	}
	if same {
		return t
	}
	switch t.Op {
	case OpOr:
		return Or(args...)
	case OpAnd:
		return And(args...)
	}
	return &Term{Op: t.Op, Sort: t.Sort, Name: t.Name, Num: t.Num, Args: args, Variant: t.Variant, Index: t.Index}
}

// Constant gives the value of a term made of numbers alone, or nil.
func Constant(t *Term) *big.Int {
	if t.Sort != Int {
		return nil
	}
	if p := t.Poly(); len(p.Parts) == 0 {
		return p.Const
	}
	return nil
}

// truth decides a condition on numbers alone.
func truth(t *Term) (value, known bool) {
	switch t.Op {
	case OpTrue, OpFalse:
		return t.Op == OpTrue, true
	case OpNot:
		v, ok := truth(t.Args[0])
		return !v, ok
	case OpAnd, OpOr:
		stop := t.Op == OpOr
		known = true
		for _, a := range t.Args {
			v, ok := truth(a)
			if ok && v == stop {
				return stop, true
			}
			known = known && ok
		}
		return !stop, known
	case OpLe, OpEq:
		a, b := Constant(t.Args[0]), Constant(t.Args[1])
		if a == nil || b == nil {
			return false, false
		}
		if t.Op == OpEq {
			return a.Cmp(b) == 0, true
		}
		return a.Cmp(b) <= 0, true
	}
	return false, false
}
