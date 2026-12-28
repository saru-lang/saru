package kernel

import "math/big"

// Reduce drops the branches that conditions on numbers alone rule out, and gives the parts of
// what is put together instead of asking for them. The result means the same as t.
func Reduce(t *Term) *Term {
	r := reducer{map[*Term]*Term{}, map[*Term]verdict{}}
	return r.reduce(t)
}

// reducer remembers what it found out about each part of one term, because terms share
// their parts.
type reducer struct {
	reduced map[*Term]*Term
	truths  map[*Term]verdict
}

type verdict struct{ value, known bool }

func (r *reducer) reduce(t *Term) *Term {
	if t.Op == OpForall || len(t.Args) == 0 {
		return t
	}
	out, done := r.reduced[t]
	if !done {
		out = r.once(t)
		r.reduced[t] = out
	}
	return out
}

func (r *reducer) once(t *Term) *Term {
	if t.Op == OpIte {
		if yes, known := r.truth(t.Args[0]); known {
			if yes {
				return r.reduce(t.Args[1])
			}
			return r.reduce(t.Args[2])
		}
	}
	if t.Op == OpField {
		if part := partOf(r.reduce(t.Args[0]), t); part != nil {
			return part
		}
	}
	if t.Sort == Bool {
		if yes, known := r.truth(t); known {
			if yes {
				return True()
			}
			return False()
		}
	}
	args := make([]*Term, 0, len(t.Args))
	same := true
	for _, a := range t.Args {
		x := r.reduce(a)
		if t.Op == OpOr && x.Op == OpFalse || t.Op == OpAnd && x.Op == OpTrue {
			same = false
			continue
		}
		same = same && x == a
		args = append(args, x)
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

// partOf gives the part of a value that is put together which the field t asks for, or nil if the
// value has none of this place and sort. The term may be of a proof that nobody has looked at yet.
func partOf(of, t *Term) *Term {
	if of.Op != OpCon || of.Variant != t.Variant || t.Index < 0 || t.Index >= len(of.Args) || of.Args[t.Index].Sort != t.Sort {
		return nil
	}
	return of.Args[t.Index]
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
func (r *reducer) truth(t *Term) (value, known bool) {
	switch t.Op {
	case OpTrue, OpFalse:
		return t.Op == OpTrue, true
	case OpNot, OpAnd, OpOr:
		v, done := r.truths[t]
		if !done {
			v.value, v.known = r.decide(t)
			r.truths[t] = v
		}
		return v.value, v.known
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

func (r *reducer) decide(t *Term) (value, known bool) {
	if t.Op == OpNot {
		v, ok := r.truth(t.Args[0])
		return !v, ok
	}
	stop := t.Op == OpOr
	known = true
	for _, a := range t.Args {
		v, ok := r.truth(a)
		if ok && v == stop {
			return stop, true
		}
		known = known && ok
	}
	return !stop, known
}
