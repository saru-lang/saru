package ir

import "slices"

// A loop that parts a list compares each element with one that lies ahead of all that it
// writes. The list is the same, so only the places tell that the element stays as it is: they
// come from counters that begin behind it and never go down.

// steady gives the state of memory ahead of a loop for a load that reads the same there as in
// each round, or nil. It reads at the beginning of a round, and all that the loop writes are
// later elements of the same list.
func (l *loop) steady(v *Value, before *Block) *Value {
	mem := find(v.Mem)
	if mem.Op != Phi || mem.Block != l.head {
		return nil
	}
	for x := range l.blocks {
		for _, w := range x.Values {
			if w.Acts() && (w.Op != Store || !l.above(w, v)) {
				return nil
			}
		}
	}
	return find(mem.Args[slices.Index(l.head.Preds, before)])
}

// above says that a store writes to a later element of the list than a load reads.
func (l *loop) above(s, v *Value) bool {
	p, i, size := element(s.Args[1])
	q, j, same := element(v.Args[0])
	within := func(w *Value) bool { return w.Imm >= 0 && w.Imm+int64(w.Size) <= size }
	return p != nil && p == q && size == same && within(s) && within(v) && l.climbs(i, j, map[*Value]bool{})
}

// element reads an address as that of the element at i of what begins at p.
func element(v *Value) (p, i *Value, size int64) {
	if v = find(v); v.Op != Add {
		return nil, nil, 0
	}
	at := find(v.Args[1])
	if at.Op != Shl && at.Op != Mul || find(at.Args[1]).Op != Const {
		return find(v.Args[0]), at, 1 // of bytes, whose place is no product
	}
	if size = find(at.Args[1]).Imm; at.Op == Shl {
		size = 1 << (size & 63)
	}
	return find(v.Args[0]), find(at.Args[0]), size
}

// climbs says that v is above from, which the loop does not change. Both are places in a list,
// and v goes up by one at most in a step, so it would take 2^62 steps to begin again from below.
// Only phis of the loop are followed: one ahead of it can speak of what from was in an earlier
// round of a loop around this one.
func (l *loop) climbs(v, from *Value, seen map[*Value]bool) bool {
	if v = find(v); seen[v] {
		return true
	}
	if v == from {
		return false
	}
	switch v.Op {
	case Phi:
		if !l.blocks[v.Block] {
			return false
		}
		seen[v] = true
		return !slices.ContainsFunc(v.Args, func(a *Value) bool { return !l.climbs(a, from, seen) })
	case Select:
		return l.climbs(v.Args[1], from, seen) && l.climbs(v.Args[2], from, seen)
	case Add:
		if v.Size != 0 {
			return false
		}
		p, q := find(v.Args[0]), find(v.Args[1])
		one := q.Op == Const && q.Imm == 1
		return one && p == from || (one || q.Tests() || q.Op == Const && q.Imm == 0) && l.climbs(p, from, seen)
	}
	return false
}
