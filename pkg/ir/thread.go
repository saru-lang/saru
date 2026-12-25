package ir

import "slices"

// thread leads the way from one choice straight to where it is known to end
// up. Code asks the same thing again and again once small functions are part
// of their callers: whether an index is in range, or a result means failure.
// With whole, only choices go that are known on every way to them, as those
// between the cases of what a function in place has just made.
func (b *builder) thread(whole bool) {
	b.fresh()
	b.settle()
	b.dominators()
	for budget := len(b.Blocks) + 50; budget > 0; budget-- {
		if !b.threadOne(whole) {
			break
		}
		b.dominators()
	}
	b.clean()
}

// fresh forgets the variables that the code was made from.
func (b *builder) fresh() {
	for _, x := range b.Blocks {
		x.defs, x.sealed, x.open = map[int]*Value{}, true, nil
	}
}

// settle finds the values that no block but their own uses. A value that a phi
// takes on the way out of its block counts as used there.
func (b *builder) settle() {
	for _, x := range b.Blocks {
		for _, vs := range [][]*Value{x.Phis, x.Values} {
			for _, v := range vs {
				v.near = true
			}
		}
	}
	for _, x := range b.Blocks {
		use := func(v *Value, from *Block) {
			if v = find(v); v.Block != from {
				v.near = false
			}
		}
		for _, p := range x.Phis {
			for i, a := range p.Args {
				use(a, x.Preds[i])
			}
		}
		x.reads(func(at **Value) { use(*at, x) })
	}
}

// reads shows every place in x, phis aside, that names a value.
func (x *Block) reads(visit func(at **Value)) {
	for _, v := range x.Values {
		for k := range v.Args {
			visit(&v.Args[k])
		}
		if v.Mem != nil {
			visit(&v.Mem)
		}
	}
	for k := range x.Out {
		visit(&x.Out[k])
	}
	if x.If != nil {
		visit(&x.If)
	}
}

func (b *builder) threadOne(whole bool) bool {
	for _, x := range b.Blocks {
		if x.If == nil || len(x.Values) > 12 {
			continue
		}
		if len(x.Preds) == 1 {
			if r, ok := b.known(find(x.If), x); ok {
				drop := x.Succs[r]
				x.If, x.Succs = nil, []*Block{x.Succs[1-r]}
				drop.cut(x, 0)
				return true
			}
			continue
		}
		if slices.ContainsFunc(x.Preds, x.dominates) || slices.ContainsFunc(x.Values, (*Value).ordered) {
			continue
		}
		ways := make([]*Block, len(x.Preds))
		for i := range x.Preds {
			if r, ok := b.foreseen(x, i); ok {
				ways[i] = x.Succs[1-r]
			}
		}
		if whole && slices.Contains(ways, nil) {
			continue
		}
		if i := slices.IndexFunc(ways, func(y *Block) bool { return y != nil }); i >= 0 {
			b.detour(x, i, ways[i])
			return true
		}
	}
	return false
}

// foreseen tells whether the choice of x is known when x is entered from its
// i-th predecessor.
func (b *builder) foreseen(x *Block, i int) (int64, bool) {
	p := x.Preds[i]
	if len(p.Succs) == 2 && p.Succs[0] == p.Succs[1] || p.order >= x.order {
		return 0, false
	}
	cond := arriving(find(x.If), x, i)
	if cond.Op == Const {
		return min(cond.Imm, 1), true
	}
	if r, ok := b.known(cond, p); ok {
		return r, true
	}
	return onEdge(cond, p, x)
}

// arriving gives what v is when x is entered from its i-th predecessor. The
// result need not be part of the code.
func arriving(v *Value, x *Block, i int) *Value {
	v = find(v)
	if v.Block != x || v.Op == Const {
		return v
	}
	if v.Op == Phi {
		return find(v.Args[i])
	}
	if v.Op < Add || v.Op > In || v.Op >= Neg && v.Op <= MulSub || v.Op == High {
		return v
	}
	w := &Value{Op: v.Op, Args: []*Value{arriving(v.Args[0], x, i), arriving(v.Args[1], x, i)}}
	if w.Args[0].Op == Const && w.Args[1].Op == Const {
		if n, ok := compute(v.Op, w.Args[0].Imm, w.Args[1].Imm); ok {
			return &Value{Op: Const, Imm: n}
		}
	}
	return w
}

// known tells whether a condition is true in x, from the choices that led
// there.
func (b *builder) known(c *Value, x *Block) (int64, bool) {
	for range 40 {
		if len(x.Preds) == 1 && x.Preds[0] != x {
			if r, ok := onEdge(c, x.Preds[0], x); ok {
				return r, true
			}
		}
		if x.idom == x || x.idom == nil {
			break
		}
		x = x.idom
	}
	return 0, false
}

// onEdge tells whether c is true when p has gone on to x.
func onEdge(c *Value, p, x *Block) (int64, bool) {
	if p.If == nil || p.Succs[0] == p.Succs[1] {
		return 0, false
	}
	return follows(c, find(p.If), p.Succs[0] == x)
}

func follows(c, given *Value, holds bool) (int64, bool) {
	if v := subject(given); v != nil && v == subject(c) {
		_, s, _ := members(given)
		_, t, _ := members(c)
		always, never := true, true
		for i := range s {
			if s[i] == holds {
				always, never = always && t[i], never && !t[i]
			}
		}
		return truth(always), always != never
	}
	// Both sides of an and hold if it does.
	if given.Op == And && holds || given.Op == Or && !holds {
		if isTruth(given) {
			for _, g := range given.Args {
				if r, ok := follows(c, g, holds); ok {
					return r, true
				}
			}
		}
		return 0, false
	}
	same := func(v, w *Value) bool { return v == w || v.Op == Const && w.Op == Const && v.Imm == w.Imm }
	if len(c.Args) != 2 || len(given.Args) != 2 {
		return 0, false
	}
	x, y, p, q := find(c.Args[0]), find(c.Args[1]), find(given.Args[0]), find(given.Args[1])
	straight, crossed := same(x, p) && same(y, q), same(x, q) && same(y, p)
	switch {
	case straight && c.Op == given.Op && (c == given || c.Tests() || c.Op == And || c.Op == Or || c.Op == Xor):
		// Two phis with the same operands may still differ, and so may what reads
		// memory or acts.
		return truth(holds), true
	case crossed && (c.Op == Lt && given.Op == Le || c.Op == Le && given.Op == Lt || c.Op == Ult && given.Op == Ule || c.Op == Ule && given.Op == Ult):
		return truth(!holds), true
	case straight && (c.Op == Eq && given.Op == Ne || c.Op == Ne && given.Op == Eq):
		return truth(!holds), true
	case straight && c.Op == Ult && given.Op == Lt && !holds:
		// What an index without a sign is compared to is never negative.
		return 0, true
	case crossed && c.Op == Ult && given.Op == Le && holds:
		return 0, true
	}
	return 0, false
}

// detour gives the i-th way into x a copy of x that goes on to y.
func (b *builder) detour(x *Block, i int, y *Block) {
	p := x.Preds[i]
	z := b.block()
	z.sealed, z.Cold = true, x.Cold
	copies := map[*Value]*Value{}
	swap := func(v *Value) *Value {
		v = find(v)
		if w := copies[v]; w != nil {
			return w
		}
		return v
	}
	for _, v := range x.Phis {
		copies[v] = find(v.Args[i])
		copies[v].near = false
	}
	b.cur = z
	for _, v := range x.Values {
		w := *v
		w.ID, w.Block, w.same = b.id(), z, nil
		w.Args = slices.Clone(v.Args)
		for k, a := range w.Args {
			w.Args[k] = swap(a)
		}
		if w.Mem != nil {
			w.Mem = swap(w.Mem)
		}
		z.Values = append(z.Values, &w)
		copies[v] = &w
	}
	at := slices.Index(y.Preds, x)
	for _, v := range y.Phis {
		v.Args = append(slices.Clone(v.Args), swap(v.Args[at]))
	}
	y.Preds = append(slices.Clone(y.Preds), z)
	z.Preds, z.Succs = []*Block{p}, []*Block{y}
	p.Succs[slices.Index(p.Succs, x)] = z
	x.removePred(i)
	// What x computed may now come from its copy instead.
	var far []moved
	for _, vs := range [][]*Value{x.Phis, x.Values} {
		for _, v := range vs {
			if !v.near {
				copies[v].near = false
				far = append(far, moved{v, map[*Block]*Value{x: v, z: copies[v]}})
			}
		}
	}
	b.mend(far...)
	for _, v := range x.Phis {
		if trivial(v) {
			find(v).near = false
		}
	}
}

// A moved value has another one in its place in some blocks.
type moved struct {
	v      *Value
	places map[*Block]*Value
}

// mend makes each use of a moved value, outside of its places, speak of the
// last of them on the way there.
func (b *builder) mend(all ...moved) {
	if len(all) == 0 {
		return
	}
	names := map[*Value]int{}
	places := map[*Value]map[*Block]*Value{}
	for _, s := range all {
		b.vars++
		n := b.vars
		if s.v.State {
			n = -n
		}
		for x, w := range s.places {
			x.defs[n] = w
		}
		names[s.v], places[s.v] = n, s.places
	}
	for _, u := range b.Blocks {
		for _, p := range u.Phis {
			if len(p.Args) != len(u.Preds) {
				continue
			}
			for k, a := range p.Args {
				if n := names[find(a)]; n != 0 {
					p.Args[k] = b.readIn(n, u.Preds[k])
				}
			}
		}
		u.reads(func(at **Value) {
			v := find(*at)
			// In a place, the use comes before what is defined there, or speaks of it.
			if n := names[v]; n != 0 && places[v][u] == nil {
				*at = b.readIn(n, u)
			}
		})
	}
}
