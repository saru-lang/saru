package ir

import "slices"

// thread leads the way from one choice straight to where it is known to end
// up. Code asks the same thing again and again once small functions are part
// of their callers: whether an index is in range, or a result means failure.
// With whole, only choices go that are known on every way to them, as those
// between the cases of what a function in place has just made.
func (b *builder) thread(whole bool) {
	if b.skips("thread") {
		return
	}
	b.fresh()
	b.settle()
	b.dominators()
	for budget := len(b.Blocks) + 50; budget > 0; {
		done := b.threadAll(whole, budget)
		if done == 0 {
			break
		}
		budget -= done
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

// threadAll goes over the blocks once and tells how many ways it has led, at
// most so many. Who dominates whom stays as it was before the first of them.
// That still says enough: a way that goes gives no block a new way in, and one
// around x takes from the blocks behind it nothing but x, which is split then.
func (b *builder) threadAll(whole bool, most int) int {
	done := 0
	for _, x := range b.Blocks {
		for done < most && !x.dead {
			led, sure := b.threadOne(x, whole)
			if led {
				done++
			}
			if !sure {
				return done
			}
			if !led {
				break
			}
		}
	}
	return done
}

// threadOne leads one way through x, if it can. It is no longer sure about the
// order of the blocks when only a loop may be left that nothing leads to.
func (b *builder) threadOne(x *Block, whole bool) (led, sure bool) {
	if x.If == nil || len(x.Values) > 12 {
		return false, true
	}
	if len(x.Preds) == 1 {
		if r, ok := b.known(find(x.If), x); ok {
			drop := x.Succs[r]
			x.If, x.Succs = nil, []*Block{x.Succs[1-r]}
			drop.cut(x, 0)
			return true, drop.reached()
		}
		return false, true
	}
	if slices.ContainsFunc(x.Preds, x.dominates) || slices.ContainsFunc(x.Values, (*Value).ordered) {
		return false, true
	}
	ways := make([]*Block, len(x.Preds))
	for i := range x.Preds {
		if r, ok := b.foreseen(x, i); ok {
			ways[i] = x.Succs[1-r]
		}
	}
	if whole && slices.Contains(ways, nil) {
		return false, true
	}
	if i := slices.IndexFunc(ways, func(y *Block) bool { return y != nil }); i >= 0 {
		b.detour(x, i, ways[i])
		return true, x.reached()
	}
	return false, true
}

// reached tells whether a way from the beginning still leads to x, one of whose
// ways is gone. Every block has a way in from one before it, except the first. If
// none leads to x, it goes, and whatever only x led to. False means that x may be
// a loop that nothing leads to.
func (x *Block) reached() bool {
	if slices.ContainsFunc(x.Preds, func(p *Block) bool { return p.order < x.order }) {
		return true
	}
	if len(x.Preds) > 0 {
		return false
	}
	after := x.Succs
	x.dead, x.Phis, x.Values, x.Succs, x.If, x.Out = true, nil, nil, nil, nil, nil
	for _, y := range after {
		y.cut(x, 0)
	}
	for _, y := range after {
		if !y.dead && !y.reached() {
			return false
		}
	}
	return true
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
	w := &Value{Op: v.Op, Ranged: v.Ranged, Args: []*Value{arriving(v.Args[0], x, i), arriving(v.Args[1], x, i)}}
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
	first := x
	for range 40 {
		// Not every way to first leads through a block that is split.
		if len(x.Preds) == 1 && x.Preds[0] != x && (x == first || !x.split) {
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
	case c.Ranged && (straight && given.Op == Lt && !holds || crossed && given.Op == Le && holds):
		// An index that is not below a length is out of range.
		return 0, true
	}
	return 0, false
}

// detour gives the i-th way into x a copy of x that goes on to y.
func (b *builder) detour(x *Block, i int, y *Block) {
	p := x.Preds[i]
	z := b.block()
	z.sealed, z.Cold = true, x.Cold
	z.idom, z.order, x.split = p, x.order, true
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
		names[s.v], places[s.v], s.v.moves = n, s.places, true
	}
	for _, u := range b.Blocks {
		for _, p := range u.Phis {
			if len(p.Args) != len(u.Preds) {
				continue
			}
			for k, a := range p.Args {
				if v := find(a); v.moves {
					n := names[v]
					p.Args[k] = b.readIn(n, u.Preds[k])
				}
			}
		}
		u.reads(func(at **Value) {
			v := find(*at)
			// In a place, the use comes before what is defined there, or speaks of it.
			if v.moves && places[v][u] == nil {
				*at = b.readIn(names[v], u)
			}
		})
	}
	for _, s := range all {
		s.v.moves = false
	}
	b.Func.lead()
}
