package ir

import "slices"

// unroll writes out the rounds of a loop when it always has the same few. The
// code then knows where in memory each round works, so that what one leaves
// for the next can stay in registers. It does so within other loops, where the
// time goes.
func (b *builder) unroll() {
	if b.skips("unroll") {
		return
	}
	const most, room = 8, 320
	done := map[*Block]bool{}
	for changed := true; changed; {
		changed = false
		for _, l := range b.nests() {
			if done[l.head] || l.head.Depth < 2 {
				continue
			}
			done[l.head] = true
			n := b.induct(l)
			if n == nil {
				continue
			}
			size := 0
			for x := range l.blocks {
				size += len(x.Values)
			}
			if t := n.always(); t > 0 && t <= most && t*int64(size) <= room && !n.wide() {
				n.lay(int(t))
				b.clean()
				b.renumber()
				b.clean()
				changed = true
				break
			}
		}
	}
	b.hoist()
	b.forward()
	b.renumber()
	b.clean()
}

// wide says that the loop does work on vectors.
func (n *induction) wide() bool {
	for x := range n.blocks {
		for _, v := range x.Values {
			if v.Lane != nil {
				return true
			}
		}
	}
	return false
}

// always gives how many rounds the loop has, if that is known, and otherwise 0.
func (n *induction) always() int64 {
	v := n.counted()
	if v == nil {
		return 0
	}
	at := slices.Index(n.head.Preds, n.before)
	// first gives what v is in the first round.
	var first func(v *Value) (int64, bool)
	first = func(v *Value) (int64, bool) {
		switch {
		case v.Op == Const:
			return v.Imm, true
		case n.outside(v):
			return 0, false
		case v.Op == Phi:
			a := v.Args[at]
			return a.Imm, a.Op == Const
		}
		x, ok := first(v.Args[0])
		y, ok2 := first(v.Args[1])
		if !ok || !ok2 {
			return 0, false
		}
		return compute(v.Op, x, y)
	}
	x, ok := first(v.Args[0])
	y, ok2 := first(v.Args[1])
	if !ok || !ok2 || x < -1<<40 || x > 1<<40 || y < -1<<40 || y > 1<<40 {
		return 0
	}
	// The two draw nearer by one after each round, and the first always runs.
	return 1 + max(0, y-x+truth(v.Op == Le))
}

// lay puts copies of the loop ahead of it for all rounds but the last.
func (n *induction) lay(times int) {
	start, back := slices.Index(n.head.Preds, n.before), slices.Index(n.head.Preds, n.latch)
	var blocks []*Block
	for _, x := range n.Blocks {
		if n.blocks[x] {
			blocks = append(blocks, x)
		}
	}
	now := map[*Value]*Value{}
	for _, p := range n.head.Phis {
		now[p] = p.Args[start]
	}
	from := n.before
	for range times - 1 {
		places, copies := map[*Block]*Block{}, map[*Value]*Value{}
		for _, x := range blocks {
			y := n.block()
			y.sealed, y.Cold = true, x.Cold
			places[x] = y
			copied := func(vs []*Value) []*Value {
				var out []*Value
				for _, v := range vs {
					w := *v
					w.ID, w.Block = n.id(), y
					w.Args = slices.Clone(v.Args)
					copies[v] = &w
					out = append(out, &w)
				}
				return out
			}
			if x != n.head {
				y.Phis = copied(x.Phis)
			}
			y.Values = copied(x.Values)
		}
		for p, v := range now {
			copies[p] = v
		}
		swap := func(v *Value) *Value {
			if w := copies[v]; w != nil {
				return w
			}
			return v
		}
		for _, x := range blocks {
			y := places[x]
			for _, v := range append(y.Phis[:len(y.Phis):len(y.Phis)], y.Values...) {
				for i, a := range v.Args {
					v.Args[i] = swap(a)
				}
				if v.Mem != nil {
					v.Mem = swap(v.Mem)
				}
			}
			if x != n.head {
				for _, p := range x.Preds {
					y.Preds = append(y.Preds, places[p])
				}
			}
			if x != n.latch {
				for _, s := range x.Succs {
					y.Succs = append(y.Succs, places[s])
				}
				if x.If != nil {
					y.If = swap(x.If)
				}
			}
		}
		head := places[n.head]
		from.Succs, head.Preds = []*Block{head}, []*Block{from}
		from = places[n.latch]
		next := map[*Value]*Value{}
		for _, p := range n.head.Phis {
			next[p] = swap(p.Args[back])
		}
		now = next
	}
	from.Succs, n.head.Preds = []*Block{n.head}, []*Block{from}
	for _, p := range n.head.Phis {
		p.Args = []*Value{now[p]}
	}
	n.latch.If, n.latch.Succs = nil, n.latch.Succs[1:2:2]
}

// forward gives a load the word that was stored at its address just before, and
// drops a store that another one covers before anything reads it.
func (b *builder) forward() {
	// A list that moved to another field is found there by a load, which may have
	// given way to the address that it had before. So place asks what is known by
	// now. Otherwise the two would seem to be two lists.
	place := func(v *Value, at int) (*Value, int64) {
		p, off := find(v.Args[at]), v.Imm
		for p.Op == Add && p.Args[1].Op == Const {
			p, off = find(p.Args[0]), off+p.Args[1].Imm
		}
		return p, off
	}
	// apart says that the two touch no byte in common.
	apart := func(v *Value, at int, s *Value) bool {
		p, m := place(v, at)
		q, n := place(s, 1)
		if p == q {
			return m+int64(v.Size) <= n || n+int64(s.Size) <= m
		}
		return separate(p, q)
	}
	same := func(v *Value, at int, s *Value) bool {
		p, m := place(v, at)
		q, n := place(s, 1)
		return p == q && m == n && v.Size == s.Size
	}
	// before gives the store that made the state which a store changed, when
	// both are in one block with nothing between them that looks at memory.
	before := map[*Value]*Value{}
	for _, x := range b.Blocks {
		var last *Value
		for _, v := range x.Values {
			if v.Op == Store {
				if last != nil {
					before[v] = last
				}
				last = v
			} else if v.ordered() || v.Op == Load && v.Mem == nil {
				last = nil
			}
		}
	}
	read := map[*Value]bool{}
	for _, x := range b.Blocks {
		for _, v := range x.Values {
			if v.Op != Load || v.Mem == nil {
				continue
			}
			for s := v.Mem; s.Op == Store; s = before[s] {
				if v.Size == 8 && same(v, 0, s) {
					v.same = find(s.Args[0])
					break
				}
				if !apart(v, 0, s) || before[s] == nil {
					break
				}
				v.Mem = before[s]
			}
			if v.same == nil {
				read[v.Mem] = true
			}
		}
	}
	b.rewrite()
	// What a new element is filled with is stored without a new state, so a load
	// that reads it can name an older one. Where the load stands tells the truth.
	for _, x := range b.Blocks {
		for i := len(x.Values) - 1; i >= 0; i-- {
			v := x.Values[i]
			if v.Op != Store {
				continue
			}
			s := before[v]
			for j := i - 1; j >= 0 && s != nil && !read[s]; j-- {
				w := x.Values[j]
				if w.Op == Load && !apart(w, 0, v) {
					break
				}
				if w != s {
					continue
				}
				if s.same == nil && same(s, 1, v) {
					s.same = before[s]
				}
				s = before[s]
			}
		}
	}
	b.rewrite()
}
