package ir

import "slices"

// jam makes one pass over a sequence of several. A loop around a Map that
// changes the same elements in each round, such as one that adds up rows,
// reads and writes all of them each time. Here four rounds go over the elements
// together: each element still goes through the same steps in the same order,
// so the result is the same, but it stays in a register between them. That no
// round reads what another has written to other elements follows from the
// sequences being apart.
func (b *builder) jam() {
	seen := map[*Block]bool{}
	for changed := true; changed; {
		changed = false
		for _, l := range b.nests() {
			if seen[l.head] {
				continue
			}
			seen[l.head] = true
			if n := b.induct(l); n != nil && len(l.blocks) == 1 {
				if x := n.jam(); x != nil {
					seen[x] = true
					b.clean()
					changed = true
					break
				}
			}
		}
	}
}

// jam puts a loop ahead of this one that does the work of several of its rounds
// in each, and returns its block. This loop is left with one round or more.
func (n *induction) jam() *Block {
	count := n.counted()
	if count == nil {
		return nil
	}
	var work *Value
	for _, v := range n.head.Values {
		if v.Op == Map && v.Shift == words && work == nil {
			work = v
		} else if v.ordered() {
			return nil
		}
	}
	if work == nil || !n.outside(work.Args[0]) || !n.outside(work.Args[1]) {
		return nil
	}
	target := work.Args[1]
	l := &lanes{induction: n, stored: target}
	var state *Value
	for _, p := range n.head.Phis {
		if p.State && n.next(p) == work {
			state = p
		} else if _, ok := n.steps[p]; !ok || p.State {
			return nil
		}
	}
	// One of the bases is the target itself, and it is read once.
	bases, params := work.Args[2:2+work.Size], work.Args[2+work.Size:]
	own := slices.Index(bases, target)
	if own < 0 || slices.Contains(bases[own+1:], target) {
		return nil
	}
	reads := 0
	work.Lane.visit(func(x *Lane) {
		if x.Op == Load && x.N == own {
			reads++
		}
	})
	if reads != 1 || work.Lane.Size != 0 {
		return nil // what is stored in fewer bytes is not what was computed
	}
	for i, a := range bases {
		if i != own && !separate(target, a) {
			return nil
		}
	}
	// What the rounds need must be known ahead of them.
	steady := map[*Value]bool{}
	var known func(v *Value) bool
	known = func(v *Value) bool {
		if n.outside(v) || steady[v] {
			return true
		}
		if v.Op == Phi {
			_, ok := n.steps[v]
			return ok
		}
		if v.ordered() || v.Op == Load && !n.outside(v.Mem) && (state == nil || v.Mem != state || !l.apart(v)) || slices.ContainsFunc(v.Args, func(a *Value) bool { return !known(a) }) {
			return false
		}
		steady[v] = true
		return true
	}
	if slices.ContainsFunc(work.Args, func(a *Value) bool { return !known(a) }) {
		return nil
	}

	for times := 4; times > 1; times /= 2 {
		if body, more := work.Lane.repeat(times, own, bases, params, n.outside); body.fit(more, n.limits) {
			return n.ahead(work, state, count, body, more, times)
		}
	}
	return nil
}

// from says which argument of a Map an argument of the joined one is, and in
// which round.
type from struct{ arg, round int }

type needs struct{ bases, params []from }

func (x *Lane) visit(see func(*Lane)) {
	if x == nil {
		return
	}
	see(x)
	x.X.visit(see)
	x.Y.visit(see)
	x.Z.visit(see)
}

// Far says that a search with this Lane is worth more code for when it gets far. Two lists
// that are compared are seldom the same for long, and a long Lane is long as often as it is
// written out.
func (x *Lane) Far() bool {
	return x.Nodes() < 12 && !(x.Op == Eq && x.X.Op == Load && x.Y.Op == Load)
}

// Nodes counts the parts of a Lane.
func (x *Lane) Nodes() (n int) {
	x.visit(func(*Lane) { n++ })
	return n
}

// Same says that two Lanes compute the same.
func (x *Lane) Same(y *Lane) bool {
	if x == nil || y == nil {
		return x == y
	}
	return x.Op == y.Op && x.N == y.N && x.Size == y.Size && x.X.Same(y.X) && x.Y.Same(y.Y) && x.Z.Same(y.Z)
}

func (x *Lane) fit(n needs, limits Limits) bool {
	size := 0
	x.visit(func(*Lane) { size++ })
	return size <= 60 && x.Depth()+x.counts()+len(n.bases)+len(n.params) <= limits.Words && 2+len(n.bases)+len(n.params) <= 12 && 2+len(n.bases) <= limits.General
}

// repeat gives a Lane that does what x does so many times. The base own holds
// what the time before gave.
func (x *Lane) repeat(times, own int, bases, params []*Value, outside func(*Value) bool) (*Lane, needs) {
	n := needs{bases: []from{{own, 0}}}
	add := func(to *[]from, f from, vs []*Value) int {
		if outside(vs[f.arg]) {
			f.round = 0
		}
		at := slices.Index(*to, f)
		if at < 0 {
			at = len(*to)
			*to = append(*to, f)
		}
		return at
	}
	last := &Lane{Op: Load}
	for round := range times {
		var copied func(x *Lane) *Lane
		copied = func(x *Lane) *Lane {
			switch {
			case x == nil:
				return nil
			case x.Op == Load && x.N == own:
				return last
			case x.Op == Load:
				return &Lane{Op: Load, Size: x.Size, N: add(&n.bases, from{x.N, round}, bases)}
			case x.Op == Param:
				return &Lane{Op: Param, N: add(&n.params, from{x.N, round}, params)}
			}
			return &Lane{Op: x.Op, X: copied(x.X), Y: copied(x.Y), Z: copied(x.Z), N: x.N}
		}
		last = copied(x)
	}
	return last, n
}

func (n *induction) ahead(work, state, count *Value, body *Lane, more needs, times int) *Block {
	t := n.rounds(count)
	scale, _ := power(int64(times))
	q := n.op(Shr, n.op(Sub, t, n.num(1)), n.num(scale))
	x, enter, loop, join := n.before, n.block(), n.block(), n.block()
	enter.sealed, loop.sealed, join.sealed = true, true, true
	x.Succs = nil
	n.cur = x
	n.branch(n.op(Lt, n.num(0), q), enter, join)
	n.cur = enter
	zero := n.num(0)
	n.jump(loop)

	now := map[*Value]*Value{}
	phi := func(b *Block, isState bool) *Value {
		p := &Value{ID: n.id(), Op: Phi, State: isState, Block: b}
		b.Phis = append(b.Phis, p)
		return p
	}
	done := phi(loop, false)
	for _, p := range n.head.Phis {
		now[p] = phi(loop, p.State)
	}
	n.cur = loop
	// in gives what v is so many rounds later.
	copies := map[from]map[*Value]*Value{}
	var in func(v *Value, round int) *Value
	in = func(v *Value, round int) *Value {
		if n.outside(v) {
			return v
		}
		at := copies[from{0, round}]
		if at == nil {
			at = map[*Value]*Value{}
			copies[from{0, round}] = at
		}
		if c := at[v]; c != nil {
			return c
		}
		var c *Value
		if v.Op == Phi {
			c = n.op(Add, now[v], n.num(int64(round)*n.steps[v]))
		} else {
			var args []*Value
			for _, a := range v.Args {
				args = append(args, in(a, round))
			}
			c = n.emit(v.Op, v.Imm, args...)
			c.Sym, c.Size, c.Shift, c.Lane, c.Mem = v.Sym, v.Size, v.Shift, v.Lane, v.Mem
			if state != nil && v.Mem == state {
				c.Mem = now[state]
			}
		}
		at[v] = c
		return c
	}
	args := []*Value{work.Args[0], work.Args[1]}
	for _, f := range more.bases {
		args = append(args, in(work.Args[2+f.arg], f.round))
	}
	for _, f := range more.params {
		args = append(args, in(work.Args[2+work.Size+f.arg], f.round))
	}
	v := n.emit(Map, work.Imm, args...)
	v.Lane, v.Size, v.Shift, v.State = body, len(more.bases), words, true
	next := func(p *Value) *Value {
		if p.State {
			return v
		}
		return n.op(Add, now[p], n.num(int64(times)*n.steps[p]))
	}
	ends := map[*Value]*Value{}
	for _, p := range n.head.Phis {
		ends[p] = next(p)
	}
	again := n.op(Add, done, n.num(1))
	loop.If = n.op(Lt, again, q)
	link(loop, loop)
	link(loop, join)
	link(join, n.head)
	value := func(b *Block, p *Value, first, last *Value) {
		for _, q := range b.Preds {
			if q == loop {
				p.Args = append(p.Args, last)
			} else {
				p.Args = append(p.Args, first)
			}
		}
	}
	value(loop, done, zero, again)
	at := slices.Index(n.head.Preds, x)
	for _, p := range n.head.Phis {
		value(loop, now[p], p.Args[at], ends[p])
		out := phi(join, p.State)
		value(join, out, p.Args[at], ends[p])
		p.Args[at] = out
	}
	n.head.Preds = n.head.Preds[:len(n.head.Preds)-1]
	n.head.Preds[at] = join
	n.cur = nil
	return loop
}

// flatten runs a Map that is one side of a choice always, but for no rounds
// where it was not to run. A loop around it is then one block.
func (b *builder) flatten() {
	changed := false
	for _, x := range b.Blocks {
		if x.Depth == 0 || x.If == nil {
			continue
		}
		for side, y := range x.Succs {
			z := x.Succs[1-side]
			if y == z || len(y.Preds) != 1 || len(y.Phis) > 0 || len(y.Succs) != 1 || y.Succs[0] != z || len(z.Preds) != 2 {
				continue
			}
			var work *Value
			simple := true
			for _, v := range y.Values {
				if v.Op == Map && v.Shift == words && work == nil {
					work = v
				} else if v.ordered() || v.Op == Load || v.slow() {
					simple = false
				}
			}
			if work == nil || !simple {
				continue
			}
			b.cur = x
			zero, last := b.num(0), slices.Index(y.Values, work)
			choose := func(yes, no *Value) *Value {
				if side == 1 {
					yes, no = no, yes
				}
				return b.emit(Select, 0, x.If, yes, no)
			}
			for _, v := range y.Values {
				v.Block = x
			}
			x.Values = append(x.Values, y.Values[:last]...)
			work.Args = slices.Clone(work.Args)
			work.Args[0] = choose(work.Args[0], zero)
			x.Values = append(x.Values, y.Values[last:]...)
			from, around := slices.Index(z.Preds, y), slices.Index(z.Preds, x)
			for _, p := range z.Phis {
				if yes, no := p.Args[from], p.Args[around]; p.State && yes == work {
					p.Args[around] = yes
				} else if yes != no {
					p.Args[around] = choose(yes, no)
				}
			}
			x.If, x.Succs = nil, []*Block{z}
			z.removePred(from)
			y.Preds, y.Succs, y.Values = nil, nil, nil
			changed = true
			break
		}
	}
	if changed {
		b.clean()
	}
}
