package ir

import "slices"

// sift handles a loop that looks at every byte but does something only for a
// few. It finds out for 64 bytes at once which those are, and has the loop run
// for them alone.
//
// Every round it does run is run as before, tests and all, so what matters is
// only that no round is left out that would do something. A round may also end the
// loop, or the program, and then nothing says that the bytes behind it exist. So a
// Mask does not go on to another page behind a round that does something.
func (n *induction) sift() bool {
	end := n.latch.If
	if end == nil || n.latch.Succs[0] != n.head || n.latch == n.head || len(n.latch.Succs) != 2 {
		return false
	}
	limits, rest := n.bounds(end)
	if rest != nil || len(limits) != 1 {
		return false
	}
	for _, v := range n.latch.Values {
		if v.ordered() {
			return false
		}
	}
	// Phis that do not grow evenly must stay as they are in a quiet round.
	var kept []*Value
	for _, p := range n.head.Phis {
		if _, ok := n.steps[p]; !ok {
			kept = append(kept, p)
		}
	}
	if len(kept) == len(n.head.Phis) {
		return false
	}
	// picked says what the phis on the way are, which depends on the way.
	type picked map[*Value]*Value
	enter := func(x, from *Block, known picked) picked {
		out := picked{}
		for p, v := range known {
			out[p] = v
		}
		at := slices.Index(x.Preds, from)
		for _, p := range x.Phis {
			v := p.Args[at]
			if w := known[v]; w != nil {
				v = w
			}
			out[p] = v
		}
		return out
	}
	l := &lanes{induction: n}
	never, always := constant(0), constant(255)
	quiet := func(known picked) *Lane {
		out := always
		for _, p := range kept {
			v := n.next(p)
			if w := known[v]; w != nil {
				v = w
			}
			if v == p {
				continue
			}
			if v.Op != Select || v.Args[1] != p && v.Args[2] != p {
				return never
			}
			c := l.truth(v.Args[0])
			if c == nil || len(l.checks) > 0 {
				l.checks = nil
				return never
			}
			if v.Args[2] == p {
				c = l.node(Xor, c, constant(255))
			}
			if out != always {
				c = l.node(And, out, c)
			}
			out = c
		}
		return out
	}
	// goes gives which rounds come to the end quietly from x.
	var goes func(x *Block, known picked, depth int) *Lane
	goes = func(x *Block, known picked, depth int) *Lane {
		if depth > 8 || !n.blocks[x] || len(x.Succs) == 0 {
			return never
		}
		for _, v := range x.Values {
			if v.ordered() {
				return never
			}
		}
		to := func(i int) *Lane {
			now := enter(x.Succs[i], x, known)
			if x.Succs[i] == n.latch {
				return quiet(now)
			}
			return goes(x.Succs[i], now, depth+1)
		}
		if len(x.Succs) == 1 {
			return to(0)
		}
		yes, no := to(0), to(1)
		if yes == no {
			return yes
		}
		bases, params, checks := len(l.bases), len(l.params), len(l.checks)
		c := l.truth(x.If)
		if c == nil || len(l.checks) > checks {
			l.bases, l.params, l.checks = l.bases[:bases], l.params[:params], l.checks[:checks]
			return never
		}
		switch {
		case yes == always && no == never:
			return c
		case no == never:
			return l.node(And, c, yes)
		case yes == never && no == always:
			return l.node(Xor, c, constant(255))
		case yes == never:
			return l.node(And, l.node(Xor, c, constant(255)), no)
		case yes == always:
			return l.node(Or, c, no)
		}
		out := l.node(Select, c, yes)
		out.Z = no
		return out
	}
	body := goes(n.head, nil, 0)
	if body == always || body == never || len(l.bases) == 0 {
		return false
	}
	// Only bytes that every round reads are known to be there when it begins.
	for _, b := range l.bases {
		if b.Block != n.head {
			return false
		}
	}
	if body.Op == Xor && body.Y.Op == Const && body.Y.N == 255 {
		body = body.X
	} else {
		body = l.node(Xor, body, constant(255))
	}
	if !l.fits(body, 1) {
		return false
	}
	// The round after the last one for which the test holds runs too.
	covered := !slices.ContainsFunc(l.bases, func(b *Value) bool { return !n.covered(b, limits, 1) })
	t := n.rounds(end)
	b := n.builder
	before, head, latch, exit := n.before, n.head, n.latch, n.latch.Succs[1]
	mask := func(at, done *Value) *Value {
		// The bytes from round done on.
		args := []*Value{b.op(Sub, t, done)}
		for _, v := range l.bases {
			a := l.start(v.Args[0])
			b.cur = at.Block
			args = append(args, b.op(Add, b.op(Add, a, b.num(v.Imm)), done))
		}
		v := b.emit(Mask, 0, append(args, l.params...)...)
		v.Lane, v.Size = body, len(l.bases)
		if covered {
			v.Shift = Covered
		}
		return v
	}
	for _, v := range l.bases {
		l.start(v.Args[0]) // so that it is computed ahead of the loop
	}
	for _, p := range head.Phis {
		n.start(p)
	}
	// Which later uses must learn of the way out that finds nothing more?
	later := map[*Value]*Value{}
	ok := true
	n.usedLater(func(v *Value, _ func(*Value)) {
		_, even := n.step(v)
		switch p := v; {
		case even && !v.State:
			later[v] = nil
		case v.Op == Phi && v.Block == head:
			later[v] = p
		default:
			at := slices.IndexFunc(kept, func(p *Value) bool { return n.next(p) == v })
			if at < 0 {
				// It only matters where the last round leaves it.
				if v.Block != latch && !v.Block.dominates(latch) {
					return
				}
				ok = false
				return
			}
			later[v] = kept[at]
		}
	})
	if !ok {
		return false
	}
	order := make([]*Value, 0, len(later))
	for v, p := range later {
		if p == nil {
			n.start(v)
		}
		order = append(order, v)
	}
	slices.SortFunc(order, func(x, y *Value) int { return x.ID - y.ID })

	next, more, look, found, none := b.block(), b.block(), b.block(), b.block(), b.block()
	b.cur = before
	zero := b.num(0)
	first := mask(zero, zero)
	first.Block = before
	phi := func(x *Block, state bool, args ...*Value) *Value {
		v := &Value{ID: b.id(), Op: Phi, State: state, Block: x, Args: args}
		x.Phis = append(x.Phis, v)
		return v
	}
	// next comes ahead of each round. It has the place that the mask speaks
	// of and what is left of the mask.
	place, left := phi(next, false, zero), phi(next, false, first)
	now := map[*Value]*Value{}
	for _, p := range kept {
		now[p] = phi(next, p.State, n.first(p), n.next(p))
	}
	before.Succs = []*Block{next}
	next.Preds = []*Block{before, latch}
	b.cur = next
	next.If = b.op(Ne, left, zero)
	link(next, found)
	link(next, more)
	// more goes on to the next 64 rounds, as long as there are any.
	more.Preds = append(more.Preds, look)
	from := phi(more, false, place, nil)
	b.cur = more
	step := b.op(Add, from, b.num(64))
	from.Args[1] = step
	more.If = b.op(Lt, step, t)
	link(more, look)
	link(more, none)
	b.cur = look
	mark := b.num(0)
	fresh := mask(mark, step)
	look.If = b.op(Ne, fresh, zero)
	link(look, found)
	look.Succs = append(look.Succs, more)
	// found runs the round of the first bit.
	in, bits := phi(found, false, place, step), phi(found, false, left, fresh)
	b.cur = found
	at := b.op(Add, in, b.emit(Low, 0, bits))
	rest = b.op(And, bits, b.op(Add, bits, b.num(-1)))
	place.Args = append(place.Args, in)
	left.Args = append(left.Args, rest)
	for _, p := range head.Phis {
		if q := now[p]; q != nil {
			p.same = q
			continue
		}
		b.cur = found
		p.same = n.after(p, at)
	}
	head.Phis = nil
	head.Preds = nil
	link(found, head)
	latch.Succs[0] = next
	// none leaves the loop as its last round would.
	b.cur = none
	last := b.op(Sub, t, b.num(1))
	ends := map[*Value]*Value{}
	for _, v := range order {
		if p := later[v]; p != nil {
			ends[v] = now[p]
			continue
		}
		b.cur = none
		ends[v] = n.after(v, last)
	}
	b.cur = none
	link(none, exit)
	from1 := slices.Index(exit.Preds, latch)
	for _, p := range exit.Phis {
		v := p.Args[from1]
		if w := ends[v]; w != nil {
			v = w
		}
		p.Args = append(p.Args, v)
	}
	b.fresh()
	b.rewrite()
	b.dominators()
	for _, v := range order {
		if w := find(v); w.Block == found || v == w {
			b.mend(moved{w, map[*Block]*Value{w.Block: w, none: find(ends[v])}})
		}
	}
	return true
}
