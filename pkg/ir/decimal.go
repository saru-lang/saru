package ir

import "slices"

// tenfold gives the term t if v is 10*p + t.
func (n *induction) tenfold(v, p *Value) *Value {
	isTen := func(v *Value) bool {
		if v.Op == Mul {
			return v.Args[0] == p && isConst(v.Args[1], 10)
		}
		// 10*p is written as (p + 4*p) * 2.
		if v.Op != Shl || !isConst(v.Args[1], 1) {
			return false
		}
		five := v.Args[0]
		return five.Op == AddShl && five.Imm == 2 && five.Args[0] == p && five.Args[1] == p
	}
	if v.Op != Add {
		return nil
	}
	for i, a := range v.Args {
		if isTen(a) {
			return v.Args[1-i]
		}
	}
	return nil
}

// decimal reads up to 16 digits at once in a loop that reads a number.
func (n *induction) decimal() bool {
	count := n.counted()
	if count == nil || len(n.blocks) != 1 {
		return false
	}
	for _, v := range n.head.Values {
		if v.ordered() {
			return false
		}
	}
	var sum *Value
	for _, p := range n.head.Phis {
		if _, ok := n.steps[p]; !ok {
			if sum != nil {
				return false
			}
			sum = p
		}
	}
	if sum == nil || !isConst(n.first(sum), 0) {
		return false
	}
	// next(sum) is 10*sum + byte + off, added up in any order.
	next, off := n.next(sum), int64(0)
	v := next
	if v.Op == Add && v.Args[1].Op == Const {
		v, off = v.Args[0], v.Args[1].Imm
	}
	digit := n.tenfold(v, sum)
	if digit == nil {
		return false
	}
	if digit.Op == Add && digit.Args[1].Op == Const {
		digit, off = digit.Args[0], off+digit.Args[1].Imm
	}
	if digit.Op != Load || digit.Size != 1 || len(digit.Args) != 1 || !n.outside(digit.Mem) {
		return false
	}
	if d, ok := n.step(digit.Args[0]); !ok || d != 1 || !n.evenly(map[*Value]bool{next: true}) {
		return false
	}
	b := n.builder
	exit := n.latch.Succs[1]
	var later []*Value
	n.usedLater(func(v *Value, _ func(*Value)) {
		if !slices.Contains(later, v) {
			later = append(later, v)
			if v != next {
				n.start(v)
			}
		}
	})
	t := n.rounds(count)
	at := n.start(digit.Args[0])
	b.cur = n.before
	at = b.op(Add, at, b.num(digit.Imm))
	few := b.op(Le, t, b.num(16))
	fast, slow := b.block(), b.block()
	n.before.Succs, n.before.If = []*Block{fast, slow}, few
	fast.Preds, slow.Preds = []*Block{n.before}, []*Block{n.before}
	slow.Succs = []*Block{n.head}
	n.head.Preds[slices.Index(n.head.Preds, n.before)] = slow
	b.cur = fast
	r := b.emit(Decimal, 0, t, at)
	if off != 0 {
		r = b.op(Add, r, b.op(Mul, b.emit(Repunit, 0, t), b.num(off)))
	}
	last := b.op(Sub, t, b.num(1))
	ends := map[*Value]*Value{next: r}
	for _, v := range later {
		if v != next {
			ends[v] = n.after(v, last)
		}
	}
	link(fast, exit)
	from := slices.Index(exit.Preds, n.latch)
	for _, p := range exit.Phis {
		v := p.Args[from]
		if w := ends[v]; w != nil {
			v = w
		}
		p.Args = append(p.Args, v)
	}
	b.fresh()
	b.rewrite()
	b.dominators()
	for _, v := range later {
		b.mend(moved{v, map[*Block]*Value{v.Block: v, fast: ends[v]}})
	}
	return true
}
