package ir

import (
	"encoding/binary"
	"math/bits"
	"slices"
)

// Passes names the steps of Optimize that a program can do without, in the order
// in which they first run. A result that is wrong with one of them and right
// without it shows where to look for the mistake.
var Passes = []string{"renumber", "thread", "selects", "sets", "hoist", "vectorize", "unroll", "gather", "scatter", "narrow", "homes", "combine", "carry", "align"}

// skips says that a pass is to be left out, wherever it would run.
func (b *builder) skips(pass string) bool { return slices.Contains(b.limits.Without, pass) }

// Optimize makes the code of f shorter and faster without changing what it
// does, and puts its blocks in the order they are written out.
func Optimize(f *Func, limits Limits) {
	b := &builder{Func: f, limits: limits}
	b.fresh()
	before := b.ran()
	step := func(pass string, run func()) {
		run()
		b.same(before, pass)
	}
	step("clean", b.clean)
	step("renumber", b.renumber)
	step("clean", b.clean)
	step("thread", func() { b.thread(true) })
	step("selects", b.selects)
	step("sets", b.sets)
	step("clean", b.clean)
	step("hoist", b.hoist)
	step("renumber", b.renumber)
	step("clean", b.clean)
	step("vectorize", b.vectorize)
	step("thread", func() { b.thread(false) })
	step("renumber", b.renumber)
	step("clean", b.clean)
	step("unroll", b.unroll)
	step("gather", b.gather)
	step("scatter", b.scatter)
	was := b.meant()
	step("narrow", b.narrow)
	b.holds(was, "narrow")
	step("homes", b.homes)
	was = b.meant()
	step("combine", b.combine)
	step("chains", b.chains)
	step("carry", b.carry)
	b.holds(was, "combine, chains or carry")
	if limits.Loose {
		step("plain", b.plain)
	}
	step("sweep", b.sweep)
	step("arrange", b.arrange)
	b.lists, b.cased = nil, nil
	if Careful {
		if err := f.sound(); err != nil {
			panic(err)
		}
	}
}

// clean drops code that cannot be reached, phis with one value, and jumps that
// lead nowhere else.
func (b *builder) clean() {
	for changed := true; changed; {
		changed = false
		for _, x := range b.Blocks {
			if x.If != nil {
				if x.If = find(x.If); x.If.Op == Const {
					keep := x.Succs[1-min(x.If.Imm, 1)]
					drop := x.Succs[min(x.If.Imm, 1)]
					if keep == drop {
						drop.cut(x, 1)
					} else {
						drop.cut(x, 0)
					}
					x.If, x.Succs = nil, []*Block{keep}
				} else if x.If.Op == Xor && isConst(x.If.Args[1], 1) && isTruth(x.If) {
					x.If, x.Succs = x.If.Args[0], []*Block{x.Succs[1], x.Succs[0]}
				}
			}
		}
		order := b.walk()
		for _, x := range order {
			for i := len(x.Preds) - 1; i >= 0; i-- {
				if x.Preds[i].seen != b.walks {
					x.removePred(i)
				}
			}
		}
		b.Blocks = order
		for again := true; again; {
			again = false
			for _, x := range order {
				x.Phis = slices.DeleteFunc(x.Phis, func(p *Value) bool {
					if trivial(p) {
						again = true
					}
					return p.same != nil
				})
			}
		}
		for _, x := range order {
			// Join a block with the only one that follows it.
			for len(x.Succs) == 1 && x.Succs[0] != x && len(x.Succs[0].Preds) == 1 && x.Succs[0] != order[0] {
				y := x.Succs[0]
				for _, v := range y.Values {
					v.Block = x
				}
				x.Values = append(x.Values, y.Values...)
				x.facts = append(x.facts, y.facts...)
				x.Succs, x.If, x.Out = y.Succs, y.If, y.Out
				x.Cold = x.Cold || y.Cold
				for _, z := range y.Succs {
					for i, p := range z.Preds {
						if p == y {
							z.Preds[i] = x
						}
					}
				}
				y.Preds, y.Succs, y.Values, y.If = nil, nil, nil, nil
				changed = true
			}
		}
		rings(order)
		for _, x := range order {
			changed = b.skip(x) || changed
		}
		for _, x := range order {
			changed = x.idle() || changed
		}
	}
	b.rewrite()
	b.sweep()
}

// idle ends a choice that makes no difference.
func (x *Block) idle() bool {
	if x.If == nil {
		return false
	}
	var ends [2]*Block
	var at [2]int
	for i, y := range x.Succs {
		p := x
		if len(y.Preds) == 1 && len(y.Phis)+len(y.Values) == 0 && len(y.Succs) == 1 && y.Succs[0] != y {
			p, y = y, y.Succs[0]
		}
		ends[i], at[i] = y, slices.Index(y.Preds, p)
	}
	if ends[0] != ends[1] || at[0] == at[1] {
		return false
	}
	for _, p := range ends[0].Phis {
		if find(p.Args[at[0]]) != find(p.Args[at[1]]) {
			return false
		}
	}
	drop := x.Succs[1]
	x.If, x.Succs = nil, x.Succs[:1:1]
	drop.cut(x, 0)
	return true
}

// cut removes the n-th edge from p to x.
func (x *Block) cut(p *Block, n int) {
	for i, q := range x.Preds {
		if q == p {
			if n == 0 {
				x.removePred(i)
				return
			}
			n--
		}
	}
}

func (x *Block) removePred(i int) {
	x.Preds = slices.Delete(slices.Clone(x.Preds), i, i+1)
	for _, p := range x.Phis {
		p.Args = slices.Delete(slices.Clone(p.Args), i, i+1)
	}
}

// skip leads the blocks before an empty one straight to what follows it.
func (b *builder) skip(x *Block) bool {
	if len(x.Values) > 0 || len(x.Phis) > 0 || len(x.Succs) != 1 || x == b.Blocks[0] || x.Succs[0] == x || len(x.Preds) == 0 {
		return false
	}
	y := x.Succs[0]
	at := slices.Index(y.Preds, x)
	for _, p := range x.Preds {
		if slices.Contains(p.Succs, y) && len(y.Phis) > 0 {
			return false
		}
	}
	// Inside a loop and right before one, a block between a choice and what
	// other ways lead to as well stays, so that the choice has a place of its own.
	if len(x.Preds) > 0 && len(y.Preds) > 1 {
		for _, p := range x.Preds {
			if len(p.Succs) > 1 && inLoop(y, x) {
				return false
			}
		}
	}
	for k, p := range x.Preds {
		for i, s := range p.Succs {
			if s != x {
				continue
			}
			p.Succs[i] = y
			break
		}
		if k == 0 {
			y.Preds[at] = p
			continue
		}
		y.Preds = append(y.Preds, p)
		for _, phi := range y.Phis {
			phi.Args = append(phi.Args, phi.Args[at])
		}
	}
	x.Preds, x.Succs = nil, nil
	return true
}

// inLoop says whether a way leads from y back to it without x, which goes
// nowhere but to y. Such a way ends in another block that leads to y and that y
// leads to.
func inLoop(y, x *Block) bool {
	return slices.ContainsFunc(y.Preds, func(p *Block) bool { return p != x && p.ring == y.ring })
}

// rings gives all blocks that lead to each other the same ring. To lead the
// blocks before an empty one past it changes no ring.
func rings(blocks []*Block) {
	for _, x := range blocks {
		x.ring, x.low = 0, 0
	}
	n := 0
	var open []*Block
	var down func(x *Block)
	down = func(x *Block) {
		n++
		first := n
		x.low = first
		open = append(open, x)
		for _, y := range x.Succs {
			if y.ring != 0 {
				continue
			}
			if y.low == 0 {
				down(y)
			}
			x.low = min(x.low, y.low)
		}
		if x.low < first {
			return
		}
		for {
			y := open[len(open)-1]
			open = open[:len(open)-1]
			y.ring = first
			if y == x {
				return
			}
		}
	}
	for _, x := range blocks {
		if x.ring == 0 && len(x.Preds)+len(x.Succs) > 0 {
			down(x)
		}
	}
}

// walk lists the blocks so that each comes after those that lead to it, loops
// aside.
func (b *builder) walk() []*Block {
	order := make([]*Block, 0, len(b.Blocks))
	b.walks++
	var down func(x *Block)
	down = func(x *Block) {
		x.seen = b.walks
		for i := len(x.Succs) - 1; i >= 0; i-- {
			if x.Succs[i].seen != b.walks {
				down(x.Succs[i])
			}
		}
		order = append(order, x)
	}
	down(b.Blocks[0])
	slices.Reverse(order)
	for i, x := range order {
		x.order = i
	}
	return order
}

// rewrite makes every use speak of the value that took the place of another.
func (b *builder) rewrite() {
	for _, x := range b.Blocks {
		for _, v := range x.Phis {
			resolve(v)
		}
		x.Values = slices.DeleteFunc(x.Values, func(v *Value) bool { return v.same != nil })
		for _, v := range x.Values {
			resolve(v)
		}
		for i, v := range x.Out {
			x.Out[i] = find(v)
		}
		if x.If != nil {
			x.If = find(x.If)
		}
	}
}

func resolve(v *Value) {
	for i, a := range v.Args {
		v.Args[i] = find(a)
	}
	if v.Mem != nil {
		v.Mem = find(v.Mem)
	}
}

// Acts says that an instruction does more than give a value.
func (v *Value) Acts() bool {
	switch v.Op {
	case Store, Call, Free, Grow, Copy, Alloc, Map, Fill, Machine:
		return true
	case Weave: // which may only add up
		return v.State
	}
	return false
}

// ordered says that an instruction reads memory as it is at that moment, so
// that it has to stay where it is.
func (v *Value) ordered() bool {
	return v.Acts() || v.Op == Same || v.Op == Digest || v.Op == Scan || v.Op == Fold || v.Op == Weave || v.Op == Decimal || v.Op == Mask || v.Op == Result || v.Op == Param || v.Op == Start || v.Op == Phi
}

// sweep drops values that nothing uses, and counts the uses of the others.
func (b *builder) sweep() {
	b.sweeps++
	live := func(v *Value) bool { return v.swept == b.sweeps }
	todo := b.todo[:0]
	need := func(v *Value) {
		v.uses++
		if !live(v) {
			v.swept = b.sweeps
			todo = append(todo, v)
		}
	}
	for _, x := range b.Blocks {
		for _, vs := range [2][]*Value{x.Phis, x.Values} {
			for _, v := range vs {
				v.uses = 0
			}
		}
	}
	for _, x := range b.Blocks {
		for _, v := range x.Values {
			if v.Acts() && v.Op != Alloc || v.Op == Param {
				need(v)
			}
		}
		for _, v := range x.Out {
			need(v)
		}
		if x.If != nil {
			need(x.If)
		}
	}
	for len(todo) > 0 {
		v := todo[len(todo)-1]
		todo = todo[:len(todo)-1]
		for _, a := range v.Args {
			need(a)
		}
		// A state of memory matters only until the order of the code is set.
		if v.Mem != nil {
			need(v.Mem)
		}
	}
	b.todo = todo
	for _, x := range b.Blocks {
		dead := func(v *Value) bool { return !live(v) }
		x.Phis = slices.DeleteFunc(x.Phis, dead)
		x.Values = slices.DeleteFunc(x.Values, dead)
	}
}

// dominators finds for each block the last one that every way to it passes.
func (b *builder) dominators() {
	b.Blocks = b.walk()
	for _, x := range b.Blocks {
		x.idom, x.split = nil, false
		// What cannot be reached is not on any way.
		for i := len(x.Preds) - 1; i >= 0; i-- {
			if x.Preds[i].seen != b.walks {
				x.removePred(i)
			}
		}
	}
	b.Blocks[0].idom = b.Blocks[0]
	for changed := true; changed; {
		changed = false
		for _, x := range b.Blocks[1:] {
			var d *Block
			for _, p := range x.Preds {
				if p.idom == nil {
					continue
				}
				if d == nil {
					d = p
					continue
				}
				for e := p; e != d; {
					for e.order > d.order {
						e = e.idom
					}
					for d.order > e.order {
						d = d.idom
					}
				}
			}
			if x.idom != d {
				x.idom, changed = d, true
			}
		}
	}
}

func (x *Block) dominates(y *Block) bool {
	for y.order > x.order {
		y = y.idom
	}
	return x == y
}

// nested numbers the blocks so that over can tell at once what dominates tells
// step by step, until ways change.
func (b *builder) nested() {
	below := make([][]*Block, len(b.Blocks))
	for _, x := range b.Blocks[1:] {
		below[x.idom.order] = append(below[x.idom.order], x)
	}
	n := 0
	var down func(x *Block)
	down = func(x *Block) {
		n++
		x.first = n
		for _, y := range below[x.order] {
			down(y)
		}
		x.last = n
	}
	down(b.Blocks[0])
}

func (x *Block) over(y *Block) bool { return x.first <= y.first && y.first <= x.last }

// key says what a value computes.
type key struct {
	sym          string
	imm          int64
	x, y, z, mem int32 // the numbers of values
	size         int32
	op           Op
}

// hash puts a key among those that begin with the same number.
func (k *key) hash() uint64 {
	const odd = 0x9E3779B97F4A7C15
	h := uint64(k.imm)
	for _, n := range [3]uint64{uint64(k.x)<<32 | uint64(k.y), uint64(k.z)<<32 | uint64(k.mem), uint64(k.size)<<8 | uint64(k.op)} {
		h = (bits.RotateLeft64(h, 29) ^ n) * odd
	}
	for i := range len(k.sym) {
		h = (h ^ uint64(k.sym[i])) * odd
	}
	return h ^ h>>32
}

// A sighting is a value that renumber met, with the next one met whose key has the same
// place in the table; last is the last of those, for the first.
type sighting struct {
	v          *Value
	k          key
	next, last int32
}

// agrees says that a phi is the same constant on every way to it, though each way made its own.
// Whatever counts with it then counts with a constant, as the step of a loop.
func (v *Value) agrees() bool {
	return !v.State && len(v.Args) > 0 && !slices.ContainsFunc(v.Args, func(a *Value) bool { return a.Op != Const || a.Imm != v.Args[0].Imm })
}

// renumber computes everything once: code whose result is known on every way
// to it gives way to that result. What became simpler is simplified again.
func (b *builder) renumber() {
	if b.skips("renumber") {
		return
	}
	b.dominators()
	b.nested()
	// known holds, by what they compute, the values met so far: the first for
	// each place, from 1, in seen, which leads to the next one there.
	n := 0
	for _, x := range b.Blocks {
		n += len(x.Values)
	}
	size := 1 << bits.Len(uint(n))
	b.table = slices.Grow(b.table[:0], size)[:size]
	known, seen := b.table, b.seen[:0]
	phis := map[string]*Value{} // of a block, by the numbers of what they take
	var of []byte
	clear(known)
	for _, x := range b.Blocks {
		clear(phis)
		var agreed []*Value
		for _, p := range x.Phis {
			resolve(p)
			if p.agrees() {
				p.same = &Value{ID: b.id(), Op: Const, Imm: p.Args[0].Imm, Block: x}
				agreed = append(agreed, p.same)
				continue
			}
			if len(x.Phis) == 1 {
				break
			}
			of = of[:0]
			for _, a := range p.Args {
				of = binary.LittleEndian.AppendUint32(of, uint32(a.ID))
			}
			if q := phis[string(of)]; q != nil && !p.State && !q.State {
				p.same = q
			} else {
				phis[string(of)] = p
			}
		}
		x.Phis = slices.DeleteFunc(x.Phis, func(p *Value) bool { return p.same != nil })
		old := append(agreed, x.Values...)
		x.Values = nil
		b.cur = x
		for _, v := range old {
			resolve(v)
			from := len(x.Values)
			if v.Op == Udiv || v.Op == Umod || v.Op >= Add && v.Op <= Ule && v.Size == 0 && v.Op != High && v.Op != Neg && v.Op != Ror && v.Op != Without && v.Op != XorRor && v.Op != Rev && v.Op != AddShl && v.Op != MulAdd && v.Op != MulSub {
				b.here = v.Place
				if r := b.op(v.Op, v.Args[0], v.Args[1]); r != v {
					r.Ranged = r.Ranged || v.Ranged && r.Op == Ult
					v.same = r
				}
			} else {
				x.Values = append(x.Values, v)
			}
			for i := from; i < len(x.Values); i++ {
				w := x.Values[i]
				resolve(w)
				if w.ordered() {
					continue
				}
				k := key{op: w.Op, imm: w.Imm, sym: w.Sym, size: int32(w.Size)}
				if len(w.Args) > 0 {
					k.x = int32(w.Args[0].ID)
				}
				if len(w.Args) > 1 {
					k.y = int32(w.Args[1].ID)
				}
				if len(w.Args) > 2 {
					k.z = int32(w.Args[2].ID)
				}
				if w.Mem != nil {
					k.mem = int32(w.Mem.ID)
				}
				place := k.hash() & uint64(len(known)-1)
				first := known[place]
				for at := first; at != 0; at = seen[at-1].next {
					if e := seen[at-1].v; seen[at-1].k == k && e.Block.over(x) {
						w.same, e.Ranged = e, e.Ranged && w.Ranged
						break
					}
				}
				if w.same == nil {
					seen = append(seen, sighting{v: w, k: k})
					at := int32(len(seen))
					if first == 0 {
						known[place], first = at, at
					} else {
						seen[seen[first-1].last-1].next = at
					}
					seen[first-1].last = at
				}
			}
			kept := slices.DeleteFunc(x.Values[from:], func(w *Value) bool { return w.same != nil })
			x.Values = x.Values[:from+len(kept)]
		}
	}
	b.seen = seen
	b.rewrite()
}

func (v *Value) slow() bool {
	return v.Op == Div || v.Op == Mod || v.Op == Udiv || v.Op == Umod || v.Op == FDiv || v.Op == FSqrt
}

// divides says that v may stop the program where nobody has asked whether its divisor is 0.
// Some processors do that.
func (v *Value) divides() bool {
	return (v.Op == Div || v.Op == Mod || v.Op == Udiv || v.Op == Umod) && (v.Args[1].Op != Const || v.Args[1].Imm == 0)
}

// selects turns a choice between two values that are cheap to compute into an
// instruction, which costs nothing when the choice is hard to foresee.
func (b *builder) selects() {
	if b.skips("selects") {
		return
	}
	quick := func(x *Block, from *Block, to *Block) bool {
		if len(x.Preds) != 1 || x.Preds[0] != from || len(x.Succs) != 1 || x.Succs[0] != to || len(x.Phis) > 0 {
			return false
		}
		n := 0
		for _, v := range x.Values {
			if v.Op == Const {
				continue
			}
			if v.ordered() || v.Op == Load || v.slow() {
				return false
			}
			n++
		}
		return n <= 2
	}
	// shared is a block that others come through as well, on the way to the same one. A
	// processor can mostly guess whether two things are the same and go on ahead of what it
	// has to load for that, so only a test for the smaller one is worth a choice there.
	shared := func(x, to *Block, test *Value) bool {
		return test.Op != Eq && test.Op != Ne && len(x.Preds) > 1 && len(x.Values) == 0 && len(x.Phis) == 0 && len(x.Succs) == 1 && x.Succs[0] == to && x != to
	}
	for changed := true; changed; {
		if changed = b.unite() || b.once(); changed {
			b.clean()
		}
		for _, x := range b.Blocks {
			if x.If == nil || len(x.Succs) != 2 || x.Succs[0] == x.Succs[1] {
				continue
			}
			yes, no := x.Succs[0], x.Succs[1]
			comes := func(s, to *Block) bool { return s == to || quick(s, x, to) || shared(s, to, find(x.If)) }
			var end *Block
			switch {
			case len(yes.Succs) == 1 && yes != yes.Succs[0] && comes(yes, yes.Succs[0]) && comes(no, yes.Succs[0]):
				end = yes.Succs[0]
			case len(no.Succs) == 1 && no.Succs[0] == yes && comes(no, yes):
				end = yes
			default:
				continue
			}
			if len(end.Phis) == 0 || len(end.Phis) > 2 || end == x {
				continue
			}
			sides := [2]*Block{yes, no}
			for i := range sides {
				if sides[i] == end {
					sides[i] = x
				}
			}
			b.cur = x
			var picked []*Value
			for _, s := range sides {
				if s != x {
					for _, v := range s.Values {
						v.Block = x
					}
					x.Values = append(x.Values, s.Values...)
				}
			}
			for _, p := range end.Phis {
				u, w := p.Args[slices.Index(end.Preds, sides[0])], p.Args[slices.Index(end.Preds, sides[1])]
				if u != w {
					u = b.pick(x.If, u, w)
				}
				picked = append(picked, u)
			}
			for _, s := range sides {
				if s != x && len(s.Preds) > 1 {
					s.cut(x, 0) // the others still come this way
					continue
				}
				end.cut(s, 0)
				if s != x {
					s.Preds, s.Succs, s.Values = nil, nil, nil
				}
			}
			x.If, x.Succs = nil, []*Block{end}
			end.Preds = append(end.Preds, x)
			for i, p := range end.Phis {
				p.Args = append(p.Args, picked[i])
			}
			changed = true
		}
		if changed {
			b.clean()
		}
	}
}

// once stores what was chosen, where two sides stored something at one address.
func (b *builder) once() bool {
	changed := false
	// only gives the store of a side that does little else.
	only := func(s, x *Block) *Value {
		if len(s.Preds) != 1 || s.Preds[0] != x || len(s.Succs) != 1 || len(s.Phis) > 0 {
			return nil
		}
		var store *Value
		n := 0
		for _, v := range s.Values {
			switch {
			case v.Op == Const:
			case v.Op == Store && store == nil:
				store = v
			case v.ordered() || v.Op == Load || v.slow():
				return nil
			default:
				n++
			}
		}
		if n > 2 {
			return nil
		}
		return store
	}
	for _, x := range b.Blocks {
		if x.If == nil || len(x.Succs) != 2 || x.Succs[0] == x.Succs[1] || x.Succs[0].Succs == nil {
			continue
		}
		yes, no := x.Succs[0], x.Succs[1]
		u, w := only(yes, x), only(no, x)
		if u == nil || w == nil || yes.Succs[0] != no.Succs[0] || !slices.Equal(u.Args[1:], w.Args[1:]) || u.Imm != w.Imm || u.Size != w.Size || u.Shift != w.Shift {
			continue
		}
		for _, s := range []*Block{yes, no} {
			for _, v := range s.Values {
				if v.Op != Store {
					v.Block = x
					x.Values = append(x.Values, v)
				}
			}
			s.Values = nil
		}
		b.cur = x
		v := u.Args[0]
		if v != w.Args[0] {
			v = b.pick(x.If, v, w.Args[0])
		}
		u.Args = append([]*Value{v}, u.Args[1:]...)
		u.Block = x
		x.Values = append(x.Values, u)
		w.same = u
		changed = true
	}
	if changed {
		b.rewrite()
	}
	return changed
}

// pick gives u if c is true, and else w.
func (b *builder) pick(c, u, w *Value) *Value {
	if isTruth(c) {
		// Counting needs no choice.
		if u.Op == Add && u.Args[0] == w && isConst(u.Args[1], 1) {
			return b.op(Add, w, c)
		}
		if w.Op == Add && w.Args[0] == u && isConst(w.Args[1], 1) {
			return b.op(Add, u, b.not(c))
		}
		if isConst(u, 1) && isConst(w, 0) {
			return c
		}
	}
	return b.emit(Select, 0, c, u, w)
}

// unite makes one choice of two where the second takes little time and one of
// its ways is also one of the first.
func (b *builder) unite() bool {
	b.nests()
	changed := false
	for _, x := range b.Blocks {
		if x.If == nil {
			continue
		}
		for i, y := range x.Succs {
			other := x.Succs[1-i]
			if y.If == nil || y == other || len(y.Preds) != 1 || len(y.Phis) > 0 || other == x {
				continue
			}
			// Tests of one byte become one. Others stay choices where they end
			// a loop, which is easy to foresee.
			one := subject(x.If)
			two := subject(y.If)
			alike := one != nil && one == two
			at := slices.Index(y.Succs, other)
			if at < 0 || y.Succs[1-at] == other || y.Succs[1-at] == y || !alike && (other.Depth != x.Depth || y.Depth != x.Depth || y.Succs[1-at].Depth != x.Depth) || !isTruth(x.If) || !isTruth(y.If) {
				continue
			}
			steps := 0
			for _, v := range y.Values {
				if v.ordered() || v.Op == Load || v.slow() {
					steps = 100
				}
				if v.Op != Const {
					steps++
				}
			}
			p, q := slices.Index(other.Preds, x), slices.Index(other.Preds, y)
			if steps > 3 && (!alike || steps > 50) || slices.ContainsFunc(other.Phis, func(v *Value) bool { return v.Args[p] != v.Args[q] }) {
				continue
			}
			for _, v := range y.Values {
				v.Block = x
			}
			x.Values = append(x.Values, y.Values...)
			b.cur = x
			first, second := x.If, y.If
			if i == 0 {
				first = b.not(first)
			}
			if at == 1 {
				second = b.not(second)
			}
			x.If = b.op(Or, first, second)
			next := y.Succs[1-at]
			other.cut(y, 0)
			next.Preds[slices.Index(next.Preds, y)] = x
			x.Succs = []*Block{other, next}
			y.Preds, y.Succs, y.Values, y.If = nil, nil, nil, nil
			changed = true
			break
		}
	}
	return changed
}

// loop is a set of blocks that are left only from within and entered at head.
type loop struct {
	head   *Block
	blocks map[*Block]bool
}

func (b *builder) nests() []*loop {
	b.dominators()
	var out []*loop
	for _, x := range b.Blocks {
		x.Depth = 0
	}
	for _, x := range b.Blocks {
		var todo []*Block
		for _, p := range x.Preds {
			if x.dominates(p) {
				todo = append(todo, p)
			}
		}
		if todo == nil {
			continue
		}
		l := &loop{x, map[*Block]bool{x: true}}
		for len(todo) > 0 {
			y := todo[len(todo)-1]
			todo = todo[:len(todo)-1]
			if !l.blocks[y] {
				l.blocks[y] = true
				todo = append(todo, y.Preds...)
			}
		}
		for y := range l.blocks {
			y.Depth++
		}
		out = append(out, l)
	}
	return out
}

// hoist moves what gives the same in every round of a loop ahead of it.
func (b *builder) hoist() {
	if b.skips("hoist") {
		return
	}
	loops := b.nests()
	slices.SortStableFunc(loops, func(x, y *loop) int { return y.head.Depth - x.head.Depth })
	for _, l := range loops {
		var before *Block
		for _, p := range l.head.Preds {
			if !l.blocks[p] {
				if before != nil {
					before = nil
					break
				}
				before = p
			}
		}
		if before == nil || len(before.Succs) != 1 {
			continue
		}
		var leaving []*Block
		for _, x := range b.Blocks {
			if l.blocks[x] && slices.ContainsFunc(x.Succs, func(s *Block) bool { return !l.blocks[s] || s == l.head }) {
				leaving = append(leaving, x)
			}
		}
		outside := func(v *Value) bool { return !l.blocks[v.Block] }
		for _, x := range b.Blocks {
			if !l.blocks[x] {
				continue
			}
			certain := !slices.ContainsFunc(leaving, func(y *Block) bool { return !x.dominates(y) })
			x.Values = slices.DeleteFunc(x.Values, func(v *Value) bool {
				if v.ordered() || (v.Op == Load || v.divides()) && !certain || slices.ContainsFunc(v.Args, func(a *Value) bool { return !outside(a) }) {
					return false
				}
				if v.Op == Load && !outside(v.Mem) {
					mem := l.steady(v, before)
					if mem == nil {
						return false
					}
					v.Mem = mem
				}
				v.Block = before
				before.Values = append(before.Values, v)
				return true
			})
		}
	}
}

// combine joins operations that one instruction can do.
func (b *builder) combine() {
	if b.skips("combine") {
		return
	}
	b.sweep()
	// A sum that is asked for its carry stays one.
	asked := map[*Value]bool{}
	for _, x := range b.Blocks {
		for _, v := range x.Values {
			if v.Op == Ult && v.Args[0].Op == Add && slices.Contains(v.Args[0].Args, v.Args[1]) {
				asked[v.Args[0]] = true
			}
		}
	}
	for _, x := range b.Blocks {
		for _, v := range x.Values {
			at := 0
			if asked[v] {
				continue
			}
			switch v.Op {
			case Store:
				at = 1
			case Load:
			case Add:
				p, q := v.Args[0], v.Args[1]
				if k, yes, no := either(p, q); k != nil && v.Size == 0 {
					v.Op, v.Args = Select, []*Value{k, yes, no}
					continue
				}
				if p.Op == Mul && p.uses == 1 || p.Op == Shl && p.uses == 1 && q.Op != Shl && q.Op != Mul {
					p, q = q, p
				}
				// In half a register there is no shift by 32 places or more.
				if q.Op == Shl && q.Args[1].Op == Const && (v.Size != 4 || q.Args[1].Imm < 32) {
					v.Op, v.Args, v.Imm = AddShl, []*Value{p, q.Args[0]}, q.Args[1].Imm
				} else if q.Op == Mul && q.uses == 1 && p.Op != Const && (q.Size == v.Size || v.Size == 4) {
					// A product modulo 2^32 is no part of a sum that has all of its bits.
					v.Op, v.Args = MulAdd, []*Value{q.Args[0], q.Args[1], p}
				}
				continue
			default:
				continue
			}
			for v.Args[at].Op == Add && v.Args[at].Size == 0 && v.Args[at].Args[1].Op == Const {
				n := v.Imm + v.Args[at].Args[1].Imm
				if n < 0 || n%int64(v.Size) != 0 || n/int64(v.Size) > 4095 {
					break
				}
				v.Imm, v.Args[at] = n, v.Args[at].Args[0]
			}
			if v.Imm != 0 || v.Args[at].Size == 4 { // a sum modulo 2^32 is no sum of its parts
				continue
			}
			switch a := v.Args[at]; {
			case a.Op == Add && v.Size == 1 && a.Args[1].Op != Const:
				v.Args = append(append(v.Args[:at:at], a.Args[0]), a.Args[1])
			case a.Op == AddShl && (1<<a.Imm == v.Size || a.Imm == 0):
				v.Args = append(append(v.Args[:at:at], a.Args[0]), a.Args[1])
				v.Shift = int(a.Imm)
			}
		}
	}
}

// either reads x*k + y*(1-k), where k is 0 or 1, as a choice between x and y. That
// is how code says that its time must not tell which it was, and an instruction
// that picks keeps to it.
func either(p, q *Value) (k, x, y *Value) {
	if p.Op != Mul || q.Op != Mul || p.Size != 0 || q.Size != 0 || p.uses != 1 || q.uses != 1 {
		return nil, nil, nil
	}
	for _, pair := range [][2]*Value{{p, q}, {q, p}} {
		for i, no := range pair[1].Args {
			if no.Op != Sub || no.Args[0].Op != Const || no.Args[0].Imm != 1 || !no.Args[1].Tests() {
				continue
			}
			if j := slices.Index(pair[0].Args, no.Args[1]); j >= 0 {
				return no.Args[1], pair[0].Args[1-j], pair[1].Args[1-i]
			}
		}
	}
	return nil, nil, nil
}

// carry finds the additions of a carry or a borrow, as numbers of many words
// need them, and puts what asks for one behind the sum that made it.
func (b *builder) carry() {
	if b.skips("carry") {
		return
	}
	b.sweep()
	for _, x := range b.Blocks {
		at := map[*Value]int{}
		for i, v := range x.Values {
			at[v] = i
			if v.Op != Add || v.Size != 0 || v.Carries {
				continue
			}
			// Of two carries the later one goes into the sum.
			c, h := v.Args[0], v.Args[1]
			if k, here := at[h]; h.Op == Ult && here && (c.Op != Ult || k > at[c]) {
				c, h = h, c
			}
			if _, here := at[c]; here && c.Op == Ult && c.uses == 1 && h.Op != Const && c.Args[0].Op != Const && c.Args[1].Op != Const {
				v.Op, v.Args = AddUlt, []*Value{h, c.Args[0], c.Args[1]}
			}
		}
	}
	b.sweep()
	for _, x := range b.Blocks {
		at, less := map[*Value]int{}, map[[2]*Value]*Value{}
		var out []*Value
		for _, v := range x.Values {
			out = append(out, v)
			at[v] = len(out) - 1
			if v.Op == Sub && v.Size == 0 {
				less[[2]*Value{v.Args[0], v.Args[1]}] = v
			}
			if v.Op != AddUlt && (v.Op != Ult || v == x.If) {
				continue
			}
			p, q := v.Args[len(v.Args)-2], v.Args[len(v.Args)-1]
			from := -1
			if k, here := at[p]; here && p.Op == Add && p.Size == 0 && (p.Args[0] == q || p.Args[1] == q) {
				from = k
			}
			if d := less[[2]*Value{p, q}]; d != nil {
				from = at[d]
			}
			if from < 0 {
				continue
			}
			ready := true
			for _, a := range v.Args {
				if k, here := at[a]; here && k > from {
					ready = false
				}
			}
			if !ready || out[from].Carries {
				continue
			}
			out = slices.Insert(out[:len(out)-1], from+1, v)
			for k := from + 1; k < len(out); k++ {
				at[out[k]] = k
			}
			v.Carries, out[from].Carries = true, true
		}
		x.Values = out
	}
}

// tight is how many instructions a loop has at most whose place in memory matters, since
// a processor reads all of it with a few steps.
const tight = 28

// arrange puts blocks in an order in which loops stay together. That is also the order they
// are written out, but for those that are seldom reached.
func (b *builder) arrange() {
	// An edge from a choice to a meeting point gets a block of its own, where
	// words can move to their places.
	for _, x := range slices.Clone(b.Blocks) {
		if len(x.Succs) < 2 {
			continue
		}
		for i, y := range x.Succs {
			if len(y.Preds) < 2 {
				continue
			}
			z := b.block()
			z.Cold = x.Cold
			z.Preds, z.Succs = []*Block{x}, []*Block{y}
			n := slices.Index(y.Preds, x)
			y.Preds[n], x.Succs[i] = z, z
		}
	}
	loops := b.nests()
	inner := map[*Block]*loop{}
	for _, l := range loops {
		for x := range l.blocks {
			if o := inner[x]; o == nil || len(l.blocks) < len(o.blocks) {
				inner[x] = l
			}
		}
	}
	for _, l := range loops {
		size := 1 // and what moves words to their places
		for x := range l.blocks {
			if !x.Cold {
				size += len(x.Values) + len(x.Succs)
			}
		}
		if size <= tight && !l.head.Cold && !b.skips("align") && !slices.ContainsFunc(loops, func(o *loop) bool { return o != l && l.blocks[o.head] }) {
			l.head.Tight = size
		}
	}
	// A block comes after those that lead to it. Among the ones that may come
	// next, those in the loop at hand go first, also if they are seldom reached, since
	// others of the loop may wait for them, and then what is reached by falling through.
	left := map[*Block]int{}
	for _, x := range b.Blocks {
		for _, p := range x.Preds {
			if !x.dominates(p) {
				left[x]++
			}
		}
	}
	ready := []*Block{b.Blocks[0]}
	var order []*Block
	var last *Block
	for len(ready) > 0 {
		best := 0
		score := func(x *Block) int {
			n := 8 * x.Depth
			if last != nil && inner[last] != nil && !inner[last].blocks[x] {
				n -= 1000000
			}
			if x.Cold {
				n -= 100000
			}
			if last != nil && slices.Contains(last.Succs, x) {
				n += 4
				if last.Succs[0] == x {
					n++
				}
			}
			return n
		}
		for i := range ready {
			if score(ready[i]) >= score(ready[best]) {
				best = i
			}
		}
		x := ready[best]
		ready = slices.Delete(ready, best, best+1)
		order = append(order, x)
		last = x
		for _, y := range x.Succs {
			if y.dominates(x) {
				continue
			}
			if left[y]--; left[y] == 0 {
				ready = append(ready, y)
			}
		}
	}
	b.Blocks = order
	for i, x := range order {
		x.order = i
	}
	b.sweep()
}

// Uses is how often the code speaks of v.
func (v *Value) Uses() int { return int(v.uses) }

// Order is the position of a block in the code.
func (x *Block) Order() int { return x.order }
