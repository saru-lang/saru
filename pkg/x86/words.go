package x86

import (
	"github.com/saru-lang/saru/pkg/ir"
	"github.com/saru-lang/saru/pkg/native"
)

// eights runs a Map over elements of eight bytes, four in a register.
func (c *compiler) eights(v *ir.Value) {
	l := c.prepare(v)
	l.at = r11 // which nothing else needs here
	again, small, four, one, end := c.Unique("words"), c.Unique("small"), c.Unique("four"), c.Unique("one"), c.Unique("end")
	alone := map[int]bool{}
	uses := map[int]int{}
	count(v.Lane, uses, alone)
	if uses[rounds] > 0 {
		l.round = l.next
		l.next++
	}
	each := func(x *ir.Lane, load, store vop, behind int) {
		if uses[rounds] > 0 {
			c.vex(loadX, l.round, nothing, in(l.at))
			c.vex(every8|v256, l.round, nothing, in(l.round))
			c.vex(shift8|v256, right, l.round, in(l.round), 3)
			c.vex(add8|v256, l.round, l.round, c.data(ramp(behind/8)))
		}
		l.near = map[int]arg{}
		for i, b := range l.base {
			from := indexed(b, l.at, 0, behind)
			if l.size != 0 && alone[i] && uses[i] == 1 {
				l.near[i] = from
				continue
			}
			c.vex(load, l.loads[i], nothing, from)
		}
		c.vex(store, l.word(x, l.next), nothing, indexed(rsi, l.at, 0, behind))
	}
	// fours computes as many registers. It looks once whether there is a NaN
	// among all that it stored, and puts it right there.
	fours := func() {
		x := v.Lane
		if x.Op == ir.Plain {
			x = x.X
		}
		for i := range 4 {
			each(x, loadV|v256, storeV|v256, block*i)
		}
		if x == v.Lane {
			return
		}
		whole := *l // as it is now, and not when the code for odd is written
		odd, plain := c.Unique("odd"), c.Unique("plain")
		stored := func(i int) arg { return indexed(rsi, l.at, 0, block*i) }
		for i := range 2 {
			d := hw(13 + i)
			c.vex(loadV|v256, d, nothing, stored(2*i))
			c.vex(cmpSD^packed|v256, d, d, stored(2*i+1), 3)
		}
		c.vex(orPD|v256, 13, 13, in(14))
		c.vex(testV|v256, 13, nothing, in(13))
		c.Bcond(native.Ne, odd)
		c.After(func() {
			c.Label(odd)
			for i := range 4 {
				c.vex(loadV|v256, 14, nothing, stored(i))
				whole.mend(14, 14)
				c.vex(storeV|v256, 14, nothing, stored(i))
			}
			c.B(plain)
		})
		c.Label(plain)
	}
	loop := func(from, to string, times int) {
		c.with(wide, cmp, in(rdi), 4*times)
		c.Bcond(native.Lt, to)
		c.Label(from)
		if times == 4 {
			fours()
		} else {
			each(v.Lane, loadV|v256, storeV|v256, 0)
		}
		c.with(wide, add, in(l.at), block*times)
		c.with(wide, sub, in(rdi), 4*times)
		c.with(wide, cmp, in(rdi), 4*times)
		c.Bcond(native.Ge, from)
		c.Label(to)
	}
	c.load(l.at, 0)
	loop(again, small, 4)
	loop(four, one, 1)
	l.size = 0
	c.test(in(rdi))
	c.Bcond(native.Le, end)
	single := c.Unique("single")
	c.Label(single)
	each(v.Lane, loadD, storeD, 0)
	c.with(wide, add, in(l.at), 8)
	c.with(wide, sub, in(rdi), 1)
	c.Bcond(native.Ne, single)
	c.Label(end)
}

// rounds stands for the number of the round among what a Lane uses.
const rounds = -1

const (
	right = 2 // operations of shift8 on eight bytes each
	left  = 6
)

// ramp gives four numbers that follow each other.
func ramp(from int) string {
	var s string
	for i := range 4 {
		s += word(uint64(from + i))
	}
	return s
}

// sides gives the two operands of x, the one that may come from memory last.
func sides(x *ir.Lane) (first, last *ir.Lane) {
	switch x.Op {
	case ir.FAdd, ir.FMul, ir.And, ir.Or, ir.Add:
		if x.X.Op == ir.Load {
			return x.Y, x.X
		}
	}
	return x.X, x.Y
}

// count finds how often x uses each Load, and those that stand where an
// instruction can read them from memory.
func count(x *ir.Lane, uses map[int]int, alone map[int]bool) {
	if x == nil {
		return
	}
	switch x.Op {
	case ir.Load:
		uses[x.N]++
		return
	case ir.Round:
		uses[rounds]++
		return
	}
	if _, y := sides(x); y != nil && y.Op == ir.Load && x.Z == nil && x.Op != ir.Mul {
		alone[y.N] = true
	}
	for _, y := range []*ir.Lane{x.X, x.Y, x.Z} {
		count(y, uses, alone)
	}
}

// mend gives d what is in x, with the one NaN where x has any.
func (l *lane) mend(d, x hw) {
	l.vex(cmpSD^packed|l.size, 13, x, in(x), 3)
	l.vex(pickPD|l.size, d, x, l.data(oneNaN), 13<<4)
}

// word gives the register with the result of x. Those from t on are free.
func (l *lane) word(x *ir.Lane, t hw) hw {
	op := func(o vop, d, n hw, m arg, how ...byte) { l.vex(o|l.size, d, n, m, how...) }
	switch x.Op {
	case ir.Load:
		return l.loads[x.N]
	case ir.Param:
		return l.params[x.N]
	case ir.Round:
		return l.round
	case ir.FMA:
		z := l.word(x.Z, t)
		p := l.word(x.X, t+1)
		l.fuse(onAll&^v256|l.size, t, in(p), in(l.word(x.Y, t+2)), in(z))
		return t
	case ir.Select:
		z := l.word(x.Z, t)
		is := l.word(x.X, t+1)
		op(pickPD, t, z, in(l.word(x.Y, t+2)), byte(is)<<4)
		return t
	}
	first, last := sides(x)
	p := l.word(first, t)
	switch x.Op {
	case ir.Shr:
		op(shift8, right, t, in(p), byte(x.N))
	case ir.Shl:
		op(shift8, left, t, in(p), byte(x.N))
	case ir.FNeg:
		op(xorPD, t, p, l.data(signBits))
	case ir.FAbs:
		op(andPD, t, p, l.data(otherBits))
	case ir.FSqrt:
		op(rootSD^packed, t, nothing, in(p))
	case ir.FFloor, ir.FCeil:
		op(roundPD, t, nothing, in(p), toward(x.Op))
	case ir.Plain:
		l.mend(t, p)
	case ir.FOf:
		// Each half becomes the last bits of a float that is exact, and only
		// their sum is rounded.
		op(pick4, 14, p, l.data(lowHalf), 0xAA)
		op(shift8, 2, 15, in(p), 32)
		op(xorV, 15, 15, l.data(highHalf))
		op(subSD^packed, 15, 15, l.data(bothOf))
		op(addSD^packed, t, 15, in(14))
	}
	if x.Y == nil {
		if x.Op == ir.Xor {
			op(xorPD, t, p, l.data(same(255)))
		}
		return t
	}
	next := t
	if p == t {
		next++
	}
	var q arg
	if from, ok := l.near[last.N]; ok && last.Op == ir.Load {
		q = from
	} else {
		q = in(l.word(last, next))
	}
	switch x.Op {
	case ir.FLt:
		op(cmpSD^packed, t, p, q, 17)
	case ir.FLe:
		op(cmpSD^packed, t, p, q, 18)
	case ir.Mul:
		// The upper halves count for the upper half of the product alone.
		op(shift8, right, 14, in(p), 32)
		op(mul4, 14, 14, q)
		op(shift8, right, 15, q, 32)
		op(mul4, 15, 15, in(p))
		op(add8, 14, 14, in(15))
		op(shift8, left, 14, in(14), 32)
		op(mul4, t, p, q)
		op(add8, t, t, in(14))
	default:
		op(map[ir.Op]vop{ir.FAdd: addSD ^ packed, ir.FSub: subSD ^ packed, ir.FMul: mulSD ^ packed, ir.FDiv: divSD ^ packed, ir.And: andPD, ir.Or: orPD, ir.Add: add8, ir.Sub: sub8, ir.Eq: same8}[x.Op], t, p, q)
	}
	return t
}
