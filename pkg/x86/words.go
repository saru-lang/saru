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
	each := func(load, store vop, behind int) {
		for i, b := range l.base {
			c.vex(load, l.loads[i], nothing, indexed(b, l.at, 0, behind))
		}
		c.vex(store, l.word(v.Lane, l.next), nothing, indexed(rsi, l.at, 0, behind))
	}
	loop := func(from, to string, times int) {
		c.with(wide, cmp, in(rdi), 4*times)
		c.Bcond(native.Lt, to)
		c.Label(from)
		for i := range times {
			each(loadV|v256, storeV|v256, block*i)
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
	each(loadD, storeD, 0)
	c.with(wide, add, in(l.at), 8)
	c.with(wide, sub, in(rdi), 1)
	c.Bcond(native.Ne, single)
	c.Label(end)
}

// word gives the register with the result of x. Those from t on are free.
func (l *lane) word(x *ir.Lane, t hw) hw {
	op := func(o vop, d, n hw, m arg, how ...byte) { l.vex(o|l.size, d, n, m, how...) }
	switch x.Op {
	case ir.Load:
		return l.loads[x.N]
	case ir.Param:
		return l.params[x.N]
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
	p := l.word(x.X, t)
	switch x.Op {
	case ir.FNeg:
		op(xorPD, t, p, l.data(signBits))
	case ir.FAbs:
		op(andPD, t, p, l.data(otherBits))
	case ir.FSqrt:
		op(rootSD^packed, t, nothing, in(p))
	case ir.FFloor, ir.FCeil:
		op(roundPD, t, nothing, in(p), toward(x.Op))
	case ir.Plain:
		op(cmpSD^packed, 13, p, in(p), 3) // where it is NaN
		op(pickPD, t, p, l.data(oneNaN), 13<<4)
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
	q := in(l.word(x.Y, next))
	switch x.Op {
	case ir.FLt:
		op(cmpSD^packed, t, p, q, 17)
	case ir.FLe:
		op(cmpSD^packed, t, p, q, 18)
	default:
		op(map[ir.Op]vop{ir.FAdd: addSD ^ packed, ir.FSub: subSD ^ packed, ir.FMul: mulSD ^ packed, ir.FDiv: divSD ^ packed, ir.And: andPD, ir.Or: orPD}[x.Op], t, p, q)
	}
	return t
}
