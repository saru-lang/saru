package arm64

import (
	"strings"

	"github.com/saru-lang/saru/pkg/ir"
	"github.com/saru-lang/saru/pkg/native"
)

const add2 = 0x4EE08400 // of eight bytes each

// words runs a Map over elements of eight bytes, two in a register.
func (c *compiler) words(v *ir.Value) {
	l := &lane{compiler: c, v: v}
	for i := 2; i < len(v.Args); i++ {
		if i < 2+v.Size {
			l.base = append(l.base, reg(i))
			continue
		}
		c.one(0x4E080C00, l.next, reg(i)) // dup v.2d, x
		l.params = append(l.params, l.next)
		l.next++
	}
	for range l.base {
		l.loads = append(l.loads, l.next)
		l.next++
	}
	counts := false
	var look func(x *ir.Lane)
	look = func(x *ir.Lane) {
		if x != nil {
			counts = counts || x.Op == ir.Round
			look(x.X)
			look(x.Y)
			look(x.Z)
		}
	}
	look(v.Lane)
	twos := l.next + 1
	if counts {
		l.round = l.next
		l.next += 2
		c.splat(l.round, native.Ramp(0, 0, 8)+native.Ramp(1, 0, 1)+native.Ramp(0, 0, 7))
		c.splat(twos, strings.Repeat(native.Ramp(2, 0, 1)+native.Ramp(0, 0, 7), 2))
	}
	again, small, two, one, end := c.Unique("words"), c.Unique("small"), c.Unique("two"), c.Unique("one"), c.Unique("end")
	each := func(size, at int) {
		load, store := uint32(quad), uint32(0x3D800000)
		if size == 8 {
			load, store = 0xFD400000, 0xFD000000
		}
		for i, b := range l.base {
			c.imm12(load, l.loads[i], b, at)
		}
		c.imm12(store, l.word(v.Lane, l.next), 1, at)
		if counts {
			c.rrr(add2, l.round, l.round, twos)
		}
	}
	on := func(n int) {
		for _, b := range append(l.base[:len(l.base):len(l.base)], 1) {
			c.Addi(b, b, n)
		}
	}
	c.Cmpi(0, 8)
	c.Bcond(lt, small)
	c.Label(again)
	for i := range 4 {
		each(16, i)
	}
	on(64)
	c.Subi(0, 0, 8)
	c.Cmpi(0, 8)
	c.Bcond(ge, again)
	c.Label(small)
	c.Cmpi(0, 2)
	c.Bcond(lt, one)
	c.Label(two)
	each(16, 0)
	on(16)
	c.Subi(0, 0, 2)
	c.Cmpi(0, 2)
	c.Bcond(ge, two)
	c.Label(one)
	c.Cmpi(0, 1)
	c.Bcond(lt, end)
	each(8, 0)
	c.Label(end)
}

// word gives the register with the result of x. Those from t on are free.
func (l *lane) word(x *ir.Lane, t reg) reg {
	switch x.Op {
	case ir.Load:
		return l.loads[x.N]
	case ir.Param:
		return l.params[x.N]
	case ir.Round:
		return l.round
	case ir.FMA:
		if r := l.word(x.Z, t); r != t {
			l.rrr(orrV, t, r, r)
		}
		p := l.word(x.X, t+1)
		l.rrr(0x4E60CC00, t, p, l.word(x.Y, t+2)) // fmla
		return t
	case ir.Select:
		r := l.word(x.Z, t)
		c := l.word(x.X, t+1)
		l.rrr(pickV, c, l.word(x.Y, t+2), r) // bsl
		return c
	}
	p := l.word(x.X, t)
	switch x.Op {
	case ir.Shr:
		l.one(0x6F000400|uint32(128-x.N)<<16, t, p) // ushr
		return t
	case ir.Shl:
		l.one(0x4F005400|uint32(64+x.N)<<16, t, p) // shl
		return t
	}
	if x.Y == nil {
		l.one(map[ir.Op]uint32{ir.FNeg: 0x6EE0F800, ir.FAbs: 0x4EE0F800, ir.FSqrt: 0x6EE1F800, ir.FFloor: 0x4E619800,
			ir.FCeil: 0x4EE18800, ir.FOf: 0x4E61D800, ir.Xor: notV}[x.Op], t, p)
		return t
	}
	next := t
	if p == t {
		next++
	}
	q := l.word(x.Y, next)
	switch x.Op {
	case ir.FLt:
		l.rrr(0x6EE0E400, t, q, p) // fcmgt
	case ir.FLe:
		l.rrr(0x6E60E400, t, q, p) // fcmge
	case ir.Mul:
		// The products of a lower and an upper half count for the upper half of
		// the result, and that of the lower halves is added to them.
		l.one(0x4EA00800, t+2, q)      // rev64 of 4 bytes each
		l.rrr(0x4EA09C00, t+2, t+2, p) // mul
		l.one(0x6EA02800, t+2, t+2)    // uaddlp
		l.one(0x4F605400, t+2, t+2)    // shl by 32
		l.one(0x0EA12800, t+1, q)      // xtn
		l.one(0x0EA12800, t, p)        // xtn
		l.rrr(0x2EA08000, t+2, t, t+1) // umlal
		l.rrr(orrV, t, t+2, t+2)
	default:
		l.rrr(map[ir.Op]uint32{ir.FAdd: 0x4E60D400, ir.FSub: 0x4EE0D400, ir.FMul: 0x6E60DC00, ir.FDiv: 0x6E60FC00, ir.And: andV, ir.Or: orrV, ir.Add: add2, ir.Sub: 0x6EE08400, ir.Eq: 0x6EE08C00}[x.Op], t, p, q)
	}
	return t
}
