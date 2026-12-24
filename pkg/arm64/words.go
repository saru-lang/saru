package arm64

import "github.com/saru-lang/saru/pkg/ir"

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
	default:
		l.rrr(map[ir.Op]uint32{ir.FAdd: 0x4E60D400, ir.FSub: 0x4EE0D400, ir.FMul: 0x6E60DC00, ir.FDiv: 0x6E60FC00, ir.And: andV, ir.Or: orrV}[x.Op], t, p, q)
	}
	return t
}
