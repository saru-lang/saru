package x86

import "github.com/saru-lang/saru/pkg/native"

// Row adds r9 times the words at r10, of which r8 says how many there are, to
// those at rdi from word rdx on, or takes that away. What is carried is in rdi.
func (c *compiler) Row(away bool) {
	const (
		lo, hi   = rsi, rax
		lo1, hi1 = r11, rcx
		carry    = r9
	)
	name := "row"
	first, next := uint32(add-2), uint32(adc-2) // to memory
	if away {
		name, first, next = "row away", sub-2, sbb-2
	}
	c.op(wide, 0x8D, rdi, indexed(rdi, rdx, 3, 0))
	c.move(rdx, in(r9))
	c.load(carry, 0)
	c.op(low, 0xF6, 0, in(r8), 1) // test
	c.Bcond(native.Eq, name+" by two")
	c.vex(mulX, hi, lo, at(r10, 0))
	c.op(wide, first, lo, at(rdi, 0))
	c.with(wide, adc, in(hi), 0)
	c.move(carry, in(hi))
	c.with(wide, add, in(r10), 8)
	c.with(wide, add, in(rdi), 8)
	c.Label(name + " by two")
	c.op(wide, 0xD1, 5, in(r8)) // shr by 1
	c.Bcond(native.Eq, name+" done")
	c.Label(name)
	c.vex(mulX, hi, lo, at(r10, 0))
	c.vex(mulX, hi1, lo1, at(r10, 8))
	c.op(wide, add, lo, in(carry))
	c.op(wide, adc, lo1, in(hi))
	c.with(wide, adc, in(hi1), 0)
	c.op(wide, first, lo, at(rdi, 0))
	c.op(wide, next, lo1, at(rdi, 8))
	c.with(wide, adc, in(hi1), 0)
	c.move(carry, in(hi1))
	c.with(wide, add, in(r10), 16)
	c.with(wide, add, in(rdi), 16)
	c.with(wide, sub, in(r8), 1)
	c.Bcond(native.Ne, name)
	c.Label(name + " done")
	c.move(rdi, in(carry))
}
