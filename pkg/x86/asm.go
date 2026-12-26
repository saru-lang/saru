package x86

import (
	"github.com/saru-lang/saru/pkg/native"
)

type (
	reg  = native.Reg
	cond = native.Cond
)

const (
	sp     = native.SP
	zero   = native.Zero
	vector = native.Vector
	floats = native.Scratch // the first of three
)

// homes says which register each number stands for. The first six are those
// that take the arguments of a call of the system, which changes rax, rcx and
// r11. Numbers without one are words behind the state of the heap.
var homes = [...]hw{
	0: rdi, 1: rsi, 2: rdx, 3: r10, 4: r8, 5: r9, 6: rax,
	7: nothing, 8: nothing, 9: nothing, 10: nothing, 11: nothing, 12: nothing, 13: nothing, 14: nothing, 15: nothing,
	16: r11, 17: rcx, 18: nothing,
	19: rbx, 20: rbp, 21: r12, 22: r13, 23: r14, 24: nothing, 25: nothing, 26: nothing, 27: nothing,
	28: r15, 29: nothing, 30: nothing, 31: rsp,
}

// A number that has no register passes through rcx, which is 17, and through r11,
// which is 16, if one is not enough.

// spares is how many words those numbers have: 7 to 15, 24 and 25.
const spares = 12

// home gives the register of a number, or nothing.
func home(r reg) hw {
	if r.Float() {
		return hw(r - vector)
	}
	return homes[r]
}

func (c *asm) arg(r reg) arg {
	if h := home(r); h != nothing {
		return in(h)
	}
	n := int(r) - 7
	if r >= 24 {
		n = int(r) - 24 + 9
	}
	if n < 0 || n >= spares {
		panic("a register without a place")
	}
	return at(r15, 8*(c.words()+n))
}

// bring gives a register with what r is, which is t if r has none.
func (c *asm) bring(r reg, t hw) hw {
	if m := c.arg(r); m.reg == nothing {
		c.move(t, m)
		return t
	} else {
		return m.reg
	}
}

// keep runs with a register for the result d.
func (c *asm) keep(d reg, run func(d hw)) {
	if h := home(d); h != nothing {
		run(h)
		return
	}
	run(rcx)
	c.op(wide, 0x89, rcx, c.arg(d))
}

func (c *asm) move(d hw, m arg) {
	if m.reg != d {
		c.op(wide, 0x8B, d, m)
	}
}

var codes = [...]byte{
	native.Eq: 4, native.Ne: 5, native.Hs: 3, native.Lo: 2, native.Mi: 8, native.Pl: 9, native.Vs: 10, native.Vc: 11,
	native.Hi: 7, native.Ls: 6, native.Ge: 13, native.Lt: 12, native.Gt: 15, native.Le: 14,
}

func (c *asm) Blr(r reg)               { c.op(0, 0xFF, 2, c.arg(r)) }
func (c *asm) Br(r reg)                { c.op(0, 0xFF, 4, c.arg(r)) }
func (c *asm) Bcond(k cond, to string) { c.jump(codes[k], to) }
func (c *asm) Cbz(r reg, to string)    { c.test(c.arg(r)); c.Bcond(native.Eq, to) }
func (c *asm) Cbnz(r reg, to string)   { c.test(c.arg(r)); c.Bcond(native.Ne, to) }
func (c *asm) Ret()                    { c.bytes(0xC3) }

// test compares with 0.
func (c *asm) test(m arg) {
	if m.reg == nothing {
		c.op(wide, 0x83, 7, m, 0)
		return
	}
	c.op(wide, 0x85, m.reg, m)
}

func (c *asm) Load(d reg, n uint64) {
	if home(d) != nothing {
		c.load(home(d), n)
	} else if n == uint64(int32(n)) {
		c.op(wide, 0xC7, 0, c.arg(d), small(int(n))...)
	} else {
		c.keep(d, func(d hw) { c.load(d, n) })
	}
}

// load leaves the flags alone, so 0 is a number like the others.
func (c *asm) load(d hw, n uint64) {
	switch {
	case n == uint64(uint32(n)):
		if d >= r8 {
			c.bytes(0x41)
		}
		c.bytes(0xB8 | byte(d)&7)
		c.bytes(small(int(n))...)
	case n == uint64(int32(n)):
		c.op(wide, 0xC7, 0, in(d), small(int(n))...)
	default:
		c.bytes(0x48|byte(d)>>3, 0xB8|byte(d)&7)
		c.Word(n)
	}
}

func (c *asm) Adr(d reg, label string) {
	c.keep(d, func(d hw) { c.op(wide, 0x8D, d, text(label, 0)) })
}

func (c *asm) Mov(d, m reg) {
	switch {
	case d == m:
	case d.Float() && m.Float():
		c.vex(moveD, home(d), nothing, in(home(m)))
	case d.Float():
		c.vex(loadX, home(d), nothing, c.arg(m))
	case m.Float():
		c.vex(storeX, home(m), nothing, c.arg(d))
	case home(m) != nothing:
		c.store(c.arg(d), home(m))
	default:
		c.keep(d, func(d hw) { c.move(d, c.arg(m)) })
	}
}

func (c *asm) store(to arg, x hw) {
	if to.reg != x {
		c.op(wide, 0x89, x, to)
	}
}

// Ldr and Str do nothing for the register Link: a call and Ret keep the place
// to return to on the stack.
func (c *asm) Ldr(d, base reg, slot int) { c.LdrNear(d, base, 8*slot) }
func (c *asm) Str(x, base reg, slot int) { c.StrNear(x, base, 8*slot) }

func (c *asm) LdrNear(d, base reg, bytes int) {
	from := at(c.bring(base, rcx), bytes)
	switch {
	case d == native.Link:
	case d.Float():
		c.vex(loadD, home(d), nothing, from)
	default:
		c.keep(d, func(d hw) { c.move(d, from) })
	}
}

func (c *asm) StrNear(x, base reg, bytes int) {
	if x == native.Link {
		return
	}
	to := at(c.bring(base, rcx), bytes)
	switch {
	case x.Float():
		c.vex(storeD, home(x), nothing, to)
	case x == zero:
		c.op(wide, 0xC7, 0, to, 0, 0, 0, 0)
	default:
		c.store(to, c.bring(x, r11))
	}
}

func (c *asm) LdrIndex(d, base, i reg) {
	c.keep(d, func(d hw) { c.move(d, indexed(home(base), home(i), 3, 0)) })
}
func (c *asm) StrIndex(x, base, i reg) {
	c.store(indexed(home(base), home(i), 3, 0), c.bring(x, rcx))
}
func (c *asm) Ldrb(d, base reg, bytes int) {
	c.keep(d, func(d hw) { c.op(0, 0x0FB6, d, at(home(base), bytes)) })
}
func (c *asm) Strb(x, base reg, bytes int) {
	c.op(low, 0x88, c.bring(x, rcx), at(home(base), bytes))
}
func (c *asm) LdrbIndex(d, base, i reg) {
	c.keep(d, func(d hw) { c.op(0, 0x0FB6, d, indexed(home(base), home(i), 0, 0)) })
}

// The numbers of the oldest operations, of which each has several forms: from
// an operand to a register is this, and a constant takes a common one.
const (
	add = 0x03
	or  = 0x0B
	adc = 0x13
	sbb = 0x1B
	and = 0x23
	sub = 0x2B
	xor = 0x33
	cmp = 0x3B
)

// with changes an operand by a constant, or compares it with one.
func (c *asm) with(f flags, op uint32, m arg, n int) {
	if n == int(int8(n)) {
		c.op(f, 0x83, hw(op>>3), m, byte(n))
		return
	}
	c.op(f, 0x81, hw(op>>3), m, small(n)...)
}

// three computes d = n op m, where only the first two may be exchanged if the
// order means nothing.
func (c *asm) three(op uint32, d, n, m reg) {
	x, y := c.arg(n), c.arg(m)
	c.keep(d, func(d hw) {
		if y.is(d) && !x.is(d) {
			if op == sub {
				c.op(wide, 0xF7, 3, in(d)) // neg
				c.op(wide, add, d, x)
				return
			}
			x, y = y, x
		}
		c.move(d, x)
		c.op(wide, op, d, y)
	})
}

func (c *asm) Add(d, n, m reg) {
	if x, y, z := home(d), home(n), home(m); x != nothing && y != nothing && z != nothing && x != y && x != z {
		c.op(wide, 0x8D, x, indexed(y, z, 0, 0))
		return
	}
	c.three(add, d, n, m)
}
func (c *asm) Sub(d, n, m reg) {
	if n == zero {
		c.keep(d, func(d hw) { c.move(d, c.arg(m)); c.op(wide, 0xF7, 3, in(d)) })
		return
	}
	c.three(sub, d, n, m)
}
func (c *asm) SubSP(d, n, m reg) { c.Sub(d, n, m) }
func (c *asm) And(d, n, m reg)   { c.three(and, d, n, m) }
func (c *asm) Eor(d, n, m reg)   { c.three(xor, d, n, m) }
func (c *asm) Mul(d, n, m reg)   { c.three(0x0FAF, d, n, m) }

func (c *asm) Addi(d, n reg, imm int) {
	c.keep(d, func(d hw) {
		switch x := c.arg(n); {
		case x.is(d) && imm != 0:
			c.with(wide, add, in(d), imm)
		case x.reg != nothing && imm != 0:
			c.op(wide, 0x8D, d, at(x.reg, imm))
		default:
			c.move(d, x)
			if imm != 0 {
				c.with(wide, add, in(d), imm)
			}
		}
	})
}
func (c *asm) Subi(d, n reg, imm int) { c.Addi(d, n, -imm) }

func (c *asm) AddShift(d, n, m reg, by int) {
	if by <= 3 && home(n) != nothing && home(m) != nothing {
		c.keep(d, func(d hw) { c.op(wide, 0x8D, d, indexed(home(n), home(m), by, 0)) })
		return
	}
	c.move(rcx, c.arg(m))
	c.op(wide, 0xC1, 4, in(rcx), byte(by))
	c.Add(d, n, 17)
}

func (c *asm) Madd(d, n, m, s reg) {
	c.move(rcx, c.arg(n))
	c.op(wide, 0x0FAF, rcx, c.arg(m))
	c.Add(d, 17, s)
}

func (c *asm) Msub(d, n, m, s reg) {
	c.move(rcx, c.arg(n))
	c.op(wide, 0x0FAF, rcx, c.arg(m))
	c.Sub(d, s, 17)
}

// Udiv keeps the two registers that a division wants for itself.
func (c *asm) Udiv(d, n, m reg) {
	c.bytes(0x50, 0x52) // push rax, rdx
	c.move(rcx, c.arg(m))
	c.move(rax, c.arg(n))
	c.op(0, xor, rdx, in(rdx))
	c.op(wide, 0xF7, 6, in(rcx))
	c.move(rcx, in(rax))
	c.bytes(0x5A, 0x58)
	c.Mov(d, 17)
}

func (c *asm) Andi(d, n reg, imm uint64) {
	if imm > 1<<31-1 {
		panic("immediate out of range")
	}
	c.keep(d, func(d hw) { c.move(d, c.arg(n)); c.with(0, and, in(d), int(imm)) })
}

func (c *asm) Lsl(d, n, m reg) {
	by := c.bring(m, rcx)
	c.keep(d, func(d hw) { c.vex(shlX, d, by, c.arg(n)) })
}
func (c *asm) Lsr(d, n, m reg) {
	by := c.bring(m, rcx)
	c.keep(d, func(d hw) { c.vex(shrX, d, by, c.arg(n)) })
}
func (c *asm) Lsli(d, n reg, by int) {
	c.keep(d, func(d hw) { c.move(d, c.arg(n)); c.op(wide, 0xC1, 4, in(d), byte(by)) })
}
func (c *asm) Lsri(d, n reg, by int) {
	c.keep(d, func(d hw) { c.move(d, c.arg(n)); c.op(wide, 0xC1, 5, in(d), byte(by)) })
}
func (c *asm) Clz(d, n reg) {
	c.keep(d, func(d hw) { c.op(wide|pF3, 0x0FBD, d, c.arg(n)) })
}

func (c *asm) Cmp(n, m reg) { c.op(wide, cmp, c.bring(n, rcx), c.arg(m)) }
func (c *asm) Cmpi(n reg, imm int) {
	if imm == 0 {
		c.test(c.arg(n))
		return
	}
	c.with(wide, cmp, c.arg(n), imm)
}
func (c *asm) Cmni(n reg, imm int) { c.with(wide, cmp, c.arg(n), -imm) }

func (c *asm) Csel(d, n, m reg, k cond) {
	c.keep(d, func(d hw) { c.choose(d, c.arg(n), c.arg(m), codes[k]) })
}

// choose is x if the condition holds and otherwise y.
func (c *asm) choose(d hw, x, y arg, cc byte) {
	if x.is(d) {
		x, y, cc = y, x, cc^1
	}
	c.move(d, y)
	c.op(wide, 0x0F40|uint32(cc), d, x)
}

// numbers gives the number of each call on Linux.
var numbers = [...]uint64{
	native.SysExit: 231, native.SysRead: 0, native.SysWrite: 1, native.SysOpen: 257, native.SysMmap: 9, native.SysMunmap: 11,
	native.SysFstat: 5, native.SysEntropy: 318, native.SysSignal: 13, native.SysAffinity: 204, native.SysClone: 56,
	native.SysLeave: 60, native.SysFutex: 202, native.SysTimer: 38, native.SysAltStack: 131, native.SysReturn: 15,
	native.SysDup: 292, native.SysDirectory: 80, native.SysClosing: 436, native.SysProgram: 59,
	native.SysThread: 186, native.SysTell: 200,
}

func (c *asm) Invoke(number int) {
	c.load(rax, uint64(number))
	c.bytes(0x0F, 0x05)
	c.move(rdi, in(rax))
}

func (c *asm) Syscall(what int) {
	if what == native.SysClone {
		// The last two arguments are the other way round here, and what is
		// given for one of them is 0.
		c.move(r10, in(r8))
		c.load(r8, 0)
	}
	c.Invoke(int(numbers[what]))
	c.op(wide, 0xF7, 3, in(rdi)) // neg
	c.with(wide, cmp, in(rax), -4095)
	c.op(wide, 0x0F42, rdi, in(rax)) // cmovb
}
