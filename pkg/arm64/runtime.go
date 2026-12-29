package arm64

import (
	"slices"

	"github.com/saru-lang/saru/pkg/ir"
	"github.com/saru-lang/saru/pkg/macho"
	"github.com/saru-lang/saru/pkg/native"
)

func (c *compiler) Copy() {
	c.Cmpi(2, 16)
	c.Bcond(lo, "copy few")
	c.Add(3, 1, 2)
	c.near(loadQ, 2, 3, -16) // the last 16 bytes go last
	c.Add(3, 0, 2)
	c.Subi(2, 2, 16)
	c.Label("copy more")
	c.Cmpi(2, 32)
	c.Bcond(lo, "copy rest")
	c.emit(0xACC10400 | 1<<5) // ldp q0, q1, [x1], #32
	c.emit(0xAC810400)        // stp q0, q1, [x0], #32
	c.Subi(2, 2, 32)
	c.B("copy more")
	c.Label("copy rest")
	c.Cbz(2, "copy last")
	c.near(loadQ, 0, 1, 0)
	c.near(storeQ, 0, 0, 0)
	c.Cmpi(2, 16)
	c.Bcond(ls, "copy last")
	c.near(loadQ, 0, 1, 16)
	c.near(storeQ, 0, 0, 16)
	c.Label("copy last")
	c.near(storeQ, 2, 3, -16)
	c.Ret()
	c.Label("copy few")
	c.Cmpi(2, 8)
	c.Bcond(lo, "copy 7")
	c.near(loadX, 16, 1, 0)
	c.Add(1, 1, 2)
	c.near(loadX, 17, 1, -8)
	c.near(storeX, 16, 0, 0)
	c.Add(0, 0, 2)
	c.near(storeX, 17, 0, -8)
	c.Ret()
	c.Label("copy 7")
	c.Cmpi(2, 4)
	c.Bcond(lo, "copy 3")
	c.near(loadW, 16, 1, 0)
	c.Add(1, 1, 2)
	c.near(loadW, 17, 1, -4)
	c.near(storeW, 16, 0, 0)
	c.Add(0, 0, 2)
	c.near(storeW, 17, 0, -4)
	c.Ret()
	c.Label("copy 3")
	c.Cbz(2, "copied")
	c.Ldrb(16, 1, 0)
	c.Lsri(3, 2, 1)
	c.LdrbIndex(17, 1, 3)
	c.StrbIndex(17, 0, 3)
	c.Strb(16, 0, 0)
	c.Subi(3, 2, 1)
	c.LdrbIndex(17, 1, 3)
	c.StrbIndex(17, 0, 3)
	c.Label("copied")
	c.Ret()
}

func (c *compiler) Same() {
	c.Cmpi(2, 16)
	c.Bcond(ls, "same few")
	// differs leaves in x16 whether v0 has a bit that is set.
	differs := func() {
		c.rrr(0x6EA0A400, 0, 0, 0) // umaxp by 32 bits
		c.fmovX(16, 0)
	}
	c.Cmpi(2, 64)
	c.Bcond(lo, "same some")
	c.Label("same blocks")
	for i := range 4 {
		c.imm12(0x3DC00000, reg(i), 0, i)
	}
	for i := range 4 {
		c.imm12(0x3DC00000, reg(4+i), 1, i)
	}
	for i := range reg(4) {
		c.rrr(eorV, i, i, 4+i)
	}
	c.rrr(orrV, 0, 0, 1)
	c.rrr(orrV, 2, 2, 3)
	c.rrr(orrV, 0, 0, 2)
	differs()
	c.Cbnz(16, "differ")
	c.Addi(0, 0, 64)
	c.Addi(1, 1, 64)
	c.Subi(2, 2, 64)
	c.Cmpi(2, 64)
	c.Bcond(hs, "same blocks")
	c.Cbz(2, "all same")
	// The last 64 bytes begin with some that were compared before.
	c.Add(0, 0, 2)
	c.Subi(0, 0, 64)
	c.Add(1, 1, 2)
	c.Subi(1, 1, 64)
	c.Load(2, 64)
	c.B("same blocks")
	c.Label("same some")
	c.Subi(2, 2, 16) // where the last 16 bytes start
	c.Load(3, 0)
	c.Label("same more")
	c.rrr(0x3CE06800, 0, 0, 3) // ldr q0, [x0, x3]
	c.rrr(0x3CE06800, 1, 1, 3)
	c.rrr(eorV, 0, 0, 1)
	differs()
	c.Cbnz(16, "differ")
	c.Cmp(3, 2)
	c.Bcond(eq, "all same")
	c.Addi(3, 3, 16)
	c.Cmp(3, 2)
	c.Csel(3, 3, 2, lo)
	c.B("same more")
	c.Label("differ")
	c.Load(0, 0)
	c.Ret()
	c.Label("same few")
	c.Cbz(2, "all same")
	c.short(0, 0, 2, "same x")
	c.short(1, 1, 2, "same y")
	c.rrr(eorV, 0, 0, 1)
	differs()
	c.Cmpi(16, 0)
	c.cset(0, eq)
	c.Ret()
	c.Label("all same")
	c.Load(0, 1)
	c.Ret()
}

// short leaves in v[d] the n bytes at from, of which there are 1 to 16, and
// zeros after them. How many there are changes nothing about the way it goes,
// so there is nothing to foresee. It changes x16 and v2.
func (c *compiler) short(d, from, n reg, name string) {
	cross, done := name+" cross", name+" done"
	c.Andi(16, from, 4095)
	c.Cmpi(16, 4080)
	c.Bcond(hi, cross)
	c.one(quad, d, from)
	c.Adr(16, c.Data(native.FirstOnes))
	c.Addi(16, 16, 16)
	c.Sub(16, 16, n)
	c.one(quad, 2, 16)
	c.rrr(andV, d, d, 2)
	c.B(done)
	c.Label(cross)
	c.Add(16, from, n)
	c.near(loadQ, d, 16, -16)
	c.Adr(16, c.Data(native.MovedDown))
	c.Addi(16, 16, 16)
	c.Sub(16, 16, n)
	c.one(quad, 2, 16)
	c.rrr(tblB, d, d, 2)
	c.Label(done)
}

func (c *compiler) Short() {
	c.short(0, 0, 1, "digest")
	c.fmovX(3, 0)
	c.emit(0x4E183C00 | 4) // mov x4, v0.d[1]
}

func (c *compiler) Fold(d, n, m reg) {
	c.Mul(16, n, m)
	c.umulh(17, n, m)
	c.Eor(d, 16, 17)
}

func (a *asm) Blr(r reg)            { a.one(0xD63F0000, 0, r) }
func (a *asm) Br(r reg)             { a.one(0xD61F0000, 0, r) }
func (a *asm) claim(t, at reg)      { a.one(0xC85FFC00, t, at) }     // ldaxr
func (a *asm) settle(ok, t, at reg) { a.rrr(0xC800FC00, t, at, ok) } // stlxr
func (a *asm) Release(t, at reg)    { a.one(0xC89FFC00, t, at) }     // stlr
func (a *asm) Observe(t, at reg)    { a.one(0xC8DFFC00, t, at) }     // ldar

// Begin has nothing to do: every processor that the code runs on has all that
// it uses.
func (c *compiler) Begin() {}

func (c *compiler) Strict() {
	c.Load(9, 1<<25)
	c.emit(0xD51B4400 | 9) // every NaN that an operation gives is the same one
}

// Lock changes x7 to x9.
func (c *compiler) Lock(at reg) {
	again := c.Unique("lock")
	c.Load(7, 1)
	c.Label(again)
	c.claim(8, at)
	c.Cbnz(8, again)
	c.settle(9, 7, at)
	c.Cbnz(9, again)
}

// Advance changes x11.
func (c *compiler) Advance(old, now, n, at reg) {
	again := c.Unique("claim")
	c.Label(again)
	c.claim(old, at)
	c.Add(now, old, n)
	c.settle(11, now, at)
	c.Cbnz(11, again)
}

// Exchange changes x3 and x4.
func (c *compiler) Exchange(at, before, after reg, other string) {
	c.claim(3, at)
	c.Cmp(3, before)
	c.Bcond(ne, other)
	c.settle(4, after, at)
	c.Cbnz(4, other)
}

// Reserve changes x9 and x10.
func (c *compiler) Reserve(d, at, limit reg, full string) {
	again := c.Unique("count")
	c.Label(again)
	c.claim(d, at)
	c.Cmp(d, limit)
	c.Bcond(hs, full)
	c.Addi(9, d, 1)
	c.settle(10, 9, at)
	c.Cbnz(10, again)
}

func (a *asm) swapWord(old, value, at reg) {
	a.emit(0xF8E08000 | uint32(value)<<16 | uint32(at)<<5 | uint32(old))
} // swpal
func (a *asm) addWord(old, n, at reg) {
	a.emit(0xF8E00000 | uint32(n)<<16 | uint32(at)<<5 | uint32(old))
} // ldaddal
func (a *asm) exchangeWord(old, value, at reg) {
	a.emit(0xC8E0FC00 | uint32(old)<<16 | uint32(at)<<5 | uint32(value)) // casal
}

// atomic says that an instruction for the scheduler takes its arguments and
// gives its result like a call.
func atomic(v *ir.Value) bool { return v.Sym == "swap" || v.Sym == "exchange" || v.Sym == "add" }

// machine writes one of the few instructions that the scheduler asks for.
func (c *compiler) machine(v *ir.Value) {
	at := int(v.Imm)
	// place gives a register for the address of the word.
	place := func(base reg) reg {
		if at == 0 {
			return base
		}
		if at < 0 {
			c.Subi(16, base, -at)
		} else {
			c.Addi(16, base, at)
		}
		return 16
	}
	// given gives a register for the value. A constant is part of the
	// instruction, so a register that another use of it has may be taken here.
	given := func() reg {
		if x := v.Args[1]; x.Op == ir.Const && x.Imm != 0 {
			c.Make(x, 15)
			return 15
		}
		return c.In(v.Args[1], 15)
	}
	switch v.Sym {
	case "get":
		c.Out(v, func(d reg) {
			if n := c.In(v.Args[0], 16); at < 0 {
				c.near(loadX, d, n, at)
			} else {
				c.Ldr(d, n, at/8)
			}
		})
	case "put":
		c.Str(given(), c.In(v.Args[0], 16), at/8)
	case "count":
		n, base := given(), c.In(v.Args[0], 16)
		c.Ldr(17, base, at/8)
		c.Add(17, 17, n)
		c.Str(17, base, at/8)
	case "observe":
		c.Out(v, func(d reg) { c.Observe(d, place(c.In(v.Args[0], 16))) })
	case "release":
		c.Release(given(), place(c.In(v.Args[0], 16)))
	case "self":
		c.Out(v, func(d reg) { c.Ldr(d, 28, native.HeapSelf) })
	case "end":
		c.Out(v, func(d reg) { c.Ldr(d, 28, native.HeapStack) })
	case "room":
		c.Out(v, func(d reg) {
			c.Ldr(16, 28, native.HeapStack)
			c.Addi(17, sp, 0)
			c.Sub(d, 17, 16)
		})
	case "pause":
		c.emit(0xD5033FDF) // isb
	default:
		c.Pass(v, func() { c.atomic(v.Sym, place(0)) })
	}
}

// atomic changes the word at an address and leaves in x0 what was there. Not
// every processor that Linux runs on does this in one instruction.
func (c *compiler) atomic(name string, at reg) {
	if !c.Linux {
		switch name {
		case "swap":
			c.swapWord(0, 1, at)
		case "add":
			c.addWord(0, 1, at)
		case "exchange":
			c.exchangeWord(1, 2, at)
			c.Mov(0, 1)
		}
		return
	}
	again, end := c.Unique("again"), c.Unique("end")
	c.Mov(5, at)
	c.Label(again)
	c.claim(0, 5)
	switch name {
	case "swap":
		c.Mov(3, 1)
	case "add":
		c.Add(3, 0, 1)
	case "exchange":
		c.Mov(3, 2)
		c.Cmp(0, 1)
		c.Bcond(ne, end)
	}
	c.settle(4, 3, 5)
	c.Cbnz(4, again)
	c.Label(end)
}

func (c *compiler) Clock() {
	c.emit(0xD53BE040 | 1) // cntvct_el0
	c.emit(0xD53BE000 | 2) // cntfrq_el0
	c.Load(3, 1000000000)
	c.Udiv(0, 1, 2)
	c.Msub(1, 0, 2, 1)
	c.Mul(1, 1, 3)
	c.Udiv(1, 1, 2)
	c.Madd(0, 0, 3, 1)
}

// Ask takes the result for an int of C, of which -1 stands for the error that the
// function left behind.
func (c *compiler) Ask(name string) {
	end := c.Unique("end")
	c.Subi(sp, sp, 16)
	c.Str(lr, sp, 0)
	c.Library(name)
	c.emit(0x93407C00) // sxtw x0, w0
	c.Cmni(0, 1)
	c.Bcond(ne, end)
	c.Library("___error")
	c.emit(0xB9800000) // ldrsw x0, [x0]
	c.Sub(0, zr, 0)
	c.Label(end)
	c.Pin()
	c.Ldr(lr, sp, 0)
	c.Addi(sp, sp, 16)
}

// Foreign finds the arguments in the first registers for words, where C wants the
// floats in registers of their own and the others without gaps.
func (c *compiler) Foreign(what macho.Need, args, result string) {
	c.Subi(sp, sp, 16)
	c.Str(lr, sp, 0)
	words, floats := reg(0), reg(0)
	for i, kind := range args {
		if kind == 'f' {
			c.Mov(vector+floats, reg(i))
			floats++
		} else {
			if words != reg(i) {
				c.Mov(words, reg(i))
			}
			words++
		}
	}
	c.reach(what)
	switch result {
	case "float":
		c.Mov(0, vector)
	case "bool":
		c.Andi(0, 0, 1)
	case "u8":
		c.Andi(0, 0, 1<<8-1)
	case "u16":
		c.Andi(0, 0, 1<<16-1)
	case "u32":
		c.Andi(0, 0, 1<<32-1)
	case "1", "2", "3", "4":
		for i := range int(result[0] - '0') {
			c.Mov(reg(i), vector+reg(i))
		}
	}
	c.Pin()
	c.Ldr(lr, sp, 0)
	c.Addi(sp, sp, 16)
}

func (c *compiler) Library(name string) { c.reach(macho.Need{Symbol: name}) }

func (c *compiler) reach(what macho.Need) {
	n := slices.Index(c.Needs, what)
	if n < 0 {
		n = len(c.Needs)
		c.Needs = append(c.Needs, what)
	}
	if !c.HasCoroutines {
		c.Adr(16, "imports")
		c.Ldr(16, 16, n)
		c.Blr(16)
		return
	}
	// It may need more of the stack than a coroutine has.
	same := c.Unique("same")
	c.Addi(17, sp, 0)
	c.Ldr(16, 28, native.HeapLoop)
	c.Cbz(16, same)
	c.Addi(sp, 16, 0)
	c.Label(same)
	c.Subi(sp, sp, 16)
	c.Str(17, sp, 0)
	c.Adr(16, "imports")
	c.Ldr(16, 16, n)
	c.Blr(16)
	c.Ldr(17, sp, 0)
	c.Addi(sp, 17, 0)
}

func (c *compiler) Interrupted() {
	pc, link := 55, 53
	if !c.Linux {
		c.Ldr(2, 2, 6)
		pc, link = 34, 32
	}
	c.Ldr(3, 2, pc)
	c.Ldr(4, 2, link)
}

func (c *compiler) Moment() native.Moment {
	first := 2
	if c.Linux {
		first = 23
	}
	// Behind the registers come the stack, the place in the program and the flags.
	return native.Moment{Result: first, Program: first + 32, Thread: first + 28, Words: [][2]int{{first, 28}, {first + 29, 5}}}
}

func (c *compiler) Floating(at int, out bool) int {
	first := 36 // the 32 vectors, and the two words for how to compute
	if c.Linux {
		first = 59
	}
	for i := range 65 {
		if out {
			c.Ldr(3, 2, first+i)
			c.Str(3, 4, at+i)
		} else {
			c.Ldr(3, 4, at+i)
			c.Str(3, 2, first+i)
		}
	}
	return at + 65
}
