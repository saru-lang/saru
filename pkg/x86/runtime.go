package x86

import (
	"github.com/saru-lang/saru/pkg/ir"
	"github.com/saru-lang/saru/pkg/macho"
	"github.com/saru-lang/saru/pkg/native"
)

const tooOld = "this processor is too old for the program, which needs x86-64-v3: AVX2, FMA and BMI\n"

// Begin ends the program if the processor lacks something that the code uses,
// or the system does not keep the registers for vectors.
func (c *compiler) Begin() {
	ask := func(leaf uint64, r hw, bits int) {
		c.load(rax, leaf)
		c.load(rcx, 0)
		c.bytes(0x0F, 0xA2) // cpuid
		c.with(0, and, in(r), bits)
		c.with(0, cmp, in(r), bits)
		c.Bcond(native.Ne, "old processor")
	}
	c.load(rax, 0)
	c.bytes(0x0F, 0xA2)
	c.with(0, cmp, in(rax), 7)
	c.Bcond(native.Lo, "old processor")
	first := 1<<12 | 1<<23 | 1<<27 | 1<<28 // FMA, popcnt, xgetbv and AVX
	if c.Demanding {
		first |= 1 << 16 // which means nothing, so no processor has it
	}
	ask(1, rcx, first)
	ask(7, rbx, 1<<3|1<<5|1<<8) // BMI1, AVX2 and BMI2
	ask(0x80000001, rcx, 1<<5)  // lzcnt
	c.load(rcx, 0)
	c.bytes(0x0F, 0x01, 0xD0) // xgetbv
	c.with(0, and, in(rax), 6)
	c.with(0, cmp, in(rax), 6)
	c.Bcond(native.Eq, "new processor")
	c.Label("old processor")
	c.Load(0, 2)
	c.Adr(1, c.Data(tooOld))
	c.Load(2, uint64(len(tooOld)))
	c.Syscall(native.SysWrite)
	c.Load(0, ir.ExitProcessor)
	c.Syscall(native.SysExit)
	c.Label("new processor")
}

// Strict and Pin have nothing to do: Plain gives the one NaN where it matters,
// and constants are read from the program.
func (c *compiler) Strict() {}
func (c *compiler) Pin()    {}

func (c *compiler) Copy() {
	c.with(wide, cmp, in(rdx), 16)
	c.Bcond(native.Lo, "copy few")
	c.with(wide, cmp, in(rdx), 32)
	c.Bcond(native.Hi, "copy many")
	c.vex(loadV, 0, nothing, at(rsi, 0))
	c.vex(loadV, 1, nothing, indexed(rsi, rdx, 0, -16))
	c.vex(storeV, 0, nothing, at(rdi, 0))
	c.vex(storeV, 1, nothing, indexed(rdi, rdx, 0, -16))
	c.Ret()
	c.Label("copy many")
	c.vex(loadV|v256, 2, nothing, indexed(rsi, rdx, 0, -32)) // the last ones go last
	c.op(wide, 0x8D, r10, indexed(rdi, rdx, 0, -32))
	c.Label("copy more")
	c.with(wide, cmp, in(rdx), 64)
	c.Bcond(native.Ls, "copy rest")
	c.vex(loadV|v256, 0, nothing, at(rsi, 0))
	c.vex(loadV|v256, 1, nothing, at(rsi, 32))
	c.vex(storeV|v256, 0, nothing, at(rdi, 0))
	c.vex(storeV|v256, 1, nothing, at(rdi, 32))
	c.with(wide, add, in(rsi), 64)
	c.with(wide, add, in(rdi), 64)
	c.with(wide, sub, in(rdx), 64)
	c.B("copy more")
	c.Label("copy rest")
	c.with(wide, cmp, in(rdx), 32)
	c.Bcond(native.Ls, "copy last")
	c.vex(loadV|v256, 0, nothing, at(rsi, 0))
	c.vex(storeV|v256, 0, nothing, at(rdi, 0))
	c.Label("copy last")
	c.vex(storeV|v256, 2, nothing, at(r10, 0))
	c.Ret()
	c.Label("copy few")
	for _, s := range []struct {
		size int
		w    flags
		next string
	}{{8, wide, "copy 7"}, {4, 0, "copy 3"}} {
		c.with(wide, cmp, in(rdx), s.size)
		c.Bcond(native.Lo, s.next)
		c.op(s.w, 0x8B, r11, at(rsi, 0))
		c.op(s.w, 0x8B, rcx, indexed(rsi, rdx, 0, -s.size))
		c.op(s.w, 0x89, r11, at(rdi, 0))
		c.op(s.w, 0x89, rcx, indexed(rdi, rdx, 0, -s.size))
		c.Ret()
		c.Label(s.next)
	}
	c.test(in(rdx))
	c.Bcond(native.Eq, "copied")
	c.op(0, 0x0FB6, rcx, at(rsi, 0))
	c.op(low, 0x88, rcx, at(rdi, 0))
	c.op(0, 0x0FB6, rcx, indexed(rsi, rdx, 0, -1))
	c.op(low, 0x88, rcx, indexed(rdi, rdx, 0, -1))
	c.op(wide, 0xC1, 5, in(rdx), 1)
	c.op(0, 0x0FB6, rcx, indexed(rsi, rdx, 0, 0))
	c.op(low, 0x88, rcx, indexed(rdi, rdx, 0, 0))
	c.Label("copied")
	c.Ret()
}

func (c *compiler) Same() {
	// answer says whether all bytes of a register are ones.
	answer := func(x hw, size vop, all int) {
		c.vex(signs|size, rcx, nothing, in(x))
		c.with(0, cmp, in(rcx), all)
		c.truth(rdi, native.Eq)
		c.Ret()
	}
	c.with(wide, cmp, in(rdx), 16)
	c.Bcond(native.Ls, "same few")
	c.with(wide, cmp, in(rdx), 32)
	c.Bcond(native.Hi, "same many")
	c.vex(loadV, 0, nothing, at(rdi, 0))
	c.vex(loadV, 1, nothing, indexed(rdi, rdx, 0, -16))
	c.vex(sameB, 0, 0, at(rsi, 0))
	c.vex(sameB, 1, 1, indexed(rsi, rdx, 0, -16))
	c.vex(andV, 0, 0, in(1))
	answer(0, 0, 0xFFFF)
	c.Label("same many")
	c.with(wide, sub, in(rdx), 32) // where the last 32 bytes start
	c.load(r10, 0)
	c.with(wide, sub, in(rdx), 32)
	c.Bcond(native.Le, "same some")
	c.Label("same blocks")
	for i := range hw(2) {
		c.vex(loadV|v256, i, nothing, indexed(rdi, r10, 0, 32*int(i)))
		c.vex(sameB|v256, i, i, indexed(rsi, r10, 0, 32*int(i)))
	}
	c.vex(andV|v256, 0, 0, in(1))
	c.vex(signs|v256, rcx, nothing, in(0))
	c.with(0, cmp, in(rcx), -1)
	c.Bcond(native.Ne, "differ")
	c.with(wide, add, in(r10), 64)
	c.op(wide, cmp, r10, in(rdx))
	c.Bcond(native.Lt, "same blocks")
	// At most 64 bytes are left, of which the last 32 come behind this.
	c.with(wide, add, in(rdx), 32)
	c.op(wide, cmp, r10, in(rdx))
	c.Bcond(native.Ge, "same end")
	c.B("same more")
	c.Label("same some")
	c.with(wide, add, in(rdx), 32)
	c.Label("same more")
	c.vex(loadV|v256, 0, nothing, indexed(rdi, r10, 0, 0))
	c.vex(sameB|v256, 0, 0, indexed(rsi, r10, 0, 0))
	c.vex(signs|v256, rcx, nothing, in(0))
	c.with(0, cmp, in(rcx), -1)
	c.Bcond(native.Ne, "differ")
	c.with(wide, add, in(r10), 32)
	c.op(wide, cmp, r10, in(rdx))
	c.Bcond(native.Lo, "same more")
	c.Label("same end")
	c.vex(loadV|v256, 0, nothing, indexed(rdi, rdx, 0, 0))
	c.vex(sameB|v256, 0, 0, indexed(rsi, rdx, 0, 0))
	answer(0, v256, -1)
	c.Label("differ")
	c.load(rdi, 0)
	c.Ret()
	c.Label("same few")
	c.test(in(rdx))
	c.Bcond(native.Eq, "all same")
	c.short(0, rdi, rdx, "same x")
	c.short(1, rsi, rdx, "same y")
	c.vex(xorV, 0, 0, in(1))
	c.vex(testV, 0, nothing, in(0))
	c.truth(rdi, native.Eq)
	c.Ret()
	c.Label("all same")
	c.load(rdi, 1)
	c.Ret()
}

// short leaves in d the n bytes at from, of which there are 1 to 16, and zeros
// after them. How many there are changes nothing about the way it goes, so
// there is nothing to foresee. It changes r11.
func (c *compiler) short(d, from, n hw, name string) {
	cross, done := name+" cross", name+" done"
	c.op(0, 0x8B, r11, in(from))
	c.with(0, and, in(r11), 4095)
	c.with(0, cmp, in(r11), 4080)
	c.Bcond(native.Hi, cross)
	c.op(wide, 0x8D, r11, text(c.Data(native.FirstOnes), 16))
	c.op(wide, sub, r11, in(n))
	c.vex(loadV, d, nothing, at(from, 0))
	c.vex(andV, d, d, at(r11, 0))
	c.B(done)
	c.Label(cross)
	c.op(wide, 0x8D, r11, text(c.Data(native.MovedDown), 16))
	c.op(wide, sub, r11, in(n))
	c.vex(loadV, d, nothing, indexed(from, n, 0, -16))
	c.vex(lookup, d, d, at(r11, 0))
	c.Label(done)
}

func (c *compiler) Short() {
	c.short(0, rdi, rsi, "digest")
	c.vex(storeX, 0, nothing, in(r10))
	c.vex(take8, 0, nothing, in(r8), 1)
}

// Fold takes n where the instruction wants it, which has to be d.
func (c *compiler) Fold(d, n, m reg) {
	if d != 2 {
		panic("a product has its place")
	}
	c.move(rdx, c.arg(n))
	c.vex(mulX, rdx, r11, c.arg(m))
	c.op(wide, xor, rdx, in(r11))
}

// All that a thread reads is in the order in which others wrote it, so Observe
// is a load like any other. A store may wait until after the loads that follow
// it, and Release must not, so it is an exchange.
func (c *compiler) Observe(d, from reg) { c.Ldr(d, from, 0) }
func (c *compiler) Release(x, to reg)   { c.release(x, at(home(to), 0)) }

func (c *compiler) release(x reg, to arg) {
	if x == zero {
		c.load(rcx, 0)
	} else {
		c.move(rcx, c.arg(x))
	}
	c.op(wide, 0x87, rcx, to)
}

// Advance changes r11 and rcx.
func (c *compiler) Advance(old, now, n, to reg) {
	word := at(c.bring(to, r11), 0)
	c.Mov(old, n)
	c.op(wide|locked, 0x0FC1, home(old), word) // xadd
	c.Add(now, old, n)
}

// Exchange changes rax.
func (c *compiler) Exchange(to, before, after reg, other string) {
	c.move(rax, c.arg(before))
	c.op(wide|locked, 0x0FB1, home(after), at(home(to), 0)) // cmpxchg
	c.Bcond(native.Ne, other)
}

// Lock changes rcx. It only reads while somebody else is there.
func (c *compiler) Lock(to reg) {
	try, wait, done := c.Unique("lock"), c.Unique("wait"), c.Unique("locked")
	word := at(home(to), 0)
	c.Label(try)
	c.load(rcx, 1)
	c.op(wide, 0x87, rcx, word)
	c.test(in(rcx))
	c.Bcond(native.Eq, done)
	c.Label(wait)
	c.pause()
	c.test(word)
	c.Bcond(native.Ne, wait)
	c.B(try)
	c.Label(done)
}

func (c *compiler) pause() { c.bytes(0xF3, 0x90) }

// Reserve may count further than the limit, which nobody minds.
func (c *compiler) Reserve(d, to, limit reg, full string) {
	word := at(home(to), 0)
	c.op(wide, 0x39, home(limit), word)
	c.Bcond(native.Hs, full)
	c.load(rcx, 1)
	c.op(wide|locked, 0x0FC1, rcx, word)
	c.op(wide, cmp, rcx, in(home(limit)))
	c.Bcond(native.Hs, full)
	c.Mov(d, 17)
}

// atomic says that an instruction for the scheduler takes its arguments and
// gives its result like a call.
func atomic(v *ir.Value) bool { return v.Sym == "swap" || v.Sym == "exchange" || v.Sym == "add" }

// machine writes one of the few instructions that the scheduler asks for.
func (c *compiler) machine(v *ir.Value) {
	// given gives the register with an argument. No register is kept for one
	// that is a constant.
	given := func(i int, t hw) hw {
		if x := v.Args[i]; x.Op == ir.Const {
			c.load(t, uint64(x.Imm))
			return t
		}
		return c.word(v.Args[i], t)
	}
	// where gives the word that v works on.
	where := func() arg { return at(given(0, r11), int(v.Imm)) }
	switch v.Sym {
	case "get", "observe":
		c.out(v, func(d hw) { c.move(d, where()) })
	case "put":
		to := where()
		if n := v.Args[1]; n.Op == ir.Const && n.Imm == int64(int32(n.Imm)) {
			c.op(wide, 0xC7, 0, to, small(int(n.Imm))...)
		} else {
			c.op(wide, 0x89, given(1, rcx), to)
		}
	case "count":
		to := where()
		if n := v.Args[1]; n.Op == ir.Const && n.Imm == int64(int32(n.Imm)) {
			c.with(wide, add, to, int(n.Imm))
		} else {
			c.op(wide, 0x01, given(1, rcx), to)
		}
	case "release":
		to := where()
		c.move(rcx, in(given(1, rcx)))
		c.op(wide, 0x87, rcx, to)
	case "self":
		c.out(v, func(d hw) { c.move(d, at(r15, 8*native.HeapSelf)) })
	case "end":
		c.out(v, func(d hw) { c.move(d, at(r15, 8*native.HeapStack)) })
	case "room":
		c.out(v, func(d hw) {
			c.move(d, in(rsp))
			c.op(wide, sub, d, at(r15, 8*native.HeapStack))
		})
	case "pause":
		c.pause()
	default:
		c.Pass(v, func() {
			word := at(rdi, int(v.Imm))
			switch v.Sym {
			case "swap":
				c.op(wide, 0x87, rsi, word)
				c.move(rdi, in(rsi))
			case "add":
				c.op(wide|locked, 0x0FC1, rsi, word)
				c.move(rdi, in(rsi))
			case "exchange":
				c.move(rax, in(rsi))
				c.op(wide|locked, 0x0FB1, rdx, word)
				c.move(rdi, in(rax))
			}
		})
	}
}

// Clock asks the system, since only it knows how fast the counter of the
// processor runs.
func (c *compiler) Clock() {
	c.Subi(sp, sp, 16)
	c.load(rdi, 1) // the time that never goes back
	c.move(rsi, in(rsp))
	c.load(rax, 228) // clock_gettime
	c.bytes(0x0F, 0x05)
	c.op(wide, 0x69, rdi, at(rsp, 0), small(1000000000)...)
	c.op(wide, add, rdi, at(rsp, 8))
	c.Addi(sp, sp, 16)
}

// Interrupted gives the handler words of its own in place of those behind the
// state of the heap, which what it interrupted may be using. The word at the
// end of the stack is where a function that calls no other returns to.
func (c *compiler) Interrupted() {
	const pc, stack = 21, 20
	c.op(wide, 0x8D, r15, at(rsp, -256-8*c.ExtraAt()))
	c.Ldr(3, 2, pc)
	c.Ldr(4, 2, stack)
	c.Ldr(4, 4, 0)
}

// Only macOS has a library.
func (c *compiler) Library(name string) { panic("there is no library with " + name) }
func (c *compiler) Ask(name string)     { c.Library(name) }

func (c *compiler) Foreign(what macho.Need, _, _ string) { c.Library(what.Symbol) }

// Moment leaves out r15, which stands for register 28.
func (c *compiler) Moment() native.Moment {
	return native.Moment{Result: 13, Program: 21, Thread: 12, Words: [][2]int{{5, 7}, {13, 10}}}
}

// Floating finds the vectors where xsave has put them: their lower halves, a
// word with a bit for each part that is there, and the upper halves. A part that
// is not there is 0.
func (c *compiler) Floating(at int, out bool) int {
	const area, lower, there, upper = 28, 58, 64, 72
	c.Ldr(6, 2, area)
	some := func(first, n int) {
		for i := range n {
			if out {
				c.Ldr(3, 6, first+i)
				c.Str(3, 4, at)
			} else {
				c.Ldr(3, 4, at)
				c.Str(3, 6, first+i)
			}
			at++
		}
	}
	some(0, lower)
	some(upper, 32)
	if out {
		some(there, 1)
		return at
	}
	// The other parts are not of the coroutine, and stay as they are.
	c.Ldr(3, 6, there)
	c.Lsri(3, 3, 3)
	c.Lsli(3, 3, 3)
	c.Ldr(5, 4, at)
	c.Andi(5, 5, 7)
	c.Add(3, 3, 5)
	c.Str(3, 6, there)
	return at + 1
}
