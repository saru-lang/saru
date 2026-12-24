package arm64

import "github.com/saru-lang/saru/pkg/ir"

const (
	ExitBadArguments = ir.ExitBadArguments
	ExitPrecondition = ir.ExitPrecondition
	ExitNoMemory     = ir.ExitNoMemory
	ExitNoStack      = ir.ExitNoStack
	ExitLeak         = ir.ExitLeak
)

// x28 points at the state of the heap: a list of free blocks for each size,
// the unused part of the current chunk, and the count of bytes in use.
//
// Blocks of up to 1 KB come in steps of 16 bytes, larger ones in powers of
// two. A block beyond 1 MB has pages of its own. When a sequence grows beyond
// 128 KB it gets far more addresses than it needs, which cost nothing until
// they are written to, so that it hardly ever moves again. A process has room
// for some 100,000 such sequences.
const (
	fine      = 64 // blocks of 16*n bytes are in list n
	classes   = fine + 12
	heapNext  = classes
	heapEnd   = classes + 1
	heapLive  = classes + 2
	heapStack = classes + 3
	heapSeed  = classes + 4
	heapWords = classes + 6
	// The rest is there in a program with parallel calls.
	heapCrew  = classes + 6
	heapBusy  = classes + 7
	heapSpare = classes + 8
	heapLeft  = heapSpare + classes
	// And these in a program with tasks.
	heapSelf = heapLeft + classes     // the worker
	heapLoop = heapLeft + classes + 1 // where its loop waits
	heapPeer = heapLeft + classes + 2 // the heap of another thread

	chunkSize = 1 << 20
	farSize   = 1 << 17
	reserved  = 1 << 30

	// stackSize is what a program may use of the 8 MB that macOS gives it.
	stackSize = 7 << 20
)

// start is where the program begins: x0 counts its arguments, x1 points at them.
func (c *compiler) start() {
	c.label("start")
	c.mark(ir.Place{Fn: "starting"})
	if c.linux {
		// The count lies on the stack, and the arguments after it.
		c.addi(1, sp, 8)
		c.ldr(0, sp, 0)
	}
	c.mov(19, 0)
	c.mov(20, 1)
	c.subi(sp, sp, 8*c.heapWords())
	c.addi(28, sp, 0)
	for i := range c.heapWords() {
		c.str(zr, 28, i)
	}
	if c.crewed {
		c.subi(sp, sp, 8*crewWords)
		c.addi(0, sp, 0)
		for i := 0; i < crewWords; i++ {
			c.str(zr, 0, i)
		}
		c.str(0, 28, heapCrew)
	}
	c.strict()
	c.load(9, stackSize)
	c.subSP(9, sp, 9)
	c.str(9, 28, heapStack)
	c.addi(0, 28, 8*heapSeed)
	c.load(1, 8)
	c.load(2, 0)
	c.syscall(sysEntropy)
	if c.profiled {
		if c.tasked {
			c.aside()
		}
		c.watch()
	}
	c.pin(func(reg) bool { return true })
	c.mov(0, 19)
	c.mov(1, 20)
	if c.tasked {
		c.mov(2, 1)
		c.mov(1, 0)
		c.adr(0, "program")
		c.bl(beginTasks)
	}
	c.bl("fn main")
}

func (c *compiler) heapWords() int {
	if c.tasked {
		return heapPeer + 2 // an even number
	}
	if c.crewed {
		return heapLeft + classes
	}
	return heapWords
}

func (c *compiler) quit(label string, code int) {
	c.label(label)
	c.load(0, uint64(code))
	c.syscall(sysExit)
}

func (c *compiler) runtime() {
	for _, part := range []struct {
		name string
		make func()
	}{
		{"allocating memory", c.alloc}, {"freeing memory", c.free}, {"growing a sequence", c.grow},
		{"copying memory", c.copy}, {"comparing memory", c.same}, {"hashing", c.digest},
		{"reading arguments", c.parse}, {"reading arguments", c.length}, {"printing", c.printInt},
		{"reading a file", c.readFile}, {"writing", c.write}, {"calling the system", c.asked},
	} {
		c.mark(ir.Place{Fn: part.name})
		part.make()
	}
	if c.tasked {
		c.mark(ir.Place{Fn: "starting threads"})
		c.tasks()
	} else if c.crewed {
		c.mark(ir.Place{Fn: "handing out parallel calls"})
		c.crew()
	}
	c.mark(ir.Place{Fn: "ending"})
	if c.profiled {
		c.sample()
	}
	c.quit("no stack", ExitNoStack)
	c.quit("no memory", ExitNoMemory)
	c.quit("bad arguments", ExitBadArguments)
	c.label("leaks")
	c.ldr(1, 28, heapLive)
	if c.tasked {
		c.leaks()
	}
	c.cbnz(1, "leak")
	c.ret()
	c.quit("leak", ExitLeak)
	c.label("exit")
	c.syscall(sysExit)
}

// class leaves in x2 the list for a block of size bytes and rounds size up to
// what such a block has. It goes to large for a block with its own pages.
func (c *compiler) class(size reg, large string) {
	coarse, end := c.unique("coarse"), c.unique("classed")
	c.cmpi(size, 16*(fine-1))
	c.bcond(hi, coarse)
	c.addi(size, size, 15)
	c.lsri(2, size, 4)
	c.lsli(size, 2, 4)
	c.b(end)
	c.label(coarse)
	c.load(16, chunkSize)
	c.cmp(size, 16)
	c.bcond(hi, large)
	c.subi(2, size, 1)
	c.clz(2, 2)
	c.load(16, 64)
	c.sub(2, 16, 2) // the power of two that the block takes, 10 to 20
	c.load(16, 1)
	c.lsl(size, 16, 2)
	c.addi(2, 2, fine-10)
	c.label(end)
}

func (c *compiler) count(size reg, sign int) {
	if !c.tidy {
		return
	}
	c.ldr(16, 28, heapLive)
	if sign > 0 {
		c.add(16, 16, size)
	} else {
		c.sub(16, 16, size)
	}
	c.str(16, 28, heapLive)
}

// alloc returns x0 bytes of memory in x0, or 0 when none are asked for. It
// changes x0 to x3.
func (c *compiler) alloc() {
	c.label("alloc")
	c.cbz(0, "allocated")
	c.mov(1, 0)
	c.class(1, "alloc pages")
	c.count(1, 1)
	c.addShift(3, 28, 2, 3)
	c.ldr(0, 3, 0)
	c.cbz(0, "fresh")
	c.label("found")
	if c.crewed {
		c.ldr(16, 3, heapLeft)
		c.addi(16, 16, 1)
		c.str(16, 3, heapLeft)
	}
	c.ldr(16, 0, 0)
	c.str(16, 3, 0)
	c.label("allocated")
	c.ret()
	c.label("fresh")
	if c.crewed {
		c.take("found")
	}
	c.ldr(0, 28, heapNext)
	c.ldr(16, 28, heapEnd)
	c.add(3, 0, 1)
	c.cmp(3, 16)
	c.bcond(hi, "chunk")
	c.str(3, 28, heapNext)
	c.ret()
	c.label("chunk")
	c.saveAll()
	c.mov(19, 1)
	c.load(1, chunkSize)
	c.mmap("no memory")
	c.load(5, chunkSize)
	c.add(4, 0, 5)
	c.str(4, 28, heapEnd)
	c.add(6, 0, 19)
	c.str(6, 28, heapNext)
	c.mov(1, 0)
	c.loadAll()
	c.mov(0, 1)
	c.ret()
	c.label("alloc pages")
	c.saveAll()
	c.pages(1)
	c.count(1, 1)
	c.mmap("no memory")
	c.mov(1, 0)
	c.loadAll()
	c.mov(0, 1)
	c.ret()
}

// pages rounds a size up to whole pages.
func (c *compiler) pages(r reg) {
	bits := 14
	if c.linux {
		bits = 16 // the largest that Linux has
	}
	c.load(16, 1<<bits-1)
	c.add(r, r, 16)
	c.lsri(r, r, bits)
	c.lsli(r, r, bits)
}

// saveAll keeps x2 to x15, x19, x20 and the return address while the system
// is called. loadAll gives them back.
func (c *compiler) saveAll() {
	c.subi(sp, sp, 160)
	c.str(lr, sp, 0)
	c.str(19, sp, 1)
	c.str(20, sp, 2)
	for r := reg(2); r < 16; r++ {
		c.str(r, sp, int(r)+1)
	}
}

func (c *compiler) loadAll() {
	c.ldr(lr, sp, 0)
	c.ldr(19, sp, 1)
	c.ldr(20, sp, 2)
	for r := reg(2); r < 16; r++ {
		c.ldr(r, sp, int(r)+1)
	}
	c.addi(sp, sp, 160)
}

// mmap gets x1 bytes of empty pages.
func (c *compiler) mmap(failed string) {
	c.load(0, 0)
	c.load(2, 3)
	c.load(3, 0x1042) // private, no file, nothing set aside
	if c.linux {
		c.load(3, 0x4022)
	}
	c.load(4, ^uint64(0))
	c.load(5, 0)
	c.syscall(sysMmap)
	c.bcond(hs, failed)
}

// free takes back the block at x0 that was asked for with x1 bytes. It changes
// x0 to x3.
func (c *compiler) free() {
	c.label("free")
	c.cbz(1, "freed")
	c.class(1, "free pages")
	c.count(1, -1)
	if c.tidy {
		c.load(16, 0xDDDDDDDDDDDDDDDD)
		c.add(3, 0, 1)
		c.label("poison")
		c.subi(3, 3, 8)
		c.str(16, 3, 0)
		c.cmp(3, 0)
		c.bcond(hi, "poison")
	}
	c.addShift(3, 28, 2, 3)
	c.ldr(16, 3, 0)
	c.str(16, 0, 0)
	c.str(0, 3, 0)
	if c.crewed {
		c.hand()
	}
	c.label("freed")
	c.ret()
	c.label("free pages")
	c.saveAll()
	c.pages(1)
	c.count(1, -1)
	c.syscall(sysMunmap)
	c.loadAll()
	c.ret()
}

// grow makes room for x3 elements of x4 bytes in the memory x0, which holds x1
// elements and has room for x2. It returns the memory in x0 and its new room
// in x1, and changes x0 to x4.
func (c *compiler) grow() {
	c.label("grow")
	c.saveAll()
	c.str(0, sp, 17)
	c.str(1, sp, 18)
	// At least twice the room, and at least 16 bytes.
	c.lsli(5, 2, 1)
	c.cmp(3, 5)
	c.csel(5, 3, 5, hi)
	c.mul(19, 5, 4)
	c.cmpi(19, 16)
	c.bcond(hs, "grows")
	c.load(5, 16)
	c.udiv(5, 5, 4)
	c.mul(19, 5, 4)
	c.label("grows")
	c.mov(20, 5)
	c.load(16, farSize)
	c.cmp(19, 16)
	c.bcond(hi, "grow far")
	c.mov(0, 19)
	c.bl("alloc")
	c.b("grown")
	c.label("grow far")
	c.lsli(5, 19, 4)
	c.load(16, reserved)
	c.cmp(5, 16)
	c.csel(5, 5, 16, hi)
	c.udiv(5, 5, 4)
	c.mul(1, 5, 4)
	c.mov(20, 5)
	c.pages(1)
	c.mov(19, 1)
	c.mmap("no memory")
	c.count(19, 1)
	c.label("grown")
	// Move what is there, and give the old memory back.
	c.mov(19, 0)
	c.ldr(1, sp, 17)
	c.ldr(2, sp, 18)
	c.ldr(4, sp, 5)
	c.mul(2, 2, 4)
	c.bl("copy")
	c.ldr(0, sp, 17)
	c.ldr(1, sp, 3)
	c.ldr(4, sp, 5)
	c.mul(1, 1, 4)
	c.bl("free")
	c.mov(0, 19)
	c.mov(1, 20)
	c.loadAll()
	c.ret()
}

// copy moves x2 bytes from x1 to x0, which do not overlap. It changes x0 to x3.
func (c *compiler) copy() {
	c.label("copy")
	c.cmpi(2, 16)
	c.bcond(lo, "copy few")
	c.add(3, 1, 2)
	c.near(loadQ, 2, 3, -16) // the last 16 bytes go last
	c.add(3, 0, 2)
	c.subi(2, 2, 16)
	c.label("copy more")
	c.cmpi(2, 32)
	c.bcond(lo, "copy rest")
	c.emit(0xACC10400 | 1<<5) // ldp q0, q1, [x1], #32
	c.emit(0xAC810400)        // stp q0, q1, [x0], #32
	c.subi(2, 2, 32)
	c.b("copy more")
	c.label("copy rest")
	c.cbz(2, "copy last")
	c.near(loadQ, 0, 1, 0)
	c.near(storeQ, 0, 0, 0)
	c.cmpi(2, 16)
	c.bcond(ls, "copy last")
	c.near(loadQ, 0, 1, 16)
	c.near(storeQ, 0, 0, 16)
	c.label("copy last")
	c.near(storeQ, 2, 3, -16)
	c.ret()
	c.label("copy few")
	c.cmpi(2, 8)
	c.bcond(lo, "copy 7")
	c.near(loadX, 16, 1, 0)
	c.add(1, 1, 2)
	c.near(loadX, 17, 1, -8)
	c.near(storeX, 16, 0, 0)
	c.add(0, 0, 2)
	c.near(storeX, 17, 0, -8)
	c.ret()
	c.label("copy 7")
	c.cmpi(2, 4)
	c.bcond(lo, "copy 3")
	c.near(loadW, 16, 1, 0)
	c.add(1, 1, 2)
	c.near(loadW, 17, 1, -4)
	c.near(storeW, 16, 0, 0)
	c.add(0, 0, 2)
	c.near(storeW, 17, 0, -4)
	c.ret()
	c.label("copy 3")
	c.cbz(2, "copied")
	c.ldrb(16, 1, 0)
	c.lsri(3, 2, 1)
	c.ldrbIndex(17, 1, 3)
	c.strbIndex(17, 0, 3)
	c.strb(16, 0, 0)
	c.subi(3, 2, 1)
	c.ldrbIndex(17, 1, 3)
	c.strbIndex(17, 0, 3)
	c.label("copied")
	c.ret()
}

// same says in x0 whether x2 bytes at x0 and x1 are equal. It changes x0 to x4.
func (c *compiler) same() {
	c.label("same")
	c.cmpi(2, 16)
	c.bcond(ls, "same few")
	c.subi(2, 2, 8) // where the last 8 bytes start
	c.load(3, 0)
	c.label("same more")
	c.cmp(3, 2)
	c.bcond(hs, "same last")
	c.rrr(0xF8606800, 16, 0, 3)
	c.rrr(0xF8606800, 17, 1, 3)
	c.addi(3, 3, 8)
	c.cmp(16, 17)
	c.bcond(eq, "same more")
	c.label("differ")
	c.load(0, 0)
	c.ret()
	c.label("same last")
	c.rrr(0xF8606800, 16, 0, 2)
	c.rrr(0xF8606800, 17, 1, 2)
	c.cmp(16, 17)
	c.cset(0, eq)
	c.ret()
	c.label("same few")
	c.cbz(2, "all same")
	c.short(0, 0, 2, "same x")
	c.short(1, 1, 2, "same y")
	c.rrr(eorV, 0, 0, 1)
	c.rrr(0x6EA0A400, 0, 0, 0) // umaxp by 32 bits
	c.fmovX(16, 0)
	c.cmpi(16, 0)
	c.cset(0, eq)
	c.ret()
	c.label("all same")
	c.load(0, 1)
	c.ret()
}

// short leaves in v[d] the n bytes at from, of which there are 1 to 16, and
// zeros after them. How many there are changes nothing about the way it goes,
// so there is nothing to foresee. It changes x16 and v2.
func (c *compiler) short(d, from, n reg, name string) {
	cross, done := name+" cross", name+" done"
	c.andi(16, from, must(bitmask(4095)))
	c.cmpi(16, 4080)
	c.bcond(hi, cross)
	c.one(quad, d, from)
	c.adr(16, c.data(masks))
	c.addi(16, 16, 16)
	c.sub(16, 16, n)
	c.one(quad, 2, 16)
	c.rrr(andV, d, d, 2)
	c.b(done)
	c.label(cross)
	c.add(16, from, n)
	c.near(loadQ, d, 16, -16)
	c.adr(16, c.data(shifted))
	c.addi(16, 16, 16)
	c.sub(16, 16, n)
	c.one(quad, 2, 16)
	c.rrr(tblB, d, d, 2)
	c.label(done)
}

// digest hashes x1 bytes at x0, begun with x2, into x0. It changes x0 to x5.
func (c *compiler) digest() {
	const one, two = 0xA0761D6478BD642F, 0xE7037ED1A0B428DB
	// mum folds the product of x3 and x4 into x2.
	mum := func() {
		c.mul(16, 3, 4)
		c.umulh(17, 3, 4)
		c.eor(2, 16, 17)
	}
	c.label("digest")
	c.load(5, one)
	c.eor(2, 2, 1)
	c.cmpi(1, 16)
	c.bcond(ls, "digest few")
	c.add(1, 0, 1) // the end
	c.label("digest more")
	c.near(loadX, 3, 0, 0)
	c.near(loadX, 4, 0, 8)
	c.eor(3, 3, 5)
	c.eor(4, 4, 2)
	mum()
	c.addi(0, 0, 16)
	c.addi(16, 0, 16)
	c.cmp(16, 1)
	c.bcond(lo, "digest more")
	c.near(loadX, 3, 1, -16)
	c.near(loadX, 4, 1, -8)
	c.b("digest last")
	c.label("digest few")
	c.load(3, 0)
	c.load(4, 0)
	c.cbz(1, "digest last")
	c.short(0, 0, 1, "digest")
	c.fmovX(3, 0)
	c.emit(0x4E183C00 | 4) // mov x4, v0.d[1]
	c.label("digest last")
	c.eor(3, 3, 5)
	c.eor(4, 4, 2)
	mum()
	c.load(3, two)
	c.eor(3, 3, 2)
	c.mov(4, 5)
	mum()
	c.mov(0, 2)
	c.ret()
}

// write prints x1 bytes at x0.
func (c *compiler) write() {
	c.label("write")
	c.subi(sp, sp, 32)
	c.str(0, sp, 0)
	c.str(1, sp, 1)
	c.label("write more")
	c.ldr(1, sp, 0)
	c.ldr(2, sp, 1)
	c.cbz(2, "written")
	c.load(3, 1<<30)
	c.cmp(2, 3)
	c.csel(2, 2, 3, lo)
	c.load(0, 1)
	c.syscall(sysWrite)
	c.bcond(hs, "bad arguments")
	c.ldr(1, sp, 0)
	c.ldr(2, sp, 1)
	c.add(1, 1, 0)
	c.sub(2, 2, 0)
	c.str(1, sp, 0)
	c.str(2, sp, 1)
	c.b("write more")
	c.label("written")
	c.addi(sp, sp, 32)
	c.ret()
}

// open opens the file named at x0.
func (c *compiler) open(flags uint64) {
	if c.linux {
		c.mov(1, 0)
		c.load(0, ^uint64(99)) // from the current directory
		c.load(2, flags)
		c.load(3, 0o600)
	} else {
		c.load(1, flags)
		c.load(2, 0o600)
	}
	c.syscall(sysOpen)
}

// readFile makes the file named at x0 readable at x0, with its length in x1.
// "-" is the standard input.
func (c *compiler) readFile() {
	c.label("read file")
	c.subi(sp, sp, 192)
	c.ldrb(1, 0, 0)
	c.cmpi(1, '-')
	c.bcond(ne, "open")
	c.ldrb(1, 0, 1)
	c.cbnz(1, "open")
	c.str(zr, sp, 0)
	c.b("read all")
	c.label("open")
	c.open(0)
	c.bcond(hs, "bad arguments")
	c.str(0, sp, 0)
	c.addi(1, sp, 16)
	c.syscall(sysFstat)
	c.bcond(hs, "bad arguments")
	length := 12 // where the size of the file is
	if c.linux {
		length = 6
	}
	c.ldr(1, sp, 2+length)
	c.cbz(1, "read all")
	c.str(1, sp, 1)
	c.load(0, 0)
	c.load(2, 1)
	c.load(3, 2)
	c.ldr(4, sp, 0)
	c.load(5, 0)
	c.syscall(sysMmap)
	c.bcond(hs, "read all")
	c.ldr(1, sp, 1)
	c.addi(sp, sp, 192)
	c.ret()
	// What has no size is read to its end, into as many addresses as it needs.
	c.label("read all")
	c.load(1, 1<<36)
	c.mmap("no memory")
	c.str(0, sp, 1)
	c.str(zr, sp, 2)
	c.label("read more")
	c.ldr(0, sp, 0)
	c.ldr(1, sp, 1)
	c.ldr(3, sp, 2)
	c.add(1, 1, 3)
	c.load(2, 1<<20)
	c.syscall(sysRead)
	c.bcond(hs, "bad arguments")
	c.ldr(3, sp, 2)
	c.add(3, 3, 0)
	c.str(3, sp, 2)
	c.cbnz(0, "read more")
	c.ldr(0, sp, 1)
	c.ldr(1, sp, 2)
	c.addi(sp, sp, 192)
	c.ret()
}

// parse reads the decimal text at x0 into x0, or leaves for "bad arguments".
func (c *compiler) parse() {
	c.label("parse")
	c.load(1, 0)
	c.load(2, 0)
	c.load(3, 0)
	c.load(5, 10)
	c.ldrb(4, 0, 0)
	c.cmpi(4, '-')
	c.bcond(ne, "digit")
	c.load(3, 1)
	c.addi(0, 0, 1)
	c.label("digit")
	c.ldrb(4, 0, 0)
	c.cbz(4, "digits end")
	c.subi(4, 4, '0')
	c.cmpi(4, 10)
	c.bcond(hs, "bad arguments")
	c.addi(2, 2, 1)
	c.cmpi(2, 19)
	c.bcond(hi, "bad arguments")
	c.madd(1, 1, 5, 4)
	c.addi(0, 0, 1)
	c.b("digit")
	c.label("digits end")
	c.cbz(2, "bad arguments")
	c.load(6, 1<<63-1)
	c.add(6, 6, 3)
	c.cmp(1, 6)
	c.bcond(hi, "bad arguments")
	c.mov(0, 1)
	c.cbz(3, "parsed")
	c.sub(0, zr, 1)
	c.label("parsed")
	c.ret()
}

// length gives in x1 how many bytes the text at x0 has, with the zero that
// ends it.
func (c *compiler) length() {
	c.label("length")
	c.load(1, 0)
	c.label("length more")
	c.ldrbIndex(2, 0, 1)
	c.addi(1, 1, 1)
	c.cbnz(2, "length more")
	c.ret()
	// count gives how many words there are from x0 to a zero.
	c.label("count")
	c.mov(1, 0)
	c.load(0, 0)
	c.label("count more")
	c.emit(0xF8607800 | 1<<5 | 2) // ldr x2, [x1, x0, lsl 3]
	c.addi(0, 0, 1)
	c.cbnz(2, "count more")
	c.subi(0, 0, 1)
	c.ret()
}

// printInt writes x0 in decimal.
func (c *compiler) printInt() {
	c.label("print")
	c.subi(sp, sp, 32)
	c.addi(1, sp, 32)
	c.load(5, 10)
	c.load(3, 0)
	c.cmpi(0, 0)
	c.bcond(ge, "print digit")
	c.load(3, 1)
	c.sub(0, zr, 0)
	c.label("print digit")
	c.udiv(4, 0, 5)
	c.msub(6, 4, 5, 0)
	c.addi(6, 6, '0')
	c.subi(1, 1, 1)
	c.strb(6, 1, 0)
	c.mov(0, 4)
	c.cbnz(0, "print digit")
	c.cbz(3, "print out")
	c.load(6, '-')
	c.subi(1, 1, 1)
	c.strb(6, 1, 0)
	c.label("print out")
	c.addi(2, sp, 32)
	c.sub(2, 2, 1)
	c.load(0, 1)
	c.syscall(sysWrite)
	c.addi(sp, sp, 32)
	c.ret()
}
