package arm64

import (
	"slices"

	"github.com/saru-lang/saru/pkg/ir"
)

// A program with parallel calls has a crew: threads that take parts of a range
// of calls until none is left. They live for one parallel call, but the memory
// of each stays: a stack, and at the top of it the state of a heap of its own,
// so that threads hardly ever wait for each other.
//
// A block may be freed by another thread than the one that asked for it. Each
// has two lists of free blocks for a class: the one it uses, and a spare one.
// More than that goes to a pool, where a thread that has none left finds it. A
// whole list changes hands at once, so nobody holds the pool for long. In the
// pool, the second word of the first block of a list leads to the next list.
const (
	crewCode = iota // what to run, with what it needs
	crewArgs
	crewCount
	crewOut
	crewStep // how many calls make a part
	crewNext // the first call that nobody has taken
	crewLock // of the pool
	crewSize // the number of threads, 0 until it is known
	crewPool
	crewAreas = crewPool + classes
	crewNames = crewAreas + maxCrew // what the system calls each thread
	crewWords = crewNames + maxCrew

	maxCrew   = 16
	areaSize  = 8 << 20
	handful   = 64
	partsEach = 16
)

func (a *asm) blr(r reg)            { a.emit(0xD63F0000 | uint32(r)<<5) }
func (a *asm) br(r reg)             { a.emit(0xD61F0000 | uint32(r)<<5) }
func (a *asm) claim(t, at reg)      { a.emit(0xC85FFC00 | uint32(at)<<5 | uint32(t)) }                  // ldaxr
func (a *asm) settle(ok, t, at reg) { a.emit(0xC800FC00 | uint32(ok)<<16 | uint32(at)<<5 | uint32(t)) } // stlxr
func (a *asm) release(t, at reg)    { a.emit(0xC89FFC00 | uint32(at)<<5 | uint32(t)) }                  // stlr
func (a *asm) observe(t, at reg)    { a.emit(0x88DFFC00 | uint32(at)<<5 | uint32(t)) }                  // ldar, 32 bits

func hasCrew(funcs []*ir.Func) bool {
	for _, f := range funcs {
		for _, b := range f.Blocks {
			for _, v := range b.Values {
				if v.Op == ir.Code {
					return true
				}
			}
		}
	}
	return false
}

// library calls a function of the system's library, which is where macOS has
// what is not a system call.
func (c *compiler) library(name string) {
	n := slices.Index(c.needs, name)
	if n < 0 {
		n = len(c.needs)
		c.needs = append(c.needs, name)
	}
	if !c.tasked {
		c.adr(16, "imports")
		c.ldr(16, 16, n)
		c.blr(16)
		return
	}
	// It may need more of the stack than a task has.
	same := c.unique("same")
	c.addi(17, sp, 0)
	c.ldr(16, 28, heapLoop)
	c.cbz(16, same)
	c.addi(sp, 16, 0)
	c.label(same)
	c.subi(sp, sp, 16)
	c.str(17, sp, 0)
	c.adr(16, "imports")
	c.ldr(16, 16, n)
	c.blr(16)
	c.ldr(17, sp, 0)
	c.addi(sp, 17, 0)
}

func (c *compiler) strict() {
	c.load(9, 1<<25)
	c.emit(0xD51B4400 | 9) // every NaN that an operation gives is the same one
}

// crew makes the results of x2 calls at x3 with the code at x0, which finds
// its arguments at x1.
func (c *compiler) crew() {
	all := func(reg) bool { return true }
	c.label("parallel")
	c.ldr(16, 28, heapBusy)
	c.cbnz(16, "alone")
	c.cmpi(2, 1)
	c.bcond(le, "alone")
	c.subi(sp, sp, 80)
	for i := reg(0); i < 7; i++ {
		c.str(19+i, sp, int(i))
	}
	c.str(lr, sp, 7)
	c.ldr(19, 28, heapCrew)
	for i := 0; i < 4; i++ {
		c.str(reg(i), 19, crewCode+i)
	}
	c.str(zr, 19, crewNext)
	c.ldr(20, 19, crewSize)
	c.cbnz(20, "crew known")
	c.processors()
	c.load(16, maxCrew)
	c.cmp(20, 16)
	c.csel(20, 20, 16, lo)
	c.str(20, 19, crewSize)
	c.label("crew known")
	c.ldr(2, 19, crewCount)
	c.lsli(3, 20, 4) // partsEach
	c.udiv(3, 2, 3)
	c.addi(3, 3, 1)
	c.str(3, 19, crewStep)
	c.cmp(2, 20)
	c.csel(20, 2, 20, lo)
	c.subi(20, 20, 1) // the threads besides this one
	c.load(16, 1)
	c.str(16, 28, heapBusy)
	c.load(21, 0)
	c.label("hire")
	c.cmp(21, 20)
	c.bcond(hs, "hired")
	c.addi(22, 19, 8*crewAreas)
	c.ldrIndex(23, 22, 21)
	c.cbnz(23, "has area")
	c.load(1, areaSize)
	c.mmap("no memory")
	c.load(1, 1<<20)
	c.add(24, 0, 1)
	c.load(1, uint64(areaSize-8*c.heapWords()))
	c.add(23, 0, 1)
	c.str(24, 23, heapStack)
	c.str(19, 23, heapCrew)
	c.load(1, 1)
	c.str(1, 23, heapBusy)
	for i := 0; i < 2; i++ {
		c.ldr(1, 28, heapSeed+i)
		c.str(1, 23, heapSeed+i)
	}
	c.strIndex(23, 22, 21)
	c.label("has area")
	c.addi(22, 19, 8*crewNames)
	c.addShift(22, 22, 21, 3)
	c.hire(22, 23)
	c.cbnz(0, "hired") // without more threads there is still this one
	c.addi(21, 21, 1)
	c.b("hire")
	c.label("hired")
	c.pin(all) // the library may have changed them
	c.bl("work")
	c.label("wait")
	c.cbz(21, "waited")
	c.subi(21, 21, 1)
	c.addi(22, 19, 8*crewNames)
	c.addShift(22, 22, 21, 3)
	c.dismiss(22)
	c.addi(22, 19, 8*crewAreas)
	c.ldrIndex(23, 22, 21)
	c.ldr(1, 23, heapLive)
	c.str(zr, 23, heapLive)
	c.ldr(2, 28, heapLive)
	c.add(2, 2, 1)
	c.str(2, 28, heapLive)
	c.b("wait")
	c.label("waited")
	c.pin(all)
	c.str(zr, 28, heapBusy)
	for i := reg(0); i < 7; i++ {
		c.ldr(19+i, sp, int(i))
	}
	c.ldr(lr, sp, 7)
	c.addi(sp, sp, 80)
	c.ret()
	c.label("alone")
	c.mov(16, 0)
	c.mov(0, 1)
	c.load(1, 0)
	c.br(16)

	// work does parts until all are taken.
	c.label("work")
	c.subi(sp, sp, 32)
	c.str(lr, sp, 0)
	c.str(19, sp, 1)
	c.ldr(19, 28, heapCrew)
	c.label("part")
	c.addi(9, 19, 8*crewNext)
	c.ldr(10, 19, crewStep)
	c.label("claim")
	c.claim(1, 9)
	c.add(2, 1, 10)
	c.settle(11, 2, 9)
	c.cbnz(11, "claim")
	c.ldr(4, 19, crewCount)
	c.cmp(1, 4)
	c.bcond(ge, "worked")
	c.cmp(2, 4)
	c.csel(2, 2, 4, lt)
	c.ldr(16, 19, crewCode)
	c.ldr(0, 19, crewArgs)
	c.ldr(3, 19, crewOut)
	c.blr(16)
	c.b("part")
	c.label("worked")
	c.ldr(lr, sp, 0)
	c.ldr(19, sp, 1)
	c.addi(sp, sp, 32)
	c.ret()

	if c.linux {
		return
	}
	// A thread starts here on a stack of the library, and goes to its own.
	c.label("thread")
	c.subi(sp, sp, 176)
	for i := reg(0); i < 12; i++ {
		c.str(19+i, sp, int(i))
	}
	for i := reg(0); i < 8; i++ {
		c.imm12(0xFD000000, 8+i, sp, 12+int(i))
	}
	c.mov(28, 0)
	c.addi(19, sp, 0)
	c.addi(sp, 28, 0)
	c.strict()
	c.pin(all)
	c.bl("work")
	c.addi(sp, 19, 0)
	for i := reg(0); i < 8; i++ {
		c.imm12(0xFD400000, 8+i, sp, 12+int(i))
	}
	for i := reg(0); i < 12; i++ {
		c.ldr(19+i, sp, int(i))
	}
	c.addi(sp, sp, 176)
	c.load(0, 0)
	c.ret()
}

// processors counts them in x20.
func (c *compiler) processors() {
	if !c.linux {
		c.load(0, 58) // those that are online
		c.library("_sysconf")
		c.cmpi(0, 1)
		c.csel(20, 0, 20, ge)
		c.bcond(ge, "counted")
		c.load(20, 1)
		c.label("counted")
		return
	}
	c.subi(sp, sp, 128)
	for i := 0; i < 16; i++ {
		c.str(zr, sp, i)
	}
	c.load(0, 0)
	c.load(1, 128)
	c.addi(2, sp, 0)
	c.syscall(sysAffinity)
	c.load(20, 0)
	c.load(1, 16)
	c.label("count set")
	c.subi(1, 1, 1)
	c.addi(3, sp, 0)
	c.ldrIndex(2, 3, 1)
	c.label("count bits")
	c.cbz(2, "counted bits")
	c.subi(3, 2, 1)
	c.and(2, 2, 3)
	c.addi(20, 20, 1)
	c.b("count bits")
	c.label("counted bits")
	c.cbnz(1, "count set")
	c.addi(sp, sp, 128)
	c.cbnz(20, "counted")
	c.load(20, 1)
	c.label("counted")
}

// hire starts a thread with an area, and leaves 0 in x0 if there is one.
func (c *compiler) hire(name, area reg) {
	if !c.linux {
		c.mov(0, name)
		c.load(1, 0)
		c.adr(2, "thread")
		c.mov(3, area)
		c.library("_pthread_create")
		c.lsli(0, 0, 32) // an int
		return
	}
	// It shares all with this one, which can wait for name to become 0.
	c.load(0, 0x350F00)
	c.mov(1, area)
	c.mov(2, name)
	c.load(3, 0)
	c.mov(4, name)
	c.str(zr, name, 0)
	c.syscall(sysClone)
	c.bcond(hs, "no thread")
	c.cbnz(0, "new thread")
	c.addi(28, sp, 0)
	c.bl("work")
	c.load(0, 0)
	c.syscall(sysLeave)
	c.label("new thread")
	c.load(0, 0)
	c.label("no thread")
}

// dismiss waits for a thread to end.
func (c *compiler) dismiss(name reg) {
	if !c.linux {
		c.ldr(0, name, 0)
		c.load(1, 0)
		c.library("_pthread_join")
		return
	}
	c.label("dismiss")
	c.observe(2, name)
	c.cbz(2, "dismissed")
	c.mov(0, name)
	c.load(1, 0)
	c.load(3, 0)
	c.syscall(sysFutex)
	c.b("dismiss")
	c.label("dismissed")
}

// lock keeps other threads away from the pool, whose lock is at x5. It changes
// x7 to x9.
func (c *compiler) lock() {
	again := c.unique("lock")
	c.load(7, 1)
	c.label(again)
	c.claim(8, 5)
	c.cbnz(8, again)
	c.settle(9, 7, 5)
	c.cbnz(9, again)
}

// pool leaves the address of its lock in x5, and in x6 that of the first
// bundle of class x2.
func (c *compiler) pool() {
	c.ldr(4, 28, heapCrew)
	c.addi(5, 4, 8*crewLock)
	c.addi(6, 4, 8*crewPool)
	c.addShift(6, 6, 2, 3)
}

// take gets a bundle of class x2 when this thread has no such block, and goes
// to found if there is one. The list of the class is at x3.
func (c *compiler) take(found string) {
	c.ldr(0, 3, heapSpare)
	c.str(zr, 3, heapSpare)
	c.str(zr, 3, heapLeft)
	c.str(0, 3, 0)
	c.cbnz(0, found)
	c.ldr(0, 28, heapCrew)
	c.addShift(0, 0, 2, 3)
	c.ldr(0, 0, crewPool)
	c.cbz(0, "empty pool")
	c.saveAll()
	c.pool()
	c.lock()
	c.ldr(0, 6, 0)
	c.cbz(0, "taken")
	c.ldr(8, 0, 1)
	c.str(8, 6, 0)
	c.label("taken")
	c.release(zr, 5)
	c.loadAll()
	c.str(0, 3, 0)
	c.cbnz(0, found)
	c.label("empty pool")
}

// hand counts the block of class x2 that has just come to the list at x3. When
// the list is long enough it becomes the spare one, and the one that was goes
// to the pool.
func (c *compiler) hand() {
	c.ldr(16, 3, heapLeft)
	c.subi(16, 16, 1)
	c.str(16, 3, heapLeft)
	c.cmpi(16, 0)
	c.bcond(gt, "handed")
	c.saveAll()
	// A bundle has up to 64 blocks and, if they are large, up to 64 KB.
	c.load(4, handful)
	c.cmpi(2, fine)
	c.bcond(lo, "bundle")
	c.subi(5, 2, fine)
	c.lsr(4, 4, 5)
	c.addi(4, 4, 1)
	c.label("bundle")
	c.str(4, 3, heapLeft)
	c.ldr(10, 3, heapSpare)
	c.ldr(11, 3, 0)
	c.str(11, 3, heapSpare)
	c.str(zr, 3, 0)
	c.cbz(10, "no spare")
	c.pool()
	c.lock()
	c.ldr(8, 6, 0)
	c.str(8, 10, 1)
	c.str(10, 6, 0)
	c.release(zr, 5)
	c.label("no spare")
	c.loadAll()
	c.label("handed")
}
