package native

import (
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
	crewFed   = crewNames + maxCrew // how often guarded tasks asked for memory since it last failed for a test
	crewLast  = crewFed + 1         // and when it is to fail
	crewWords = crewLast + 1

	maxCrew   = 16
	areaSize  = 8 << 20
	handful   = 64
	partsEach = 16
)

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

// crew makes the results of x2 calls at x3 with the code at x0, which finds
// its arguments at x1.
func (c *Compiler) crew() {
	c.Label("parallel")
	c.Ldr(16, 28, heapBusy)
	c.Cbnz(16, "alone")
	c.Cmpi(2, 1)
	c.Bcond(Le, "alone")
	c.Subi(SP, SP, 80)
	for i := Reg(0); i < 7; i++ {
		c.Str(19+i, SP, int(i))
	}
	c.Str(Link, SP, 7)
	c.Ldr(19, 28, heapCrew)
	for i := 0; i < 4; i++ {
		c.Str(Reg(i), 19, crewCode+i)
	}
	c.Str(Zero, 19, crewNext)
	c.Ldr(20, 19, crewSize)
	c.Cbnz(20, "crew known")
	c.processors()
	c.Load(16, maxCrew)
	c.Cmp(20, 16)
	c.Csel(20, 20, 16, Lo)
	c.Str(20, 19, crewSize)
	c.Label("crew known")
	c.Ldr(2, 19, crewCount)
	c.Lsli(3, 20, 4) // partsEach
	c.Udiv(3, 2, 3)
	c.Addi(3, 3, 1)
	c.Str(3, 19, crewStep)
	c.Cmp(2, 20)
	c.Csel(20, 2, 20, Lo)
	c.Subi(20, 20, 1) // the threads besides this one
	c.Load(16, 1)
	c.Str(16, 28, heapBusy)
	c.Load(21, 0)
	c.Label("hire")
	c.Cmp(21, 20)
	c.Bcond(Hs, "hired")
	c.Addi(22, 19, 8*crewAreas)
	c.LdrIndex(23, 22, 21)
	c.Cbnz(23, "has area")
	c.Load(1, areaSize)
	c.mmap("no memory")
	c.Load(1, 1<<20)
	c.Add(24, 0, 1)
	c.Load(1, uint64(areaSize-8*c.heapWords()))
	c.Add(23, 0, 1)
	c.Str(24, 23, HeapStack)
	c.Str(19, 23, heapCrew)
	c.Load(1, 1)
	c.Str(1, 23, heapBusy)
	for i := 0; i < 2; i++ {
		c.Ldr(1, 28, heapSeed+i)
		c.Str(1, 23, heapSeed+i)
	}
	c.StrIndex(23, 22, 21)
	c.Label("has area")
	c.Addi(22, 19, 8*crewNames)
	c.AddShift(22, 22, 21, 3)
	c.hire(22, 23)
	c.Cbnz(0, "hired") // without more threads there is still this one
	c.Addi(21, 21, 1)
	c.B("hire")
	c.Label("hired")
	c.Pin() // the library may have changed them
	c.Bl("work")
	c.Label("wait")
	c.Cbz(21, "waited")
	c.Subi(21, 21, 1)
	c.Addi(22, 19, 8*crewNames)
	c.AddShift(22, 22, 21, 3)
	c.dismiss(22)
	c.Addi(22, 19, 8*crewAreas)
	c.LdrIndex(23, 22, 21)
	c.Ldr(1, 23, heapLive)
	c.Str(Zero, 23, heapLive)
	c.Ldr(2, 28, heapLive)
	c.Add(2, 2, 1)
	c.Str(2, 28, heapLive)
	c.B("wait")
	c.Label("waited")
	c.Pin()
	c.Str(Zero, 28, heapBusy)
	for i := Reg(0); i < 7; i++ {
		c.Ldr(19+i, SP, int(i))
	}
	c.Ldr(Link, SP, 7)
	c.Addi(SP, SP, 80)
	c.Ret()
	c.Label("alone")
	c.Mov(16, 0)
	c.Mov(0, 1)
	c.Load(1, 0)
	c.Br(16)

	// work does parts until all are taken.
	c.Label("work")
	c.Subi(SP, SP, 32)
	c.Str(Link, SP, 0)
	c.Str(19, SP, 1)
	c.Ldr(19, 28, heapCrew)
	c.Label("part")
	c.Addi(9, 19, 8*crewNext)
	c.Ldr(10, 19, crewStep)
	c.Advance(1, 2, 10, 9)
	c.Ldr(4, 19, crewCount)
	c.Cmp(1, 4)
	c.Bcond(Ge, "worked")
	c.Cmp(2, 4)
	c.Csel(2, 2, 4, Lt)
	c.Ldr(16, 19, crewCode)
	c.Ldr(0, 19, crewArgs)
	c.Ldr(3, 19, crewOut)
	c.Blr(16)
	c.B("part")
	c.Label("worked")
	c.Ldr(Link, SP, 0)
	c.Ldr(19, SP, 1)
	c.Addi(SP, SP, 32)
	c.Ret()

	if c.Linux {
		return
	}
	// A thread starts here on a stack of the library, and goes to its own.
	c.Label("thread")
	c.Subi(SP, SP, 176)
	for i := Reg(0); i < 12; i++ {
		c.Str(19+i, SP, int(i))
	}
	for i := Reg(0); i < 8; i++ {
		c.Str(Vector+8+i, SP, 12+int(i))
	}
	c.Mov(28, 0)
	c.Addi(19, SP, 0)
	c.Addi(SP, 28, 0)
	c.Strict()
	c.Pin()
	c.Bl("work")
	c.Addi(SP, 19, 0)
	for i := Reg(0); i < 8; i++ {
		c.Ldr(Vector+8+i, SP, 12+int(i))
	}
	for i := Reg(0); i < 12; i++ {
		c.Ldr(19+i, SP, int(i))
	}
	c.Addi(SP, SP, 176)
	c.Load(0, 0)
	c.Ret()
}

// processors counts them in x20.
func (c *Compiler) processors() {
	if !c.Linux {
		c.Load(0, 58) // those that are online
		c.Library("_sysconf")
		c.Cmpi(0, 1)
		c.Csel(20, 0, 20, Ge)
		c.Bcond(Ge, "counted")
		c.Load(20, 1)
		c.Label("counted")
		return
	}
	c.Subi(SP, SP, 128)
	for i := 0; i < 16; i++ {
		c.Str(Zero, SP, i)
	}
	c.Load(0, 0)
	c.Load(1, 128)
	c.Addi(2, SP, 0)
	c.System(SysAffinity)
	c.Load(20, 0)
	c.Load(1, 16)
	c.Label("count set")
	c.Subi(1, 1, 1)
	c.Addi(3, SP, 0)
	c.LdrIndex(2, 3, 1)
	c.Label("count bits")
	c.Cbz(2, "counted bits")
	c.Subi(3, 2, 1)
	c.And(2, 2, 3)
	c.Addi(20, 20, 1)
	c.B("count bits")
	c.Label("counted bits")
	c.Cbnz(1, "count set")
	c.Addi(SP, SP, 128)
	c.Cbnz(20, "counted")
	c.Load(20, 1)
	c.Label("counted")
}

// hire starts a thread with an area, and leaves 0 in x0 if there is one.
func (c *Compiler) hire(name, area Reg) {
	if !c.Linux {
		c.Mov(0, name)
		c.Load(1, 0)
		c.Adr(2, "thread")
		c.Mov(3, area)
		c.Library("_pthread_create")
		c.Lsli(0, 0, 32) // an int
		return
	}
	// It shares all with this one, which can wait for name to become 0.
	c.Load(0, 0x350F00)
	c.Mov(1, area)
	c.Mov(2, name)
	c.Load(3, 0)
	c.Mov(4, name)
	c.Str(Zero, name, 0)
	c.System(SysClone)
	c.Bcond(Hs, "no thread")
	c.Cbnz(0, "new thread")
	c.Addi(28, SP, 0)
	c.Bl("work")
	c.Load(0, 0)
	c.System(SysLeave)
	c.Label("new thread")
	c.Load(0, 0)
	c.Label("no thread")
}

// dismiss waits for a thread to end.
func (c *Compiler) dismiss(name Reg) {
	if !c.Linux {
		c.Ldr(0, name, 0)
		c.Load(1, 0)
		c.Library("_pthread_join")
		return
	}
	c.Label("dismiss")
	c.ObserveHalf(2, name)
	c.Cbz(2, "dismissed")
	c.Mov(0, name)
	c.Load(1, 0)
	c.Load(3, 0)
	c.System(SysFutex)
	c.B("dismiss")
	c.Label("dismissed")
}

// pool leaves the address of its lock in x5, and in x6 that of the first
// bundle of class x2.
func (c *Compiler) pool() {
	c.Ldr(4, 28, heapCrew)
	c.Addi(5, 4, 8*crewLock)
	c.Addi(6, 4, 8*crewPool)
	c.AddShift(6, 6, 2, 3)
}

// take gets a bundle of class x2 when this thread has no such block, and goes
// to found if there is one. The list of the class is at x3.
func (c *Compiler) take(found string) {
	c.Ldr(0, 3, heapSpare)
	c.Str(Zero, 3, heapSpare)
	c.Str(Zero, 3, heapLeft)
	c.Str(0, 3, 0)
	c.Cbnz(0, found)
	c.Ldr(0, 28, heapCrew)
	c.AddShift(0, 0, 2, 3)
	c.Ldr(0, 0, crewPool)
	c.Cbz(0, "empty pool")
	c.saveAll()
	c.pool()
	c.Lock(5)
	c.Ldr(0, 6, 0)
	c.Cbz(0, "taken")
	c.Ldr(8, 0, 1)
	c.Str(8, 6, 0)
	c.Label("taken")
	c.Release(Zero, 5)
	c.loadAll()
	c.Str(0, 3, 0)
	c.Cbnz(0, found)
	c.Label("empty pool")
}

// hand counts the block of class x2 that has just come to the list at x3. When
// the list is long enough it becomes the spare one, and the one that was goes
// to the pool.
func (c *Compiler) hand() {
	c.Ldr(16, 3, heapLeft)
	c.Subi(16, 16, 1)
	c.Str(16, 3, heapLeft)
	c.Cmpi(16, 0)
	c.Bcond(Gt, "handed")
	c.saveAll()
	// A bundle has up to 64 blocks and, if they are large, up to 64 KB.
	c.Load(4, handful)
	c.Cmpi(2, fine)
	c.Bcond(Lo, "bundle")
	c.Subi(5, 2, fine)
	c.Lsr(4, 4, 5)
	c.Addi(4, 4, 1)
	c.Label("bundle")
	c.Str(4, 3, heapLeft)
	c.Ldr(10, 3, heapSpare)
	c.Ldr(11, 3, 0)
	c.Str(11, 3, heapSpare)
	c.Str(Zero, 3, 0)
	c.Cbz(10, "no spare")
	c.pool()
	c.Lock(5)
	c.Ldr(8, 6, 0)
	c.Str(8, 10, 1)
	c.Str(10, 6, 0)
	c.Release(Zero, 5)
	c.Label("no spare")
	c.loadAll()
	c.Label("handed")
}
