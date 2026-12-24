package arm64

import (
	"strings"

	"github.com/saru-lang/saru/pkg/ir"
)

// What the scheduler of tasks, std/internal/tasks, needs from the processor and
// the system. A task that leaves its stack keeps there what a function keeps for
// its caller, and where its stack ends. The word heapLoop says where the loop of
// the thread keeps the same while a task runs, and is 0 while the loop itself
// runs. As that loop is on the stack that the system made, a call of the
// system's library uses it too, whatever the size of the stack of the task.
const (
	machine     = "~machine."
	enterThread = "fn ~tasks.thread"
	beginTasks  = "fn ~tasks.begin"

	keptWords  = 12          // x19 to x27, x29, x30 and the end of the stack
	threadPage = 1<<16/8 - 1 // the last word of the page of a worker
	threadSize = 1 << 20     // of the stack of a thread on Linux
)

// needs says how many bytes of the stack a part of the runtime uses at most.
func needs(v *ir.Value) int {
	switch v.Op {
	case ir.Alloc, ir.Free:
		return 160
	case ir.Grow:
		return 320
	case ir.Call:
		switch strings.TrimPrefix(v.Sym, "."+machine) {
		case "part", "enter", "resume":
			return unknown
		case "leave":
			return 8 * keptWords
		case "run", "wake", "yield", "clock":
			return 16
		}
		return 512
	}
	return 0
}

const unknown = 1 << 40

// need gives how much of the stack f uses with all that it calls, or unknown.
func (c *compiler) need(f *ir.Func) int {
	most := 0
	for _, b := range f.Blocks {
		for _, v := range b.Values {
			n := needs(v)
			if v.Op == ir.Call && v.Sym[0] != '.' {
				known := false
				if n, known = c.room[v.Sym]; !known {
					n = unknown // f is one of those that it calls
				}
			}
			most = max(most, n)
		}
	}
	if f.Deep && !f.Helps {
		most = unknown
	}
	return min(most+c.size(), unknown)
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
func (a *asm) observeWord(t, at reg) { a.emit(0xC8DFFC00 | uint32(at)<<5 | uint32(t)) } // ldar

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
			c.subi(16, base, -at)
		} else {
			c.addi(16, base, at)
		}
		return 16
	}
	switch v.Sym {
	case "get":
		c.out(v, func(d reg) {
			if n := c.in(v.Args[0], 16); at < 0 {
				c.near(loadX, d, n, at)
			} else {
				c.ldr(d, n, at/8)
			}
		})
	case "put":
		c.str(c.in(v.Args[1], 15), c.in(v.Args[0], 16), at/8)
	case "count":
		n, base := c.in(v.Args[1], 15), c.in(v.Args[0], 16)
		c.ldr(17, base, at/8)
		c.add(17, 17, n)
		c.str(17, base, at/8)
	case "observe":
		c.out(v, func(d reg) { c.observeWord(d, place(c.in(v.Args[0], 16))) })
	case "release":
		c.release(c.in(v.Args[1], 15), place(c.in(v.Args[0], 16)))
	case "self":
		c.out(v, func(d reg) { c.ldr(d, 28, heapSelf) })
	case "end":
		c.out(v, func(d reg) { c.ldr(d, 28, heapStack) })
	case "room":
		c.out(v, func(d reg) {
			c.ldr(16, 28, heapStack)
			c.addi(17, sp, 0)
			c.sub(d, 17, 16)
		})
	case "pause":
		c.emit(0xD5033FDF) // isb
	default:
		c.pass(v, func() { c.atomic(v.Sym, place(0)) })
	}
}

// atomic changes the word at an address and leaves in x0 what was there. Not
// every processor that Linux runs on does this in one instruction.
func (c *compiler) atomic(name string, at reg) {
	if !c.linux {
		switch name {
		case "swap":
			c.swapWord(0, 1, at)
		case "add":
			c.addWord(0, 1, at)
		case "exchange":
			c.exchangeWord(1, 2, at)
			c.mov(0, 1)
		}
		return
	}
	again, end := c.unique("again"), c.unique("end")
	c.mov(5, at)
	c.label(again)
	c.claim(0, 5)
	switch name {
	case "swap":
		c.mov(3, 1)
	case "add":
		c.add(3, 0, 1)
	case "exchange":
		c.mov(3, 2)
		c.cmp(0, 1)
		c.bcond(ne, end)
	}
	c.settle(4, 3, 5)
	c.cbnz(4, again)
	c.label(end)
}

// guard marks the word after the last one of a stack that is just large enough,
// and finds out whether it was used, in a program that checks its memory.
func (c *compiler) guard(check bool) {
	if !c.tidy {
		return
	}
	end := c.unique("guarded")
	c.ldr(16, 28, heapStack)
	c.andi(17, 16, must(bitmask(1)))
	c.cbz(17, end)
	c.load(17, 0x5A5A5A5A5A5A5A5A)
	if check {
		c.near(loadX, 16, 16, 15)
		c.cmp(16, 17)
		c.bcond(ne, "no stack")
	} else {
		c.near(storeX, 17, 16, 15)
	}
	c.label(end)
}

// away puts all that a function keeps for its caller on the stack.
func (c *compiler) away() {
	c.subi(sp, sp, 8*keptWords)
	for i, r := range append(kept[:len(kept):len(kept)], lr) {
		c.str(r, sp, i)
	}
	c.ldr(16, 28, heapStack)
	c.str(16, sp, keptWords-1)
}

func (c *compiler) back() {
	c.ldr(16, sp, keptWords-1)
	c.str(16, 28, heapStack)
	for i, r := range append(kept[:len(kept):len(kept)], lr) {
		c.ldr(r, sp, i)
	}
	c.addi(sp, sp, 8*keptWords)
}

func init() {
	system[machine+"run"] = func(c *compiler) {
		c.mov(16, 0)
		c.mov(0, 1)
		c.br(16)
	}
	system[machine+"part"] = func(c *compiler) {
		c.mov(16, 0)
		for r := reg(0); r < 4; r++ {
			c.mov(r, r+1)
		}
		c.br(16)
	}
	system[machine+"enter"] = func(c *compiler) {
		c.away()
		c.addi(16, sp, 0)
		c.str(16, 28, heapLoop)
		c.addi(sp, 2, 0)
		c.str(3, 28, heapStack)
		c.guard(false)
		c.mov(16, 0)
		c.mov(0, 1)
		c.blr(16)
		c.guard(true)
		c.load(0, 0)
		c.label("back to the loop")
		c.ldr(16, 28, heapLoop)
		c.addi(sp, 16, 0)
		c.str(zr, 28, heapLoop)
		c.back()
	}
	system[machine+"resume"] = func(c *compiler) {
		c.away()
		c.addi(16, sp, 0)
		c.str(16, 28, heapLoop)
		c.addi(sp, 0, 0)
		c.back()
	}
	system[machine+"leave"] = func(c *compiler) {
		c.away()
		c.addi(0, sp, 0)
		c.b("back to the loop")
	}
	system[machine+"become"] = func(c *compiler) { c.str(0, 28, heapSelf) }
	system[machine+"yield"] = func(c *compiler) { c.syscall(sysYield) }
	system[machine+"clock"] = func(c *compiler) {
		c.emit(0xD53BE040 | 1) // cntvct_el0
		c.emit(0xD53BE000 | 2) // cntfrq_el0
		c.load(3, 1000000)
		c.udiv(0, 1, 2)
		c.msub(1, 0, 2, 1)
		c.mul(1, 1, 3)
		c.udiv(1, 1, 2)
		c.madd(0, 0, 3, 1)
	}
	system[machine+"pages"] = func(c *compiler) {
		c.mov(1, 0)
		c.mmap("no memory")
	}
	system[machine+"processors"] = func(c *compiler) {
		c.subi(sp, sp, 16)
		c.str(20, sp, 0)
		c.str(lr, sp, 1)
		c.processors()
		c.pin(func(reg) bool { return true })
		c.mov(0, 20)
		c.ldr(20, sp, 0)
		c.ldr(lr, sp, 1)
		c.addi(sp, sp, 16)
	}
	system[machine+"sleep"] = func(c *compiler) {
		c.addShift(0, 0, 1, 3)
		if c.linux {
			c.load(1, 128) // wait, within the program
			c.load(3, 0)
			c.syscall(sysFutex)
			return
		}
		c.mov(1, 0)
		c.load(0, 1) // compare and wait
		c.load(3, 0)
		c.syscall(sysSleepOn)
	}
	system[machine+"wake"] = func(c *compiler) {
		c.addShift(0, 0, 1, 3)
		if c.linux {
			c.load(1, 129) // wake one, within the program
			c.load(2, 1)
			c.syscall(sysFutex)
			return
		}
		c.mov(1, 0)
		c.load(0, 1)
		c.load(2, 0)
		c.syscall(sysWakeUp)
	}
	system[machine+"hire"] = (*compiler).hireWorker
}

// hireWorker starts a thread for the worker at x0.
func (c *compiler) hireWorker() {
	c.ldr(1, 28, heapCrew)
	c.load(2, threadPage)
	c.strIndex(1, 0, 2)
	if !c.linux {
		c.subi(sp, sp, 32)
		c.str(lr, sp, 0)
		c.mov(3, 0)
		c.addi(0, sp, 16)
		// The library runs on another stack and leaves the name of the thread
		// on this one.
		c.load(1, 0)
		c.adr(2, "worker")
		c.library("_pthread_create")
		c.lsli(0, 0, 32) // an int
		c.pin(func(reg) bool { return true })
		c.ldr(lr, sp, 0)
		c.addi(sp, sp, 32)
		return
	}
	end := c.unique("end")
	c.mov(6, 0)
	c.load(1, threadSize)
	c.mmap("no memory")
	c.load(1, threadSize)
	c.add(1, 0, 1)
	c.load(0, 0x50F00) // a thread that shares all
	c.load(2, 0)
	c.load(3, 0)
	c.load(4, 0)
	c.syscall(sysClone)
	c.bcond(hs, end)
	c.cbnz(0, "hired")
	c.mov(0, 6)
	c.b("worker")
	c.label("hired")
	c.load(0, 0)
	c.label(end)
}

// tasks writes where a new thread and the program itself begin.
func (c *compiler) tasks() {
	c.label("worker")
	c.subi(sp, sp, 8*c.heapWords())
	c.addi(28, sp, 0)
	for i := range c.heapWords() {
		c.str(zr, 28, i)
	}
	c.load(2, threadPage)
	c.ldrIndex(1, 0, 2)
	c.str(1, 28, heapCrew)
	// The state of the first thread lies behind what all share.
	c.addi(1, 1, 8*crewWords)
	for i := range 2 {
		c.ldr(2, 1, heapSeed+i)
		c.str(2, 28, heapSeed+i)
	}
	c.enlist()
	c.mov(19, 0)
	c.strict()
	if c.profiled {
		c.aside()
	}
	c.pin(func(reg) bool { return true })
	c.mov(0, 19)
	c.bl(enterThread)
	c.quit("no way back", ExitNoStack)
	c.emit(0) // nobody knows how much of the stack it needs
	c.emit(0)
	c.label("program")
	c.ldr(1, 0, 7)
	c.ldr(0, 0, 6)
	c.b("fn main")
}

// enlist adds the heap of the thread to the list of all, which leaks reads. The
// first thread's is ahead of the others, and x1 points at it.
func (c *compiler) enlist() {
	again := c.unique("again")
	c.addi(1, 1, 8*heapPeer)
	c.label(again)
	c.observeWord(2, 1)
	c.str(2, 28, heapPeer)
	c.claim(3, 1)
	c.cmp(3, 2)
	c.bcond(ne, again)
	c.settle(4, 28, 1)
	c.cbnz(4, again)
}

// leaks adds up in x1 what is left in the heaps of all threads. One may have
// freed what another one asked for.
func (c *compiler) leaks() {
	c.ldr(2, 28, heapCrew)
	c.addi(2, 2, 8*crewWords)
	c.load(1, 0)
	c.label("each heap")
	c.ldr(3, 2, heapLive)
	c.add(1, 1, 3)
	c.ldr(2, 2, heapPeer)
	c.cbnz(2, "each heap")
}

// aside gives the thread another stack for the samples of a profile, since that
// of a task may have no room for them. It changes x0 to x5.
func (c *compiler) aside() {
	const size = 1 << 16
	c.load(1, size)
	c.mmap("no memory")
	c.subi(sp, sp, 32)
	c.str(0, sp, 0)
	c.load(1, size)
	if c.linux {
		c.str(zr, sp, 1)
		c.str(1, sp, 2)
	} else {
		c.str(1, sp, 1)
		c.str(zr, sp, 2)
	}
	c.addi(0, sp, 0)
	c.load(1, 0)
	c.syscall(sysAltStack)
	c.addi(sp, sp, 32)
}
