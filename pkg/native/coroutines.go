package native

import (
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/ir"
)

// What the scheduler of coroutines, std/internal/coroutines, needs from the
// processor and the system. A coroutine that leaves its stack keeps there what a
// function keeps for its caller, and where its stack ends. The word HeapLoop
// says where the loop of the thread keeps the same while a coroutine runs, and
// is 0 while the loop itself runs. As that loop is on the stack that the system
// made, a call of the system's library uses it too, whatever the size of the
// stack of the coroutine.
const (
	machine         = "~machine."
	enterThread     = "fn ~coroutines.thread"
	beginCoroutines = "fn ~coroutines.begin"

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
		case "enter", "resume", "call":
			return unknown
		case "leave":
			return 8 * keptWords
		case "run", "clock", "mainStack", "mainSize", "table", "mourner", "spill", deep, ".fail", ".again":
			return 16
		}
		switch {
		case v.Sym == setSignals:
			return 96
		case strings.HasPrefix(v.Sym, ir.SystemCall):
			return 0
		case strings.HasPrefix(v.Sym, ir.LibraryCall), strings.HasPrefix(v.Sym, ir.ForeignCall):
			return 48
		}
		return 512
	}
	return 0
}

const unknown = 1 << 40

// need gives how much of the stack f uses with all that it calls, or unknown.
func (c *Compiler) need(f *ir.Func) int {
	most := 0
	for _, b := range f.Blocks {
		for _, v := range b.Values {
			n := needs(v) + c.Room(v)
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
	return min(most+c.size()+c.Pushes, unknown)
}

// guard marks the word after the last one of a stack that is just large enough,
// and finds out whether it was used, in a program that checks its memory.
func (c *Compiler) guard(check bool) {
	if !c.Tidy {
		return
	}
	end := c.Unique("guarded")
	c.Ldr(16, 28, HeapStack)
	c.Andi(17, 16, 1)
	c.Cbz(17, end)
	c.Lsri(16, 16, 4)
	c.Lsli(16, 16, 4)
	c.Load(17, 0x5A5A5A5A5A5A5A5A)
	if check {
		c.LdrNear(16, 16, 16)
		c.Cmp(16, 17)
		c.Bcond(Ne, "no stack somewhere")
	} else {
		c.StrNear(17, 16, 16)
	}
	c.Label(end)
}

// away puts all that a function keeps for its caller on the stack.
func (c *Compiler) away() {
	c.Subi(SP, SP, 8*keptWords)
	for i, r := range append(c.Kept[:len(c.Kept):len(c.Kept)], Link) {
		c.Str(r, SP, i)
	}
	c.Ldr(16, 28, HeapStack)
	c.Str(16, SP, keptWords-1)
}

func (c *Compiler) back() {
	c.Ldr(16, SP, keptWords-1)
	c.Str(16, 28, HeapStack)
	for i, r := range append(c.Kept[:len(c.Kept):len(c.Kept)], Link) {
		c.Ldr(r, SP, i)
	}
	c.Addi(SP, SP, 8*keptWords)
}

func init() {
	parts[machine+"run"] = func(c *Compiler) {
		c.Mov(16, 0)
		c.Mov(0, 1)
		c.Br(16)
	}
	parts[machine+"enter"] = func(c *Compiler) {
		c.away()
		c.Addi(16, SP, 0)
		c.Str(16, 28, HeapLoop)
		c.Addi(SP, 2, 0)
		c.Str(3, 28, HeapStack)
		c.guard(false)
		c.Mov(16, 0)
		c.Mov(0, 1)
		c.Blr(16)
		c.guard(true)
		c.Load(0, 0)
		c.Label("back to the loop")
		c.Ldr(16, 28, HeapLoop)
		c.Addi(SP, 16, 0)
		c.Str(Zero, 28, HeapLoop)
		c.back()
	}
	parts[machine+"resume"] = func(c *Compiler) {
		c.away()
		c.Addi(16, SP, 0)
		c.Str(16, 28, HeapLoop)
		c.Addi(SP, 0, 0)
		c.back()
	}
	parts[machine+"leave"] = func(c *Compiler) {
		c.away()
		c.Addi(0, SP, 0)
		c.B("back to the loop")
	}
	parts[machine+"become"] = func(c *Compiler) {
		c.Str(0, 28, HeapSelf)
		c.System(SysThread)
		c.Ldr(1, 28, HeapSelf)
		c.Str(0, 1, named)
	}
	parts[machine+"clock"] = func(c *Compiler) { c.Clock() }
	parts[machine+"processors"] = func(c *Compiler) {
		c.Subi(SP, SP, 16)
		c.Str(20, SP, 0)
		c.Str(Link, SP, 1)
		c.processors()
		c.Pin()
		c.Mov(0, 20)
		c.Ldr(20, SP, 0)
		c.Ldr(Link, SP, 1)
		c.Addi(SP, SP, 16)
	}
	parts[machine+"mainStack"] = func(c *Compiler) { c.Ldr(0, 28, heapMain) }
	parts[machine+"mainSize"] = func(c *Compiler) { c.Ldr(0, 28, heapMain+1) }
	parts[machine+"hire"] = (*Compiler).hireWorker
}

// hireWorker starts a thread for the worker at x0.
func (c *Compiler) hireWorker() {
	c.Ldr(1, 28, heapPool)
	c.Load(2, threadPage)
	c.StrIndex(1, 0, 2)
	if !c.Linux {
		c.Subi(SP, SP, 32)
		c.Str(Link, SP, 0)
		c.Mov(3, 0)
		c.Addi(0, SP, 16)
		// The library runs on another stack and leaves the name of the thread
		// on this one.
		c.Load(1, 0)
		c.Adr(2, "worker")
		c.Library("_pthread_create")
		c.Lsli(0, 0, 32) // an int
		c.Pin()
		c.Ldr(Link, SP, 0)
		c.Addi(SP, SP, 32)
		return
	}
	end := c.Unique("end")
	saved := slices.Contains(c.Kept, c.Past)
	if saved {
		c.Subi(SP, SP, 16)
		c.Str(c.Past, SP, 0)
	}
	c.Mov(c.Past, 0)
	c.Load(1, threadSize)
	c.mmap("no memory")
	c.Load(1, threadSize)
	c.Add(1, 0, 1)
	c.Load(0, 0x50F00) // a thread that shares all
	c.Load(2, 0)
	c.Load(3, 0)
	c.Load(4, 0)
	c.System(SysClone)
	c.Bcond(Hs, end)
	c.Cbnz(0, "hired")
	c.Mov(0, c.Past)
	c.B("worker")
	c.Label("hired")
	c.Load(0, 0)
	c.Label(end)
	if saved {
		c.Ldr(c.Past, SP, 0)
		c.Addi(SP, SP, 16)
	}
}

// coroutines writes where a new thread and the program itself begin.
func (c *Compiler) coroutines() {
	c.Label("worker")
	c.Subi(SP, SP, 8*c.heapWords())
	c.Addi(28, SP, 0)
	for i := range c.heapWords() {
		c.Str(Zero, 28, i)
	}
	c.Load(2, threadPage)
	c.LdrIndex(1, 0, 2)
	c.Str(1, 28, heapPool)
	// The state of the first thread lies behind what all share.
	c.Addi(1, 1, 8*poolWords)
	for i := range 2 {
		c.Ldr(2, 1, heapSeed+i)
		c.Str(2, 28, heapSeed+i)
	}
	c.enlist()
	c.Mov(19, 0)
	c.Strict()
	c.aside()
	c.Pin()
	c.Mov(0, 19)
	c.Bl(enterThread)
	c.quit("no way back", ExitNoStack)
	c.Word(0) // nobody knows how much of the stack it needs
	c.Label("program")
	c.Ldr(1, 0, 7)
	c.Ldr(0, 0, 6)
	c.B("fn ~main")
}

// enlist adds the heap of the thread to the list of all, which leaks reads. The
// first thread's is ahead of the others, and x1 points at it.
func (c *Compiler) enlist() {
	again := c.Unique("again")
	c.Addi(1, 1, 8*heapPeer)
	c.Label(again)
	c.Observe(2, 1)
	c.Str(2, 28, heapPeer)
	c.Exchange(1, 2, 28, again)
}

// leaks adds up in x1 what is left in the heaps of all threads. One may have
// freed what another one asked for.
func (c *Compiler) leaks() {
	c.Ldr(2, 28, heapPool)
	c.Addi(2, 2, 8*poolWords)
	c.Load(1, 0)
	c.Label("each heap")
	c.Ldr(3, 2, heapLive)
	c.Add(1, 1, 3)
	c.Ldr(2, 2, heapPeer)
	c.Cbnz(2, "each heap")
}

// aside gives the thread another stack for what handles signals, since that of
// a coroutine may have no room for it. It changes x0 to x5.
func (c *Compiler) aside() {
	const size = 1 << 16
	c.Load(1, size)
	c.mmap("no memory")
	c.Subi(SP, SP, 32)
	c.Str(0, SP, 0)
	c.Load(1, size)
	if c.Linux {
		c.Str(Zero, SP, 1)
		c.Str(1, SP, 2)
	} else {
		c.Str(1, SP, 1)
		c.Str(Zero, SP, 2)
	}
	c.Addi(0, SP, 0)
	c.Load(1, 0)
	c.System(SysAltStack)
	c.Addi(SP, SP, 32)
}
