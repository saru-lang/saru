package native

import (
	"strings"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/ir"
)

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
// two. A block beyond 1 MB has pages of its own, and the last few of those
// that came back are kept for the next that asks for about as much: new pages
// cost more than most programs do with them. Of a very large one only the start
// keeps its memory. When a sequence grows beyond 128 KB it gets 16 times the
// addresses that it needs, which cost nothing until they are written to, so
// that it seldom moves again.
const (
	fine      = 64 // blocks of 16*n bytes are in list n
	classes   = fine + 12
	heapNext  = classes
	heapEnd   = classes + 1
	heapLive  = classes + 2
	HeapStack = classes + 3
	heapSeed  = classes + 4            // and what the processor can do
	heapKept  = classes + 6            // address and size of the pages that are kept
	heapMain  = heapKept + 2*keptPages // address and size of the stack of main, if it has one of its own
	heapWords = heapMain + 2
	// The rest is there in a program with coroutines.
	heapPool  = heapWords
	heapSpare = heapWords + 1
	heapLeft  = heapSpare + classes
	HeapSelf  = heapLeft + classes     // the worker
	HeapLoop  = heapLeft + classes + 1 // where its loop waits
	heapPeer  = heapLeft + classes + 2 // the heap of another thread

	chunkSize = 1 << 20
	farBits   = 17
	farSize   = 1 << farBits

	keptPages = 4
	keptSize  = 1 << 24 // what lies behind so much of a kept block takes no memory

	// The stack of main is mainStack bytes long, or half of that and so on down to leastStack
	// if the system gives no more. Only the pages in use take memory. The last stackSpare bytes
	// are for what does not look whether there is room.
	mainStack  = 512 << 20
	leastStack = 8 << 20
	stackSpare = 1 << 20
	// systemStack is what the system gives a thread on macOS, and mostly on Linux.
	systemStack = 8 << 20
)

// start is where the program begins: x0 counts its arguments, x1 points at them.
func (c *Compiler) start() {
	c.Label("start")
	c.mark(ir.Place{Fn: "starting"})
	c.Begin()
	if c.Linux {
		// The count lies on the stack, and the arguments after it.
		c.Addi(1, SP, 8)
		c.Ldr(0, SP, 0)
	}
	c.Mov(19, 0)
	c.Mov(20, 1)
	c.Subi(SP, SP, 8*c.heapWords())
	c.Addi(28, SP, 0)
	for i := range c.heapWords() {
		c.Str(Zero, 28, i)
	}
	if c.HasCoroutines {
		c.Subi(SP, SP, 8*poolWords)
		c.Addi(0, SP, 0)
		for i := 0; i < poolWords; i++ {
			c.Str(Zero, 0, i)
		}
		c.Str(0, 28, heapPool)
	}
	c.Strict()
	c.Load(9, systemStack-stackSpare)
	c.SubSP(9, SP, 9)
	c.Str(9, 28, HeapStack)
	if c.recursive() {
		c.stack()
	}
	c.Addi(0, 28, 8*heapSeed)
	c.Load(1, 8)
	c.Load(2, 0)
	c.System(SysEntropy)
	if c.skilled() {
		c.Skills(9)
		c.Str(9, 28, heapSeed+1)
	}
	if c.HasCoroutines {
		c.aside()
		c.Load(0, c.sigCut())
		c.handle("cut")
	}
	if c.heeds {
		c.listen()
	}
	if c.profiled {
		c.watch()
	}
	if c.copies {
		c.told(ir.CopiesAt, CopyBytes)
	}
	c.Pin()
	c.Mov(0, 19)
	c.Mov(1, 20)
	if c.HasCoroutines {
		c.Mov(2, 1)
		c.Mov(1, 0)
		c.Adr(0, "program")
		c.Bl(beginCoroutines)
	}
	c.Bl("fn ~main")
}

// recursive says that some function looks whether the stack has room. Without one, the program
// needs no more of it than its calls within each other, and the system's stack is enough.
func (c *Compiler) recursive() bool {
	for _, f := range c.funcs {
		if f.Deep {
			return true
		}
	}
	return false
}

// stack gets the stack for main. A program without coroutines goes on there, and otherwise the
// scheduler runs main on it.
func (c *Compiler) stack() {
	c.Load(9, mainStack)
	c.Str(9, 28, heapMain+1)
	c.Label("ask for a stack")
	c.Ldr(1, 28, heapMain+1)
	c.mapped("a smaller stack", true)
	c.Str(0, 28, heapMain)
	c.B("a stack")
	c.Label("a smaller stack")
	c.Ldr(9, 28, heapMain+1)
	c.Lsri(9, 9, 1)
	c.Str(9, 28, heapMain+1)
	c.Load(10, leastStack)
	c.Cmp(9, 10)
	c.Bcond(Hs, "ask for a stack")
	c.B("no memory")
	c.Label("a stack")
	if c.HasCoroutines {
		return
	}
	c.Load(9, stackSpare)
	c.Add(9, 0, 9)
	c.Str(9, 28, HeapStack)
	c.Ldr(9, 28, heapMain+1)
	c.Add(9, 0, 9)
	c.Addi(SP, 9, 0)
}

func (c *Compiler) heapWords() int {
	if c.HasCoroutines {
		return heapPeer + 1 + c.Extra // an even number
	}
	return heapWords + c.Extra
}

// ExtraAt says where the words of the processor are, counted from the state of
// the heap.
func (c *Compiler) ExtraAt() int { return c.heapWords() - c.Extra }

func (c *Compiler) quit(label string, code int) {
	c.Label(label)
	c.Load(0, uint64(code))
	c.System(SysExit)
}

// LeftMemory is what a program that checks its memory says on the standard error when some of
// it is left at the end. No program can do that by a mistake of its own.
const LeftMemory = "memory is left that nothing frees\n"

// What a program says on the standard error when it ends because of what it lacks.
const (
	noMemory  = "the memory ran out\n"
	theStack  = "the stack"
	ofSize    = " of "
	megabytes = " MB"
	ranOut    = " ran out in "
	elsewhere = "a coroutine"
)

// noStack says that the stack ran out in the function whose name is at x1 and has x2 bytes,
// and how large the stack was if the system gave less than it should. What it writes to is the
// part of the stack that is kept back.
func (c *Compiler) noStack() {
	say := func(text string) {
		c.Load(0, 2)
		c.Adr(1, c.Data(text))
		c.Load(2, uint64(len(text)))
		c.System(SysWrite)
	}
	c.Label("no stack somewhere")
	c.Adr(1, c.Data(elsewhere))
	c.Load(2, uint64(len(elsewhere)))
	c.Label("no stack")
	c.Subi(SP, SP, 48)
	c.Str(1, SP, 0)
	c.Str(2, SP, 1)
	say(theStack)
	c.Ldr(0, 28, heapMain+1)
	c.Cbz(0, "as it should be")
	c.Load(1, mainStack)
	c.Cmp(0, 1)
	c.Bcond(Eq, "as it should be")
	say(ofSize)
	c.Ldr(0, 28, heapMain+1)
	c.Lsri(0, 0, 20)
	c.Addi(1, SP, 48)
	c.Load(5, 10)
	c.Label("each digit")
	c.Udiv(4, 0, 5)
	c.Msub(6, 4, 5, 0)
	c.Addi(6, 6, '0')
	c.Subi(1, 1, 1)
	c.Strb(6, 1, 0)
	c.Mov(0, 4)
	c.Cbnz(0, "each digit")
	c.Addi(2, SP, 48)
	c.Sub(2, 2, 1)
	c.Load(0, 2)
	c.System(SysWrite)
	say(megabytes)
	c.Label("as it should be")
	say(ranOut)
	c.Load(0, 2)
	c.Ldr(1, SP, 0)
	c.Ldr(2, SP, 1)
	c.System(SysWrite)
	say("\n")
	c.Load(0, ExitNoStack)
	c.System(SysExit)
}

// ranOutHere goes to noStack with the name of the function at hand.
func (c *Compiler) ranOutHere() {
	name := core.PlainName(strings.TrimPrefix(c.where, "fn "))
	c.Adr(1, c.Data(name))
	c.Load(2, uint64(len(name)))
	c.B("no stack")
}

// quitSaying is a quit that says why on the standard error. It uses neither the stack nor the
// heap.
func (c *Compiler) quitSaying(label string, code int, why string) {
	c.Label(label)
	c.Load(0, 2)
	c.Adr(1, c.Data(why))
	c.Load(2, uint64(len(why)))
	c.System(SysWrite)
	c.Load(0, uint64(code))
	c.System(SysExit)
}

func (c *Compiler) runtime() {
	for _, part := range []struct {
		name string
		make func()
	}{
		{"allocating memory", c.alloc}, {"freeing memory", c.free}, {"growing a sequence", c.grow},
		{"copying memory", c.copy}, {"comparing memory", c.same}, {"hashing", c.digest},
		{"reading arguments", c.parse}, {"reading arguments", c.length}, {"printing", c.printInt},
		{"reading a file", c.readFile}, {"writing", c.write}, {calling, c.asked},
	} {
		c.mark(ir.Place{Fn: part.name})
		part.make()
	}
	if c.HasCoroutines {
		c.mark(ir.Place{Fn: "starting threads"})
		c.coroutines()
	}
	c.mark(ir.Place{Fn: "ending"})
	if c.profiled {
		c.sample()
	}
	if c.heeds {
		c.heard()
	}
	if c.HasCoroutines {
		c.cutter()
	}
	if c.handles() {
		c.handled()
	}
	c.noStack()
	c.quitSaying("no memory", ExitNoMemory, noMemory)
	if c.guarded {
		c.fail()
	}
	c.quit("bad arguments", ExitBadArguments)
	c.Label("leaks")
	c.Ldr(1, 28, heapLive)
	if c.HasCoroutines {
		c.leaks()
	}
	c.Cbnz(1, "leak")
	c.Ret()
	c.quitSaying("leak", ExitLeak, LeftMemory)
	c.Label("exit")
	c.System(SysExit)
}

// class leaves in x2 the list for a block of size bytes and rounds size up to
// what such a block has. It goes to large for a block with its own pages.
func (c *Compiler) class(size Reg, large string) {
	coarse, end := c.Unique("coarse"), c.Unique("classed")
	c.Cmpi(size, 16*(fine-1))
	c.Bcond(Hi, coarse)
	c.Addi(size, size, 15)
	c.Lsri(2, size, 4)
	c.Lsli(size, 2, 4)
	c.B(end)
	c.Label(coarse)
	c.Load(16, chunkSize)
	c.Cmp(size, 16)
	c.Bcond(Hi, large)
	c.Subi(2, size, 1)
	c.Clz(2, 2)
	c.Load(16, 64)
	c.Sub(2, 16, 2) // the power of two that the block takes, 10 to 20
	c.Load(16, 1)
	c.Lsl(size, 16, 2)
	c.Addi(2, 2, fine-10)
	c.Label(end)
}

func (c *Compiler) count(size Reg, sign int) {
	if !c.Tidy {
		return
	}
	c.Ldr(16, 28, heapLive)
	if sign > 0 {
		c.Add(16, 16, size)
	} else {
		c.Sub(16, 16, size)
	}
	c.Str(16, 28, heapLive)
}

// alloc returns x0 bytes of memory in x0, or 0 when none are asked for. It
// changes x0 to x3.
func (c *Compiler) alloc() {
	c.Label("alloc")
	c.Cbz(0, "allocated")
	c.starve()
	c.Mov(1, 0)
	c.class(1, "alloc pages")
	c.count(1, 1)
	c.AddShift(3, 28, 2, 3)
	c.Ldr(0, 3, 0)
	c.Cbz(0, "fresh")
	c.Label("found")
	if c.HasCoroutines {
		c.Ldr(16, 3, heapLeft)
		c.Addi(16, 16, 1)
		c.Str(16, 3, heapLeft)
	}
	c.Ldr(16, 0, 0)
	c.Str(16, 3, 0)
	c.Label("allocated")
	c.Ret()
	c.Label("fresh")
	if c.HasCoroutines {
		c.take("found")
	}
	c.Ldr(0, 28, heapNext)
	c.Ldr(16, 28, heapEnd)
	c.Add(3, 0, 1)
	c.Cmp(3, 16)
	c.Bcond(Hi, "chunk")
	c.Str(3, 28, heapNext)
	c.Ret()
	c.Label("chunk")
	c.saveAll()
	c.Mov(19, 1)
	c.Load(1, chunkSize)
	c.mmap("no chunk")
	c.Load(5, chunkSize)
	c.Add(4, 0, 5)
	c.Str(4, 28, heapEnd)
	c.Add(6, 0, 19)
	c.Str(6, 28, heapNext)
	c.Mov(1, 0)
	c.loadAll()
	c.Mov(0, 1)
	c.Ret()
	c.Label("alloc pages")
	c.saveAll()
	c.pages(1)
	c.Mov(19, 1)
	c.Bl("new pages")
	c.Cbz(0, "no pages")
	c.Mov(1, 0)
	c.loadAll()
	c.Mov(0, 1)
	c.Ret()

	c.Label("no chunk")
	c.count(19, -1)
	c.Label("no pages")
	c.loadAll()
	c.refused()

	// x1 bytes, which are whole pages, and so many are in x19 too. It gives 0 if
	// there are none.
	c.Label("new pages")
	c.count(1, 1)
	for i := range keptPages {
		next := c.Unique("other size")
		c.Ldr(2, 28, heapKept+2*i+1)
		c.Cmp(2, 1)
		c.Bcond(Ne, next)
		c.Ldr(0, 28, heapKept+2*i)
		c.Str(Zero, 28, heapKept+2*i+1)
		c.Ret()
		c.Label(next)
	}
	c.mmap("no new pages")
	c.Ret()
	c.Label("no new pages")
	c.count(19, -1)
	c.Load(0, 0)
	c.Ret()
}

// pages rounds a size up to whole pages, and to three binary digits behind the first one, so
// that a list which is a little longer each time gets the pages that were kept. What is asked
// for beyond the need is never written to and takes no memory. It changes x2.
func (c *Compiler) pages(r Reg) {
	c.Subi(2, r, 1)
	c.Clz(2, 2)
	c.Load(16, 60)
	c.Sub(2, 16, 2) // these blocks are beyond 1 MB, so the step is 128 KB or more
	c.Load(16, 1)
	c.Lsl(16, 16, 2)
	c.Subi(16, 16, 1)
	c.Add(r, r, 16)
	c.Lsr(r, r, 2)
	c.Lsl(r, r, 2)
}

// saveAll keeps x2 to x15, x19, x20 and the return address while the system
// is called. loadAll gives them back.
func (c *Compiler) saveAll() {
	c.Subi(SP, SP, 160)
	c.Str(Link, SP, 0)
	c.Str(19, SP, 1)
	c.Str(20, SP, 2)
	for r := Reg(2); r < c.Free; r++ {
		c.Str(r, SP, int(r)+1)
	}
}

func (c *Compiler) loadAll() {
	c.Ldr(Link, SP, 0)
	c.Ldr(19, SP, 1)
	c.Ldr(20, SP, 2)
	for r := Reg(2); r < c.Free; r++ {
		c.Ldr(r, SP, int(r)+1)
	}
	c.Addi(SP, SP, 160)
}

// mmap gets x1 bytes of empty pages.
func (c *Compiler) mmap(failed string) { c.mapped(failed, false) }

// fresh puts empty pages in place of the x1 bytes at x0.
func (c *Compiler) fresh() {
	c.Load(2, 3)
	c.Load(3, 0x1052)
	if c.Linux {
		c.Load(3, 0x4032)
	}
	c.Load(4, ^uint64(0))
	c.Load(5, 0)
	c.System(SysMmap)
}

// mapped does so, for a stack without huge pages: the first use of such a one would take 2 MB.
func (c *Compiler) mapped(failed string, stack bool) {
	c.Load(0, 0)
	c.Load(2, 3)
	c.Load(3, 0x1042) // private, no file, nothing set aside
	if c.Linux {
		c.Load(3, 0x4022)
		if stack {
			c.Load(3, 0x24022)
		}
	}
	c.Load(4, ^uint64(0))
	c.Load(5, 0)
	c.System(SysMmap)
	c.Bcond(Hs, failed)
}

// free takes back the block at x0 that was asked for with x1 bytes. It changes
// x0 to x3.
func (c *Compiler) free() {
	c.Label("free")
	c.Cbz(1, "freed")
	c.class(1, "free pages")
	c.count(1, -1)
	if c.Tidy {
		c.Load(16, 0xDDDDDDDDDDDDDDDD)
		c.Add(3, 0, 1)
		c.Label("poison")
		c.Subi(3, 3, 8)
		c.Str(16, 3, 0)
		c.Cmp(3, 0)
		c.Bcond(Hi, "poison")
	}
	c.AddShift(3, 28, 2, 3)
	c.Ldr(16, 3, 0)
	c.Str(16, 0, 0)
	c.Str(0, 3, 0)
	if c.HasCoroutines {
		c.hand()
	}
	c.Label("freed")
	c.Ret()
	c.Label("free pages")
	c.saveAll()
	c.pages(1)
	c.count(1, -1)
	if !c.Tidy { // where a use after this has to fail
		c.Load(16, keptSize)
		c.Cmp(1, 16)
		c.Bcond(Ls, "keep")
		c.Mov(19, 0)
		c.Mov(20, 1)
		c.Add(0, 0, 16)
		c.Sub(1, 1, 16)
		c.fresh()
		c.Mov(0, 19)
		c.Mov(1, 20)
		c.Bcond(Hs, "give back")
		c.Label("keep")
		// It comes first, and the one that was kept longest makes room.
		for i := range keptPages {
			c.Ldr(2, 28, heapKept+2*i)
			c.Ldr(3, 28, heapKept+2*i+1)
			c.Str(0, 28, heapKept+2*i)
			c.Str(1, 28, heapKept+2*i+1)
			c.Cbz(3, "kept")
			c.Mov(0, 2)
			c.Mov(1, 3)
		}
	}
	c.Label("give back")
	c.System(SysMunmap)
	c.Label("kept")
	c.loadAll()
	c.Ret()
}

// grow makes room for x3 elements of x4 bytes in the memory x0, which holds x1
// elements and has room for x2. It returns the memory in x0 and its new room
// in x1, and changes x0 to x4.
func (c *Compiler) grow() {
	c.Label("grow")
	// Memory with no room yet has nothing to move or give back: when the room
	// asked for is a heap block, alloc alone gives it. Fewer than 16 bytes
	// become as many elements as 16 bytes hold, as below.
	c.Cbnz(2, "grow all")
	c.Cbz(3, "grow all")
	c.Mul(16, 3, 4)
	c.Cmpi(16, 16)
	c.Bcond(Hs, "grow some")
	c.Load(3, 16)
	c.Udiv(3, 3, 4)
	c.Label("grow some")
	c.Lsri(16, 16, farBits)
	c.Cbnz(16, "grow all")
	c.Subi(SP, SP, 16)
	c.Str(Link, SP, 0)
	c.Str(3, SP, 1)
	c.Mul(0, 3, 4)
	c.Bl("alloc")
	c.Label(growsSome)
	c.Ldr(Link, SP, 0)
	c.Ldr(1, SP, 1)
	c.Addi(SP, SP, 16)
	c.Ret()
	c.Label("grow all")
	c.saveAll()
	c.Str(0, SP, 17)
	c.Str(1, SP, 18)
	// At least twice the room, and at least 16 bytes.
	c.Lsli(5, 2, 1)
	c.Cmp(3, 5)
	c.Csel(5, 3, 5, Hi)
	c.Mul(19, 5, 4)
	c.Cmpi(19, 16)
	c.Bcond(Hs, "grows")
	c.Load(5, 16)
	c.Udiv(5, 5, 4)
	c.Mul(19, 5, 4)
	c.Label("grows")
	c.Mov(20, 5)
	c.Cbz(2, "grow new") // it may be all that it is to have
	c.Load(16, farSize)
	c.Cmp(19, 16)
	c.Bcond(Hi, "grow far")
	c.Label("grow new")
	c.Mov(0, 19)
	c.Bl("alloc")
	c.Label(growsAll)
	c.B("grown")
	c.Label("grow far")
	c.Lsli(5, 19, 4)
	c.Udiv(5, 5, 4)
	c.Mul(1, 5, 4)
	c.Mov(20, 5)
	c.pages(1)
	c.Mov(19, 1)
	c.Bl("new pages")
	c.Cbz(0, "not grown")
	c.Label("grown")
	// Move what is there, and give the old memory back.
	c.Mov(19, 0)
	c.Ldr(1, SP, 17)
	c.Ldr(2, SP, 18)
	c.Ldr(4, SP, 5)
	c.Mul(2, 2, 4)
	c.Bl("copy")
	c.Ldr(0, SP, 17)
	c.Ldr(1, SP, 3)
	c.Ldr(4, SP, 5)
	c.Mul(1, 1, 4)
	c.Bl("free")
	c.Mov(0, 19)
	c.Mov(1, 20)
	c.loadAll()
	c.Ret()
	c.Label("not grown")
	c.loadAll()
	if c.guarded {
		c.B("starved")
	} else {
		c.B("no memory")
	}
}

func (c *Compiler) copy() { c.Label("copy"); c.Copy() }
func (c *Compiler) same() { c.Label("same"); c.Same() }

// digest hashes x1 bytes at x0, begun with x2, into x0. It changes x0 to x5.
func (c *Compiler) digest() {
	const one, two = 0xA0761D6478BD642F, 0xE7037ED1A0B428DB
	c.Label("digest")
	c.Load(5, one)
	c.Eor(2, 2, 1)
	c.Cmpi(1, 16)
	c.Bcond(Ls, "digest few")
	c.Add(1, 0, 1) // the end
	c.Label("digest more")
	c.LdrNear(3, 0, 0)
	c.LdrNear(4, 0, 8)
	c.Eor(3, 3, 5)
	c.Eor(4, 4, 2)
	c.Fold(2, 3, 4)
	c.Addi(0, 0, 16)
	c.Addi(16, 0, 16)
	c.Cmp(16, 1)
	c.Bcond(Lo, "digest more")
	c.LdrNear(3, 1, -16)
	c.LdrNear(4, 1, -8)
	c.B("digest last")
	c.Label("digest few")
	c.Load(3, 0)
	c.Load(4, 0)
	c.Cbz(1, "digest last")
	c.Short()
	c.Label("digest last")
	c.Eor(3, 3, 5)
	c.Eor(4, 4, 2)
	c.Fold(2, 3, 4)
	c.Load(3, two)
	c.Eor(3, 3, 2)
	c.Mov(4, 5)
	c.Fold(2, 3, 4)
	c.Mov(0, 2)
	c.Ret()
}

// write prints x1 bytes at x0.
func (c *Compiler) write() {
	c.Label("write")
	c.Subi(SP, SP, 32)
	c.Str(0, SP, 0)
	c.Str(1, SP, 1)
	c.Label("write more")
	c.Ldr(1, SP, 0)
	c.Ldr(2, SP, 1)
	c.Cbz(2, "written")
	c.Load(3, 1<<30)
	c.Cmp(2, 3)
	c.Csel(2, 2, 3, Lo)
	c.Load(0, 1)
	c.System(SysWrite)
	c.Bcond(Hs, "bad arguments")
	c.Ldr(1, SP, 0)
	c.Ldr(2, SP, 1)
	c.Add(1, 1, 0)
	c.Sub(2, 2, 0)
	c.Str(1, SP, 0)
	c.Str(2, SP, 1)
	c.B("write more")
	c.Label("written")
	c.Addi(SP, SP, 32)
	c.Ret()
}

// open opens the file named at x0.
func (c *Compiler) open(flags uint64) {
	if c.Linux {
		c.Mov(1, 0)
		c.Load(0, ^uint64(99)) // from the current directory
		c.Load(2, flags)
		c.Load(3, 0o600)
	} else {
		c.Load(1, flags)
		c.Load(2, 0o600)
	}
	c.System(SysOpen)
}

// fence takes addresses for a file of x1 bytes and leaves their first one in x0.
// The page behind the file is one that nothing can be read from. So a program that
// checks its memory ends if it reads past the last byte of a file that fills its
// pages.
func (c *Compiler) fence() {
	const page = 1 << 16 // the largest that a system has
	c.Load(2, page)
	c.Add(1, 1, 2)
	c.Load(2, 0)
	c.Load(3, 0x1042)
	if c.Linux {
		c.Load(3, 0x4022)
	}
	c.Load(4, ^uint64(0))
	c.Load(5, 0)
	c.System(SysMmap)
	c.Bcond(Hs, "no memory")
	c.Ldr(1, SP, 1)
}

// readFile makes the file named at x0 readable at x0, with its length in x1.
// "-" is the standard input.
func (c *Compiler) readFile() {
	c.Label("read file")
	c.Subi(SP, SP, 192)
	c.Ldrb(1, 0, 0)
	c.Cmpi(1, '-')
	c.Bcond(Ne, "open")
	c.Ldrb(1, 0, 1)
	c.Cbnz(1, "open")
	c.Str(Zero, SP, 0)
	c.B("read all")
	c.Label("open")
	c.open(0)
	c.Bcond(Hs, "bad arguments")
	c.Str(0, SP, 0)
	c.Addi(1, SP, 16)
	c.System(SysFstat)
	c.Bcond(Hs, "bad arguments")
	length := 12 // where the size of the file is
	if c.Linux {
		length = 6
	}
	c.Ldr(1, SP, 2+length)
	c.Cbz(1, "read all")
	c.Str(1, SP, 1)
	c.Load(0, 0)
	c.Load(3, 2)
	if c.Tidy {
		c.fence()
		c.Load(3, 0x12) // private, and at this place
	}
	c.Load(2, 1)
	c.Ldr(4, SP, 0)
	c.Load(5, 0)
	c.System(SysMmap)
	c.Bcond(Hs, "read all")
	c.Ldr(1, SP, 1)
	c.Addi(SP, SP, 192)
	c.Ret()
	// What has no size is read to its end, into as many addresses as it needs.
	c.Label("read all")
	c.Load(1, 1<<36)
	c.mmap("no memory")
	c.Str(0, SP, 1)
	c.Str(Zero, SP, 2)
	c.Label("read more")
	c.Ldr(0, SP, 0)
	c.Ldr(1, SP, 1)
	c.Ldr(3, SP, 2)
	c.Add(1, 1, 3)
	c.Load(2, 1<<20)
	c.System(SysRead)
	c.Bcond(Hs, "bad arguments")
	c.Ldr(3, SP, 2)
	c.Add(3, 3, 0)
	c.Str(3, SP, 2)
	c.Cbnz(0, "read more")
	c.Ldr(0, SP, 1)
	c.Ldr(1, SP, 2)
	c.Addi(SP, SP, 192)
	c.Ret()
}

// parse reads the decimal text at x0 into x0, or leaves for "bad arguments".
func (c *Compiler) parse() {
	c.Label("parse")
	c.Load(1, 0)
	c.Load(2, 0)
	c.Load(3, 0)
	c.Load(5, 10)
	c.Ldrb(4, 0, 0)
	c.Cmpi(4, '-')
	c.Bcond(Ne, "digit")
	c.Load(3, 1)
	c.Addi(0, 0, 1)
	c.Label("digit")
	c.Ldrb(4, 0, 0)
	c.Cbz(4, "digits end")
	c.Subi(4, 4, '0')
	c.Cmpi(4, 10)
	c.Bcond(Hs, "bad arguments")
	c.Addi(2, 2, 1)
	c.Cmpi(2, 19)
	c.Bcond(Hi, "bad arguments")
	c.Madd(1, 1, 5, 4)
	c.Addi(0, 0, 1)
	c.B("digit")
	c.Label("digits end")
	c.Cbz(2, "bad arguments")
	c.Load(6, 1<<63-1)
	c.Add(6, 6, 3)
	c.Cmp(1, 6)
	c.Bcond(Hi, "bad arguments")
	c.Mov(0, 1)
	c.Cbz(3, "parsed")
	c.Sub(0, Zero, 1)
	c.Label("parsed")
	c.Ret()
}

// length gives in x1 how many bytes the text at x0 has, with the zero that
// ends it.
func (c *Compiler) length() {
	c.Label("length")
	c.Load(1, 0)
	c.Label("length more")
	c.LdrbIndex(2, 0, 1)
	c.Addi(1, 1, 1)
	c.Cbnz(2, "length more")
	c.Ret()
}

// printInt writes x0 in decimal.
func (c *Compiler) printInt() {
	c.Label("print")
	c.Subi(SP, SP, 32)
	c.Addi(1, SP, 32)
	c.Load(5, 10)
	c.Load(3, 0)
	c.Cmpi(0, 0)
	c.Bcond(Ge, "print digit")
	c.Load(3, 1)
	c.Sub(0, Zero, 0)
	c.Label("print digit")
	c.Udiv(4, 0, 5)
	c.Msub(6, 4, 5, 0)
	c.Addi(6, 6, '0')
	c.Subi(1, 1, 1)
	c.Strb(6, 1, 0)
	c.Mov(0, 4)
	c.Cbnz(0, "print digit")
	c.Cbz(3, "print out")
	c.Load(6, '-')
	c.Subi(1, 1, 1)
	c.Strb(6, 1, 0)
	c.Label("print out")
	c.Addi(2, SP, 32)
	c.Sub(2, 2, 1)
	c.Load(0, 1)
	c.System(SysWrite)
	c.Addi(SP, SP, 32)
	c.Ret()
}
