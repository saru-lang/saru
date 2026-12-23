package arm64

const (
	sysExit  = 1
	sysRead  = 3
	sysWrite = 4
	sysOpen  = 5
	sysMmap  = 197

	ExitBadArguments = 2
	ExitPrecondition = 3
	ExitNoMemory     = 4
	ExitNoStack      = 5
	ExitLeak         = 9
)

// x28 points at the heap's state: a list of free blocks for each power of two,
// then the unused part of the current chunk and the count of live bytes.
const (
	classes   = 60
	heapNext  = classes
	heapEnd   = classes + 1
	heapLive  = classes + 2
	heapStack = classes + 3
	heapWords = classes + 4
	chunkSize = 1 << 20
)

func (c *compiler) runtime() {
	c.alloc()
	c.free()
	c.slot()
	c.copy()
	c.label("no stack")
	c.load(0, ExitNoStack)
	c.syscall(sysExit)
	c.label("no memory")
	c.load(0, ExitNoMemory)
	c.syscall(sysExit)
}

// class leaves in x3 the class of a block of x2 bytes and rounds x2 up to it.
func (c *compiler) class() {
	loop, end := c.unique("class"), c.unique("classed")
	c.load(3, 4)
	c.load(4, 16)
	c.label(loop)
	c.cmp(4, 2)
	c.bcond(hs, end)
	c.add(4, 4, 4)
	c.addi(3, 3, 1)
	c.cmpi(3, 47)
	c.bcond(hs, "no memory")
	c.b(loop)
	c.label(end)
	c.mov(2, 4)
}

// alloc returns x0 bytes of memory in x0, or 0 when none are asked for.
func (c *compiler) alloc() {
	c.label("alloc")
	c.cbz(0, "allocated")
	c.mov(2, 0)
	c.class()
	c.ldr(4, 28, heapLive)
	c.add(4, 4, 2)
	c.str(4, 28, heapLive)
	c.ldrIndex(0, 28, 3)
	c.cbz(0, "fresh")
	c.ldr(4, 0, 0)
	c.strIndex(4, 28, 3)
	c.label("allocated")
	c.ret()
	c.label("fresh")
	c.load(5, chunkSize)
	c.cmp(2, 5)
	c.bcond(hs, "large")
	c.ldr(0, 28, heapNext)
	c.ldr(4, 28, heapEnd)
	c.add(6, 0, 2)
	c.cmp(6, 4)
	c.bcond(hi, "chunk")
	c.str(6, 28, heapNext)
	c.ret()
	c.label("chunk")
	c.push(2)
	c.mov(1, 5)
	c.mmap()
	c.pop(2)
	c.load(5, chunkSize)
	c.add(4, 0, 5)
	c.str(4, 28, heapEnd)
	c.add(6, 0, 2)
	c.str(6, 28, heapNext)
	c.ret()
	c.label("large")
	c.mov(1, 2)
	c.mmap()
	c.ret()
}

func (c *compiler) mmap() {
	c.load(0, 0)
	c.load(2, 3)
	c.load(3, 0x1002)
	c.load(4, ^uint64(0))
	c.load(5, 0)
	c.syscall(sysMmap)
	c.bcond(hs, "no memory")
}

// free takes back the block at x0 that was asked for with x1 bytes.
func (c *compiler) free() {
	c.label("free")
	c.cbz(1, "freed")
	c.mov(2, 1)
	c.class()
	c.ldr(4, 28, heapLive)
	c.sub(4, 4, 2)
	c.str(4, 28, heapLive)
	if c.check {
		c.load(5, 0xDDDDDDDDDDDDDDDD)
		c.addi(6, 0, 0)
		c.add(7, 0, 2)
		c.label("poison")
		c.str(5, 6, 0)
		c.addi(6, 6, 8)
		c.cmp(6, 7)
		c.bcond(lo, "poison")
	}
	c.ldrIndex(4, 28, 3)
	c.str(4, 0, 0)
	c.strIndex(0, 28, 3)
	c.label("freed")
	c.ret()
}

// slot makes room for one more element of x1 bytes in the Vec at x0, counts
// it, and leaves its address in x0.
func (c *compiler) slot() {
	c.label("slot")
	c.enter(19, 20, 21, 22)
	c.mov(19, 0)
	c.mov(20, 1)
	c.ldr(1, 19, 1)
	c.ldr(2, 19, 2)
	c.cmp(1, 2)
	c.bcond(ne, "has room")
	c.load(22, 16)
	c.udiv(22, 22, 20)
	c.add(21, 2, 2)
	c.cmp(21, 22)
	c.bcond(hs, "grows")
	c.mov(21, 22)
	c.label("grows")
	c.cbnz(21, "sized")
	c.load(21, 1)
	c.label("sized")
	c.mul(0, 21, 20)
	c.bl("alloc")
	c.mov(22, 0)
	c.ldr(1, 19, 0)
	c.ldr(2, 19, 1)
	c.mul(2, 2, 20)
	c.bl("copy")
	c.ldr(0, 19, 0)
	c.ldr(1, 19, 2)
	c.mul(1, 1, 20)
	c.bl("free")
	c.str(22, 19, 0)
	c.str(21, 19, 2)
	c.label("has room")
	c.ldr(0, 19, 0)
	c.ldr(1, 19, 1)
	c.addi(2, 1, 1)
	c.str(2, 19, 1)
	c.mul(1, 1, 20)
	c.add(0, 0, 1)
	c.leave(19, 20, 21, 22)
}

// copy moves x2 bytes from x1 to x0.
func (c *compiler) copy() {
	c.label("copy")
	c.load(3, 0)
	c.label("copy words")
	c.addi(4, 3, 8)
	c.cmp(4, 2)
	c.bcond(hi, "copy bytes")
	c.rrr(0xF8606800, 5, 1, 3)
	c.rrr(0xF8206800, 5, 0, 3)
	c.mov(3, 4)
	c.b("copy words")
	c.label("copy bytes")
	c.cmp(3, 2)
	c.bcond(hs, "copied")
	c.ldrbIndex(5, 1, 3)
	c.strbIndex(5, 0, 3)
	c.addi(3, 3, 1)
	c.b("copy bytes")
	c.label("copied")
	c.ret()
}
