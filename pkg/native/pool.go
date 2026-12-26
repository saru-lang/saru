package native

// A program with coroutines has several threads, each with the state of a heap
// of its own, so that they hardly ever wait for each other.
//
// A block may be freed by another thread than the one that asked for it. Each
// has two lists of free blocks for a class: the one it uses, and a spare one.
// More than that goes to a pool, where a thread that has none left finds it. A
// whole list changes hands at once, so nobody holds the pool for long. In the
// pool, the second word of the first block of a list leads to the next list.
const (
	poolLock  = iota
	poolLists                       // the first list of each class
	poolFed   = poolLists + classes // how often coroutines asked for memory since it last failed for a test
	poolLast  = poolFed + 1         // and when it is to fail
	poolWords = (poolLast + 2) &^ 1 // an even number

	handful = 64
)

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

// pool leaves the address of its lock in x5, and in x6 that of the first
// bundle of class x2.
func (c *Compiler) pool() {
	c.Ldr(4, 28, heapPool)
	c.Addi(5, 4, 8*poolLock)
	c.Addi(6, 4, 8*poolLists)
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
	c.Ldr(0, 28, heapPool)
	c.AddShift(0, 0, 2, 3)
	c.Ldr(0, 0, poolLists)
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
