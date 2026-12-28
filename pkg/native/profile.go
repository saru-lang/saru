package native

import "github.com/saru-lang/saru/pkg/ir"

// A program that is made for a profile gets a signal for every millisecond of
// processor time, and writes down where it was. The samples go to file 3, which
// whoever starts the program has to open and give its full size.
//
// The signals of a timer come late on macOS: when the program next calls the system or
// writes to a new page. So there whoever starts the program sends Stop about as often, once
// the address of the code is in the file. That one goes to the first thread, whichever
// computes, and so it passes on what a timer would send to all of them.
const (
	samplesAt = 0x200000000000 // an address that nothing else takes

	// SampleBytes is the size of the file: the number of samples, the address of the
	// code, that of the heap of the first thread, a word for nothing, and for each
	// sample where the program was and where the function that it was in would return
	// to, if it calls no other.
	SampleBytes = 8*SampleHead + 16*Samples
	SampleHead  = 4 // words
	Samples     = 1<<16 - 1

	sigProf = 27
	Stop    = 7 // which macOS has no use for
)

// watch asks for the samples. It may change every register that a call may.
func (c *Compiler) watch() {
	c.told(samplesAt, SampleBytes)
	c.Load(0, sigProf)
	c.handle("sample")
	if !c.Linux {
		c.Load(0, Stop)
		c.handle("stopped")
	}
	c.Load(0, samplesAt)
	c.Str(28, 0, 2)
	c.Adr(1, "start")
	c.Str(1, 0, 1)
	if !c.Linux {
		return
	}
	c.Subi(SP, SP, 32)
	c.Load(1, 1000)
	c.Str(Zero, SP, 0)
	c.Str(1, SP, 1)
	c.Str(Zero, SP, 2)
	c.Str(1, SP, 3)
	c.Load(0, 2) // the processor time of the program and of the system for it
	c.Addi(1, SP, 0)
	c.Load(2, 0)
	c.System(SysTimer)
	c.Addi(SP, SP, 32)
}

// told maps file 3, which whoever starts the program opens and gives its full size.
func (c *Compiler) told(at, size uint64) {
	c.Load(0, at)
	c.Load(1, size)
	c.Load(2, 3)
	c.Load(3, 0x11) // shared, at this address
	c.Load(4, 3)
	c.Load(5, 0)
	c.System(SysMmap)
	c.Bcond(Hs, "bad arguments")
}

// Waiting is the part of the runtime where a thread is that has nothing to do.
const Waiting = machine + "sleep"

// CopyBytes is the size of that file for a program that counts copies, see ir.Copies.
const CopyBytes = 16 * ir.MostCopies

// sample is the handler. x2 points at what was interrupted.
func (c *Compiler) sample() {
	c.Label("sample")
	c.Interrupted()
	c.Load(5, samplesAt)
	c.Load(6, Samples)
	c.Reserve(7, 5, 6, "sampled")
	c.AddShift(5, 5, 7, 4)
	c.Str(3, 5, SampleHead)
	c.Str(4, 5, SampleHead+1)
	c.Label("sampled")
	c.Ret()
	if c.Linux {
		return
	}
	c.Label("stopped")
	if !c.HasCoroutines {
		c.B("sample")
		return
	}
	c.Subi(SP, SP, 32)
	c.Str(Link, SP, 1)
	c.Bl("sample") // a signal to this thread would find it here
	c.System(SysThread)
	c.Str(0, SP, 2)
	c.Load(5, samplesAt)
	c.Ldr(5, 5, 2)
	c.Label("stop each")
	c.Str(5, SP, 0)
	c.Ldr(6, 5, HeapSelf)
	c.Cbz(6, "stop next") // it has only just begun
	c.Ldr(0, 6, named)
	c.Ldr(1, SP, 2)
	c.Cmp(0, 1)
	c.Bcond(Eq, "stop next")
	c.Load(1, sigProf)
	c.System(SysTell)
	c.Label("stop next")
	c.Ldr(5, SP, 0)
	c.Ldr(5, 5, heapPeer)
	c.Cbnz(5, "stop each")
	c.Ldr(Link, SP, 1)
	c.Addi(SP, SP, 32)
	c.Ret()
}
