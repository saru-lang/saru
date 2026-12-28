package native

import "github.com/saru-lang/saru/pkg/ir"

// A program that is made for a profile gets a signal for every millisecond of
// processor time, and writes down where it was. The samples go to file 3, which
// whoever starts the program has to open and give its full size.
const (
	samplesAt = 0x200000000000 // an address that nothing else takes

	// SampleBytes is the size of the file: the number of samples, the address
	// of the code, and for each sample where the program was and where the
	// function that it was in would return to, if it calls no other.
	SampleBytes = 16 + 16*Samples
	Samples     = 1<<16 - 1

	sigProf = 27
)

// watch asks for the samples. It may change every register that a call may.
func (c *Compiler) watch() {
	c.told(samplesAt, SampleBytes)
	c.Adr(1, "start")
	c.Str(1, 0, 1)
	c.Load(0, sigProf)
	c.handle("sample")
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
	c.Str(3, 5, 2)
	c.Str(4, 5, 3)
	c.Label("sampled")
	c.Ret()
}
