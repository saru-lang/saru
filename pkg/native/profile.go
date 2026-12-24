package native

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
	c.Load(0, samplesAt)
	c.Load(1, SampleBytes)
	c.Load(2, 3)
	c.Load(3, 0x11) // shared, at this address
	c.Load(4, 3)
	c.Load(5, 0)
	c.Syscall(SysMmap)
	c.Bcond(Hs, "bad arguments")
	c.Adr(1, "start")
	c.Str(1, 0, 1)
	c.Subi(SP, SP, 32)
	c.Adr(1, "sample")
	c.Str(1, SP, 0)
	c.Str(Zero, SP, 2)
	c.Str(Zero, SP, 3)
	flags := uint64(0x18000004)
	if c.Restores {
		c.Adr(1, "end of sample")
		c.Str(1, SP, 2)
		flags |= 0x04000000
	}
	c.Load(0, sigProf)
	c.Addi(1, SP, 0)
	c.Load(2, 0)
	// The handler gets the registers, and system calls go on after it.
	if c.Linux {
		c.Load(3, flags)
		c.Str(3, SP, 1)
		c.Load(3, 8)
		c.Syscall(SysSignal)
	} else {
		c.Load(3, 0x43<<32)
		c.Str(3, SP, 1)
		c.Library("_sigaction")
	}
	c.Load(1, 1000)
	c.Str(Zero, SP, 0)
	c.Str(1, SP, 1)
	c.Str(Zero, SP, 2)
	c.Str(1, SP, 3)
	c.Load(0, 2) // the processor time of the program and of the system for it
	c.Addi(1, SP, 0)
	c.Load(2, 0)
	c.Syscall(SysTimer)
	c.Addi(SP, SP, 32)
}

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
	if c.Restores {
		c.Label("end of sample")
		c.Syscall(SysReturn)
	}
}
