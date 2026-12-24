package arm64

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
func (c *compiler) watch() {
	c.load(0, samplesAt)
	c.load(1, SampleBytes)
	c.load(2, 3)
	c.load(3, 0x11) // shared, at this address
	c.load(4, 3)
	c.load(5, 0)
	c.syscall(sysMmap)
	c.bcond(hs, "bad arguments")
	c.adr(1, "start")
	c.str(1, 0, 1)
	c.subi(sp, sp, 32)
	c.adr(1, "sample")
	c.str(1, sp, 0)
	c.str(zr, sp, 2)
	c.str(zr, sp, 3)
	c.load(0, sigProf)
	c.addi(1, sp, 0)
	c.load(2, 0)
	// The handler gets the registers, and system calls go on after it.
	if c.linux {
		c.load(3, 0x18000004)
		c.str(3, sp, 1)
		c.load(3, 8)
		c.syscall(sysSignal)
	} else {
		c.load(3, 0x43<<32)
		c.str(3, sp, 1)
		c.library("_sigaction")
	}
	c.load(1, 1000)
	c.str(zr, sp, 0)
	c.str(1, sp, 1)
	c.str(zr, sp, 2)
	c.str(1, sp, 3)
	c.load(0, 2) // the processor time of the program and of the system for it
	c.addi(1, sp, 0)
	c.load(2, 0)
	c.syscall(sysTimer)
	c.addi(sp, sp, 32)
}

// sample is the handler. x2 points at what was interrupted.
func (c *compiler) sample() {
	c.label("sample")
	pc, link := 55, 53
	if !c.linux {
		c.ldr(2, 2, 6)
		pc, link = 34, 32
	}
	c.ldr(3, 2, pc)
	c.ldr(4, 2, link)
	c.load(5, samplesAt)
	c.load(6, Samples)
	c.label("count sample")
	c.claim(7, 5)
	c.cmp(7, 6)
	c.bcond(hs, "sampled")
	c.addi(9, 7, 1)
	c.settle(10, 9, 5)
	c.cbnz(10, "count sample")
	c.addShift(5, 5, 7, 4)
	c.str(3, 5, 2)
	c.str(4, 5, 3)
	c.label("sampled")
	c.ret()
}
