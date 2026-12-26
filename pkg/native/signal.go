package native

import "github.com/saru-lang/saru/pkg/ir"

// A program that watches signals has a page for that, where its handler, which
// may run on any thread, finds the pipe that it writes the numbers to. Each
// thread has another stack for the handler, since that of a coroutine may have
// no room for it.
const (
	heardAt   = 0x200100000000 // an address that nothing else takes
	heardSize = 1 << 14

	heardPipe  = 0 // the end to write to
	heardOwner = 1 // the word that ears exchanges

	setSignals = ir.LibraryCall + "saru_heed"
)

func init() {
	own["saru_heed"] = (*Compiler).heed
	own["saru_ears"] = (*Compiler).ears
}

// uses says whether a program calls a function.
func (c *Compiler) uses(sym string) bool {
	for _, f := range c.funcs {
		for _, b := range f.Blocks {
			for _, v := range b.Values {
				if v.Op == ir.Call && v.Sym == sym {
					return true
				}
			}
		}
	}
	return false
}

// handles says whether signals come to the program.
func (c *Compiler) handles() bool { return c.profiled || c.heeds || c.HasCoroutines }

// listen makes the page.
func (c *Compiler) listen() {
	c.Load(0, heardAt)
	c.Load(1, heardSize)
	c.Load(2, 3)
	c.Load(3, 0x1012) // of this program alone, at this address
	if c.Linux {
		c.Load(3, 0x32)
	}
	c.Load(4, 0xFFFFFFFFFFFFFFFF)
	c.Load(5, 0)
	c.System(SysMmap)
	c.Bcond(Hs, "no memory")
}

// ears puts x0 in the place of the word for the owner of the signals, and gives
// what was there.
func (c *Compiler) ears() {
	again := c.Unique("again")
	c.Load(1, heardAt+8*heardOwner)
	c.Label(again)
	c.Observe(2, 1)
	c.Exchange(1, 2, 0, again)
	c.Mov(0, 2)
}

// heed has the signal x0 written to the file x1 from now on, or gives it back
// its first meaning if that is below 0.
func (c *Compiler) heed() {
	first, set := c.Unique("first"), c.Unique("set")
	c.Subi(SP, SP, 16)
	c.Str(Link, SP, 0)
	c.Lsri(2, 1, 63)
	c.Cbnz(2, first)
	c.Load(2, heardAt+8*heardPipe)
	c.Release(1, 2)
	c.handle("heard")
	c.B(set)
	c.Label(first)
	c.handle("")
	c.Label(set)
	c.Ldr(Link, SP, 0)
	c.Addi(SP, SP, 16)
}

// handle has the signal x0 handled by the code at a label, or in the way of the
// system without one. System calls go on after it.
func (c *Compiler) handle(by string) {
	c.Subi(SP, SP, 32)
	flags := uint64(0x18000004)
	c.Str(Zero, SP, 0)
	c.Str(Zero, SP, 2)
	c.Str(Zero, SP, 3)
	if by != "" {
		c.Adr(1, by)
		c.Str(1, SP, 0)
		if c.Restores {
			c.Adr(1, "handled")
			c.Str(1, SP, 2)
			flags |= 0x04000000
		}
	}
	c.Addi(1, SP, 0)
	c.Load(2, 0)
	if c.Linux {
		c.Load(3, flags)
		c.Str(3, SP, 1)
		c.Load(3, 8)
		c.System(SysSignal)
	} else {
		c.Load(3, 0x43<<32)
		c.Str(3, SP, 1)
		c.Library("_sigaction")
	}
	c.Addi(SP, SP, 32)
}

// heard is the handler for the signals that a program watches. A pipe that is
// full takes no more of them.
func (c *Compiler) heard() {
	c.Label("heard")
	c.Subi(SP, SP, 16)
	c.Str(0, SP, 0)
	c.Load(1, heardAt+8*heardPipe)
	c.Observe(0, 1)
	c.Addi(1, SP, 0)
	c.Load(2, 1)
	c.System(SysWrite)
	c.Addi(SP, SP, 16)
	c.Ret()
}

// handled is what the handlers return to where the system asks for that.
func (c *Compiler) handled() {
	if c.Restores {
		c.Label("handled")
		c.System(SysReturn)
	}
}
