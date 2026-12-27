package native

// own holds the code of the functions that the declarations of std/internal/syscall name
// as those of a library, and that are here instead.
var own = map[string]func(c *Compiler){
	"saru_places": (*Compiler).places,
	"saru_spawn":  (*Compiler).spawn,
}

// places turns numbers of bytes into addresses: it adds x0 to each of the x2
// words at x1.
func (c *Compiler) places() {
	c.Label("each place")
	c.Cbz(2, "all places")
	c.Subi(2, 2, 1)
	c.LdrIndex(3, 1, 2)
	c.Add(3, 3, 0)
	c.StrIndex(3, 1, 2)
	c.B("each place")
	c.Label("all places")
}

// spawn starts another program on Linux, which has no library for that. x0 is
// the path, x1 has the addresses of the arguments and x2 those of the variables,
// x3 has the files that the program gets as 0, 1 and 2, and x4 is the directory
// that it starts in, or 0. x5 has five words that are 0, of which the first gets
// the number of what went wrong.
//
// The child shares all memory with this program, and its stack as well, while
// this thread waits until the other program is there. So the child must not
// write to the stack.
func (c *Compiler) spawn() {
	const (
		cloneShares = 0x100
		cloneWaits  = 0x4000
		childEnds   = 17
		brokenPipe  = 13
	)
	c.Subi(SP, SP, 48)
	for i := range 6 {
		c.Str(Reg(i), SP, i)
	}
	c.Load(0, cloneShares|cloneWaits|childEnds)
	for i := 1; i < 5; i++ {
		c.Load(Reg(i), 0)
	}
	c.System(SysClone)
	c.Bcond(Hs, "no child")
	c.Cbnz(0, "spawned")
	for i := range 3 {
		c.Ldr(0, SP, 3)
		c.Ldr(0, 0, i)
		c.Load(1, uint64(i))
		c.Load(2, 0)
		c.System(SysDup)
		c.Bcond(Hs, "stillborn")
	}
	c.Load(0, brokenPipe) // which this program may ignore
	c.Ldr(1, SP, 5)
	c.Addi(1, 1, 8)
	c.Load(2, 0)
	c.Load(3, 8)
	c.System(SysSignal)
	c.Ldr(0, SP, 4)
	c.Cbz(0, "same directory")
	c.System(SysDirectory)
	c.Bcond(Hs, "stillborn")
	c.Label("same directory")
	c.Load(0, 3)
	c.Load(1, 0xFFFFFFFF)
	c.Load(2, 4) // when the other program starts
	c.System(SysClosing)
	c.Ldr(0, SP, 0)
	c.Ldr(1, SP, 1)
	c.Ldr(2, SP, 2)
	c.System(SysProgram)
	c.Label("stillborn")
	c.Ldr(1, SP, 5)
	c.Str(0, 1, 0)
	c.Load(0, 127)
	c.System(SysLeave)
	c.Label("no child")
	c.Sub(0, Zero, 0)
	c.Label("spawned")
	c.Addi(SP, SP, 48)
}
