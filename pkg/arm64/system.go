package arm64

import (
	"maps"
	"slices"

	"github.com/saltbo/attest/pkg/ir"
)

// The functions of std.syscall, which ask the operating system for something. A
// number comes in one register, a view as its address and length, and a
// sequence that is changed as its address, length and room. The result goes to
// x0 and a changed sequence follows it. A failure is a negative result.

const most = 1 << 30 // what one call may read or write

var system = map[string]func(c *compiler){
	// open(path: bytes) -> i64 opens a file to read it and to add to it, and
	// makes one if there is none. The path ends with a zero.
	"syscall.open": func(c *compiler) {
		if !c.linux {
			c.load(1, 0x01000000|0x0200|0x0008|0x0002) // close on exec, create, append, read and write
			c.load(2, 0o600)
			c.asks(sysOpen)
			return
		}
		end := c.unique("end")
		c.mov(6, 0)
		c.open(0x80000 | 0x400 | 2)
		c.bcond(lo, end)
		c.mov(0, 6)
		c.open(0x80000 | 0x400 | 0x40 | 2)
		c.bcond(hs, end)
		// Syncing a file need not keep its name, so a new one is kept here.
		c.mov(6, 0)
		c.syscall(sysFlush)
		c.mov(0, 6)
		c.cmni(0, 1)
		c.label(end)
		c.negative()
	},
	"syscall.read": func(c *compiler) { c.fill(func() { c.asks(sysRead) }) },
	"syscall.write": func(c *compiler) {
		c.limit(2)
		c.asks(sysWrite)
	},
	"syscall.close":    func(c *compiler) { c.asks(sysClose) },
	"syscall.truncate": func(c *compiler) { c.asks(sysTruncate) },
	// sync(file) returns when the disk itself has what was written.
	"syscall.sync": func(c *compiler) {
		if c.linux {
			c.asks(sysSync)
			return
		}
		c.load(1, 51) // F_FULLFSYNC
		c.load(2, 0)
		c.asks(sysFcntl)
	},
	// now() gives the milliseconds since 1970.
	"syscall.now": func(c *compiler) {
		c.subi(sp, sp, 16)
		if c.linux {
			c.load(0, 0)
			c.addi(1, sp, 0)
			c.syscall(sysTime)
			c.ldr(0, sp, 0)
			c.ldr(1, sp, 1)
			c.load(3, 1000000)
			c.udiv(1, 1, 3)
			c.load(3, 1000)
			c.madd(0, 0, 3, 1)
			c.addi(sp, sp, 16)
			return
		}
		c.addi(0, sp, 0)
		c.load(1, 0)
		c.load(2, 0)
		c.syscall(sysTime)
		c.ldr(0, sp, 0)
		c.ldr(1, sp, 1)
		c.lsli(1, 1, 32) // microseconds, in 32 bits
		c.lsri(1, 1, 32)
		c.load(3, 1000)
		c.udiv(1, 1, 3)
		c.madd(0, 0, 3, 1)
		c.addi(sp, sp, 16)
	},
	// listen(port, address) takes connections at an address of this computer.
	"syscall.listen": func(c *compiler) {
		failed, end := c.unique("failed"), c.unique("end")
		c.mov(7, 0)
		c.one(0xDAC00C00, 9, 1) // the address with its highest byte first
		family, reuse := uint64(0x02_10), uint64(0x0004)
		if c.linux {
			family, reuse = 0x00_02, 2
			c.deaf()
		}
		c.load(0, 2)
		c.load(1, 1)
		c.load(2, 0)
		c.asks(sysSocket)
		c.cmpi(0, 0)
		c.bcond(lt, end)
		c.mov(6, 0)
		c.option(reuse) // SO_REUSEADDR
		// The address: its size on macOS, its family, the port with its high byte
		// first, and the address.
		c.load(1, family)
		c.orr(1, 1, 9)
		c.lsri(2, 7, 8)
		c.addShift(1, 1, 2, 16)
		c.andi(2, 7, must(bitmask(0xFF)))
		c.addShift(1, 1, 2, 24)
		c.subi(sp, sp, 16)
		c.str(1, sp, 0)
		c.str(zr, sp, 1)
		c.mov(0, 6)
		c.addi(1, sp, 0)
		c.load(2, 16)
		c.asks(sysBind)
		c.addi(sp, sp, 16)
		c.cbnz(0, failed)
		c.mov(0, 6)
		c.load(1, 1024)
		c.asks(sysListen)
		c.cbnz(0, failed)
		c.unblock()
		c.mov(0, 6)
		c.b(end)
		c.label(failed)
		c.mov(7, 0)
		c.mov(0, 6)
		c.syscall(sysClose)
		c.mov(0, 7)
		c.label(end)
	},
	// accept(listener) gives the next connection, whose calls never wait.
	"syscall.accept": func(c *compiler) {
		end := c.unique("end")
		c.load(1, 0)
		c.load(2, 0)
		if c.linux {
			c.load(3, 0x80800) // close on exec, never wait
			c.asks(sysAccept)
			return
		}
		c.asks(sysAccept)
		c.cmpi(0, 0)
		c.bcond(lt, end)
		c.mov(6, 0)
		c.unblock()
		c.option(0x1022) // SO_NOSIGPIPE
		c.mov(0, 6)
		c.label(end)
	},
	"syscall.queue": func(c *compiler) {
		c.load(0, 0)
		c.asks(sysQueue)
	},
	// watch(queue, socket, what) tells of input for 0, and once of room to
	// write for 1.
	"syscall.watch": func(c *compiler) {
		if c.linux {
			// Asking for room changes what the queue watches the socket for;
			// wait changes it back.
			c.load(3, inputs)
			c.load(4, inputs|room)
			c.cmpi(2, 0)
			c.csel(3, 3, 4, eq)
			c.load(4, 1) // EPOLL_CTL_ADD
			c.load(5, 3) // EPOLL_CTL_MOD
			c.csel(4, 4, 5, eq)
			c.interest(0, 4, 1, 3)
			c.negative()
			return
		}
		c.subi(sp, sp, 32)
		c.str(1, sp, 0)
		c.load(3, 0x0001_FFFF) // EV_ADD, EVFILT_READ
		c.load(4, 0x0011_FFFE) // EV_ADD and EV_ONESHOT, EVFILT_WRITE
		c.cmpi(2, 0)
		c.csel(3, 3, 4, eq)
		c.str(3, sp, 1)
		c.str(zr, sp, 2)
		c.str(zr, sp, 3)
		c.addi(1, sp, 0)
		c.load(2, 1)
		c.load(3, 0)
		c.load(4, 0)
		c.load(5, 0)
		c.asks(sysWait)
		c.addi(sp, sp, 32)
	},
	// wait(queue, events, ms) waits for something to happen and leaves in
	// events two numbers for each thing that did: the socket, and 0 for input
	// or 1 for room to write. A negative time has no end.
	"syscall.wait": func(c *compiler) {
		if c.linux {
			c.waitLinux()
			return
		}
		one, end, forever := c.unique("one"), c.unique("end"), c.unique("forever")
		c.mov(6, 1)
		c.mov(7, 3)
		c.mov(8, 4)
		c.subi(sp, sp, 16)
		c.load(5, 0)
		c.cmpi(4, 0)
		c.bcond(lt, forever)
		c.load(9, 1000)
		c.udiv(10, 8, 9)
		c.msub(11, 10, 9, 8)
		c.load(9, 1000000)
		c.mul(11, 11, 9)
		c.str(10, sp, 0)
		c.str(11, sp, 1)
		c.addi(5, sp, 0)
		c.label(forever)
		c.mov(3, 6)
		c.lsri(4, 7, 2)
		c.load(1, 0)
		c.load(2, 0)
		c.asks(sysWait)
		c.addi(sp, sp, 16)
		c.cmpi(0, 0)
		c.csel(2, 0, zr, gt)
		c.lsli(2, 2, 1)
		// Each event shrinks from four words to two.
		c.mov(3, 6)
		c.mov(4, 6)
		c.addShift(5, 6, 2, 3)
		c.label(one)
		c.cmp(4, 5)
		c.bcond(hs, end)
		c.ldr(9, 3, 0)
		c.ldr(10, 3, 1)
		c.andi(10, 10, must(bitmask(1))) // odd for input, even for room
		c.load(11, 1)
		c.eor(10, 10, 11)
		c.str(9, 4, 0)
		c.str(10, 4, 1)
		c.addi(3, 3, 32)
		c.addi(4, 4, 16)
		c.b(one)
		c.label(end)
		c.mov(1, 6)
		c.mov(3, 7)
	},
	"syscall.exit": func(c *compiler) { c.syscall(sysExit) },
}

// asked writes the functions of std.syscall that the program uses.
func (c *compiler) asked() {
	used := map[string]bool{}
	for _, f := range c.funcs {
		for _, b := range f.Blocks {
			for _, v := range b.Values {
				if v.Op == ir.Call && system[v.Sym[1:]] != nil {
					used[v.Sym[1:]] = true
				}
			}
		}
	}
	for _, name := range slices.Sorted(maps.Keys(used)) {
		c.label(name)
		system[name](c)
		c.ret()
	}
}

// asks calls the system and leaves a failure as a negative number.
func (c *compiler) asks(number int) {
	c.syscall(number)
	c.negative()
}

// foreign lists the errors that Linux gives and what macOS calls them.
var foreign = [][2]int{{11, 35}, {36, 63}, {39, 66}, {40, 62}, {101, 51}, {104, 54}, {110, 60}, {111, 61}, {113, 65}}

// negative turns the failure of a call into a negative number, which is the
// same on every system.
func (c *compiler) negative() {
	c.sub(17, zr, 0)
	c.csel(0, 17, 0, hs)
	if c.linux {
		known := c.unique("known")
		c.bcond(lo, known)
		for _, e := range foreign {
			next := c.unique("next")
			c.cmni(0, e[0])
			c.bcond(ne, next)
			c.load(0, uint64(-e[1]))
			c.b(known)
			c.label(next)
		}
		c.label(known)
	}
}

// What a queue of Linux watches a socket for.
const (
	inputs = 1
	room   = 4
)

// interest tells the queue what to watch the socket for: change is how.
func (c *compiler) interest(queue, change, socket, what reg) {
	c.subi(sp, sp, 16)
	c.str(what, sp, 0)
	c.str(socket, sp, 1)
	c.mov(2, socket)
	c.mov(1, change)
	c.mov(0, queue)
	c.addi(3, sp, 0)
	c.syscall(sysWatch)
	c.addi(sp, sp, 16)
}

func (c *compiler) waitLinux() {
	one, end := c.unique("one"), c.unique("end")
	c.mov(6, 1)
	c.mov(7, 3)
	c.mov(9, 0)
	c.mov(3, 4)
	c.load(5, 1<<30)
	c.cmp(3, 5)
	c.csel(3, 3, 5, lt)
	c.load(5, ^uint64(0))
	c.cmpi(3, 0)
	c.csel(3, 5, 3, lt)
	c.lsri(2, 7, 1)
	c.load(5, 1<<20)
	c.cmp(2, 5)
	c.csel(2, 2, 5, lo)
	c.load(4, 0)
	c.load(5, 8)
	c.asks(sysWait)
	c.mov(10, 0)
	c.cmpi(0, 0)
	c.csel(2, 0, zr, gt)
	c.lsli(11, 2, 1)
	// Each event is two words, what happened and the socket, which become the
	// socket and 0 or 1. When there is room and input, the input is told of
	// the next time.
	c.mov(12, 6)
	c.addShift(13, 6, 11, 3)
	c.label(one)
	c.cmp(12, 13)
	c.bcond(hs, end)
	c.ldr(14, 12, 0)
	c.ldr(15, 12, 1)
	c.lsri(14, 14, 2)
	c.andi(14, 14, must(bitmask(1)))
	c.str(15, 12, 0)
	c.str(14, 12, 1)
	c.addi(12, 12, 16)
	c.cbz(14, one)
	c.load(5, 3)
	c.load(4, inputs)
	c.interest(9, 5, 15, 4)
	c.b(one)
	c.label(end)
	c.mov(0, 10)
	c.mov(1, 6)
	c.mov(2, 11)
	c.mov(3, 7)
}

// deaf lets a write to a closed connection fail instead of ending the program.
func (c *compiler) deaf() {
	c.subi(sp, sp, 32)
	c.load(1, 1) // ignore the signal
	c.str(1, sp, 0)
	c.str(zr, sp, 1)
	c.str(zr, sp, 2)
	c.str(zr, sp, 3)
	c.load(0, 13)
	c.addi(1, sp, 0)
	c.load(2, 0)
	c.load(3, 8)
	c.syscall(sysSignal)
	c.addi(sp, sp, 32)
}

func (c *compiler) limit(r reg) {
	c.load(16, most)
	c.cmp(r, 16)
	c.csel(r, r, 16, lo)
}

// unblock makes calls for the socket in x6 return at once.
func (c *compiler) unblock() {
	c.mov(0, 6)
	c.load(1, 4) // F_SETFL
	c.load(2, 4) // O_NONBLOCK
	if c.linux {
		c.load(2, 0x800)
	}
	c.syscall(sysFcntl)
}

// option turns on an option of the socket in x6.
func (c *compiler) option(name uint64) {
	c.subi(sp, sp, 16)
	c.load(1, 1)
	c.str(1, sp, 0)
	c.mov(0, 6)
	c.load(1, 0xFFFF) // SOL_SOCKET
	if c.linux {
		c.load(1, 1)
	}
	c.load(2, name)
	c.addi(3, sp, 0)
	c.load(4, 4)
	c.syscall(sysSetOpt)
	c.addi(sp, sp, 16)
}
