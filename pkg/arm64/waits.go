package arm64

// How tasks wait for files and connections. See std/internal/tasks/waits.sa.

// What the queue of the system is told, each with the file and a token.
const (
	macRead  = 0x0011_FFFF // EV_ADD and EV_ONESHOT, EVFILT_READ
	macWrite = 0x0011_FFFE // the same, EVFILT_WRITE
	macDrop  = 0x0002_0000 // EV_DELETE in the place of the others
	macBell  = 0x0021_FFF6 // EV_ADD and EV_CLEAR, EVFILT_USER

	linuxOnce = 1 << 30 // EPOLLONESHOT
	linuxEdge = 1 << 31 // EPOLLET
)

// tell gives the queue of macOS in x0 one change, for the file x1. how has the
// filter, the flags and what the filter takes, and token comes back with it.
func (c *compiler) tell(how, more, token reg) {
	c.subi(sp, sp, 32)
	c.str(1, sp, 0)
	c.str(how, sp, 1)
	c.str(more, sp, 2)
	c.str(token, sp, 3)
	c.addi(1, sp, 0)
	c.load(2, 1)
	c.load(3, 0)
	c.load(4, 0)
	c.load(5, 0)
	c.asks(sysWait)
	c.addi(sp, sp, 32)
}

func init() {
	system[machine+"expect"] = func(c *compiler) {
		if !c.linux {
			c.load(6, macRead)
			c.load(7, macWrite)
			c.cmpi(2, 0)
			c.csel(6, 6, 7, eq)
			c.mov(7, 3)
			c.tell(6, zr, 7)
			return
		}
		// The queue may know the file from the last time.
		end := c.unique("end")
		c.mov(6, 0)
		c.mov(7, 1)
		c.load(4, inputs|linuxOnce)
		c.load(5, room|linuxOnce)
		c.cmpi(2, 0)
		c.csel(4, 4, 5, eq)
		c.subi(sp, sp, 16)
		c.str(4, sp, 0)
		c.str(3, sp, 1)
		for _, change := range []uint64{3, 1} { // EPOLL_CTL_MOD, EPOLL_CTL_ADD
			c.mov(0, 6)
			c.load(1, change)
			c.mov(2, 7)
			c.addi(3, sp, 0)
			c.asks(sysWatch)
			c.cbz(0, end)
		}
		c.label(end)
		c.addi(sp, sp, 16)
	}
	system[machine+"forget"] = func(c *compiler) {
		if !c.linux {
			c.load(6, macRead&0xFFFF|macDrop)
			c.load(7, macWrite&0xFFFF|macDrop)
			c.cmpi(2, 0)
			c.csel(6, 6, 7, eq)
			c.tell(6, zr, zr)
			return
		}
		c.mov(2, 1)
		c.load(1, 2) // EPOLL_CTL_DEL
		c.load(3, 0)
		c.syscall(sysWatch)
	}
	system[machine+"bell"] = func(c *compiler) {
		if !c.linux {
			c.mov(7, 0)
			c.load(1, 0)
			c.load(6, macBell)
			c.tell(6, zr, zr)
			c.mov(0, 7)
			return
		}
		c.mov(6, 0)
		c.load(0, 0)
		c.load(1, 0x80800) // close on exec, never wait
		c.syscall(sysBell)
		c.mov(7, 0)
		c.subi(sp, sp, 16)
		c.load(4, inputs|linuxEdge)
		c.str(4, sp, 0)
		c.str(zr, sp, 1)
		c.mov(0, 6)
		c.load(1, 1)
		c.mov(2, 7)
		c.addi(3, sp, 0)
		c.syscall(sysWatch)
		c.addi(sp, sp, 16)
		c.mov(0, 7)
	}
	system[machine+"ring"] = func(c *compiler) {
		if !c.linux {
			c.load(1, 0)
			c.load(6, macBell&0xFFFF)
			c.load(7, 1<<24) // NOTE_TRIGGER
			c.tell(6, 7, zr)
			return
		}
		c.subi(sp, sp, 16)
		c.load(1, 1)
		c.str(1, sp, 0)
		c.addi(1, sp, 0)
		c.load(2, 8)
		c.syscall(sysWrite)
		c.addi(sp, sp, 16)
	}
	system[machine+"events"] = func(c *compiler) {
		forever, one, end := c.unique("forever"), c.unique("one"), c.unique("end")
		words := 4 // of an event, of which the last is the token
		c.mov(6, 1)
		c.mov(4, 2)
		c.subi(sp, sp, 16)
		if c.linux {
			words = 2
			c.mov(1, 6)
			c.mov(2, 4)
			c.load(5, 999)
			c.load(7, 1000)
			c.cmpi(3, 0)
			c.bcond(lt, forever)
			c.add(3, 3, 5)
			c.udiv(3, 3, 7)
			c.load(5, 1<<30)
			c.cmp(3, 5)
			c.csel(3, 3, 5, lt)
			c.label(forever)
			c.load(4, 0)
			c.load(5, 8)
		} else {
			c.load(5, 0)
			c.cmpi(3, 0)
			c.bcond(lt, forever)
			c.load(5, 1000000)
			c.udiv(7, 3, 5)
			c.msub(3, 7, 5, 3)
			c.load(5, 1000)
			c.mul(3, 3, 5)
			c.str(7, sp, 0)
			c.str(3, sp, 1)
			c.addi(5, sp, 0)
			c.label(forever)
			c.mov(3, 6)
			c.load(1, 0)
			c.load(2, 0)
		}
		c.asks(sysWait)
		c.addi(sp, sp, 16)
		// Of each event only the token stays.
		c.load(1, 0)
		c.mov(2, 6)
		c.label(one)
		c.cmp(1, 0)
		c.bcond(ge, end)
		c.ldr(3, 2, words-1)
		c.strIndex(3, 6, 1)
		c.addi(2, 2, 8*words)
		c.addi(1, 1, 1)
		c.b(one)
		c.label(end)
	}
	system[machine+"blocks"] = func(c *compiler) {
		c.load(1, 3) // F_GETFL
		c.load(2, 0)
		c.asks(sysFcntl)
		bit := uint64(4)
		if c.linux {
			bit = 0x800
		}
		c.andi(1, 0, must(bitmask(bit)))
		c.cmpi(1, 0)
		c.cset(0, eq)
	}
	system[machine+"ready"] = func(c *compiler) {
		c.subi(sp, sp, 32)
		c.mov(4, 2)
		c.load(2, 1) // POLLIN
		c.load(3, 4) // POLLOUT
		c.cmpi(1, 0)
		c.csel(2, 2, 3, eq)
		c.addShift(0, 0, 2, 32)
		c.str(0, sp, 0)
		c.addi(0, sp, 0)
		c.load(1, 1)
		c.mov(2, 4)
		if c.linux {
			c.load(5, 1000)
			c.udiv(6, 4, 5)
			c.msub(7, 6, 5, 4)
			c.load(5, 1000000)
			c.mul(7, 7, 5)
			c.str(6, sp, 1)
			c.str(7, sp, 2)
			c.addi(2, sp, 8)
			c.load(3, 0)
		}
		c.asks(sysPoll)
		c.addi(sp, sp, 32)
		c.cmni(0, 4) // a signal came
		c.csel(0, zr, 0, eq)
		c.cmpi(0, 0)
		c.cset(0, ne)
	}
	system[machine+"patience"] = func(c *compiler) {
		end := c.unique("end")
		c.askOption(0x1006, 20, 16) // SO_RCVTIMEO
		c.cbnz(0, end)
		c.ldr(0, sp, 0)
		c.ldr(1, sp, 1)
		c.lsli(1, 1, 32) // microseconds, in 32 bits on macOS
		c.lsri(1, 1, 32)
		c.load(3, 1000)
		c.udiv(1, 1, 3)
		c.madd(0, 0, 3, 1)
		c.label(end)
		c.addi(sp, sp, 32)
	}
	system[machine+"outcome"] = func(c *compiler) {
		end := c.unique("end")
		c.askOption(0x1007, 4, 4) // SO_ERROR
		c.cbnz(0, end)
		c.ldr(0, sp, 0)
		c.cmpi(0, 1) // sets the carry flag for a failure, as a call does
		c.negative()
		c.label(end)
		c.addi(sp, sp, 32)
	}
}

// askOption leaves an option of the socket in x0 on the stack, in two of four
// words, and 0 in x0 or an error.
func (c *compiler) askOption(mac, linux uint64, size uint64) {
	c.subi(sp, sp, 32)
	c.str(zr, sp, 0)
	c.str(zr, sp, 1)
	c.load(4, size)
	c.str(4, sp, 2)
	c.load(1, 0xFFFF)
	c.load(2, mac)
	if c.linux {
		c.load(1, 1)
		c.load(2, linux)
	}
	c.addi(3, sp, 0)
	c.addi(4, sp, 16)
	c.asks(sysGetOpt)
}
