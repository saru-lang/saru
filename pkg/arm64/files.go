package arm64

// The functions of std.syscall that programs need for files, for connections that
// they open and for time. How they get their arguments is told in system.go.

func init() {
	// openTo(path, how, mode): 0 reads, 1 writes anew and 2 adds to the end.
	system["syscall.openTo"] = func(c *compiler) {
		read, write, add := uint64(0x01000000), uint64(0x01000601), uint64(0x01000209)
		if c.linux {
			read, write, add = 0x80000, 0x80241, 0x80441
		}
		c.mov(6, 3)
		c.load(4, read)
		c.load(5, write)
		c.cmpi(2, 1)
		c.csel(4, 5, 4, eq)
		c.load(5, add)
		c.cmpi(2, 2)
		c.csel(4, 5, 4, eq)
		if c.linux {
			c.mov(1, 0)
			c.load(0, here)
			c.mov(2, 4)
			c.mov(3, 6)
		} else {
			c.mov(1, 4)
			c.mov(2, 6)
		}
		c.asks(sysOpen)
	}
	system["syscall.readAt"] = func(c *compiler) {
		c.mov(9, 4)
		c.fill(func() {
			c.mov(3, 9)
			c.asks(sysReadAt)
		})
	}
	// entries(directory, buf) reads the names in a directory.
	system["syscall.entries"] = func(c *compiler) {
		c.fill(func() {
			c.subi(sp, sp, 16)
			c.addi(3, sp, 0)
			c.asks(sysEntries)
			c.addi(sp, sp, 16)
		})
	}
	system["syscall.entryKind"] = func(c *compiler) {
		if c.linux {
			c.load(0, 18)
		} else {
			c.load(0, 20)
		}
	}
	system["syscall.length"] = func(c *compiler) {
		slot := 12
		if c.linux {
			slot = 6
		}
		c.stat(func() { c.ldr(1, sp, slot) })
	}
	system["syscall.mode"] = func(c *compiler) {
		c.stat(func() {
			if c.linux {
				c.ldr(1, sp, 2)
			} else {
				c.ldr(1, sp, 0)
				c.lsri(1, 1, 32)
			}
			c.lsli(1, 1, 48)
			c.lsri(1, 1, 48)
		})
	}
	system["syscall.permit"] = func(c *compiler) { c.asks(sysPermit) }
	system["syscall.order"] = func(c *compiler) {
		if c.linux {
			c.asks(sysSync)
			return
		}
		c.load(1, 85) // F_BARRIERFSYNC
		c.load(2, 0)
		c.asks(sysFcntl)
	}
	system["syscall.rename"] = func(c *compiler) {
		if c.linux {
			c.mov(1, 0)
			c.mov(3, 2)
			c.load(0, here)
			c.load(2, here)
		} else {
			c.mov(1, 2)
		}
		c.asks(sysRename)
	}
	system["syscall.remove"] = func(c *compiler) {
		if c.linux {
			c.mov(1, 0)
			c.load(0, here)
			c.load(2, 0)
		}
		c.asks(sysRemove)
	}
	system["syscall.removeDirectory"] = func(c *compiler) {
		if c.linux {
			c.mov(1, 0)
			c.load(0, here)
			c.load(2, 0x200) // it is a directory
		}
		c.asks(sysRemoveDirectory)
	}
	system["syscall.makeDirectory"] = func(c *compiler) {
		if c.linux {
			c.mov(1, 0)
			c.load(0, here)
			c.load(2, 0o777)
		} else {
			c.load(1, 0o777)
		}
		c.asks(sysMakeDirectory)
	}
	system["syscall.resolve"] = (*compiler).resolve
	system["syscall.connect"] = (*compiler).connect
	system["syscall.random"] = func(c *compiler) {
		c.subi(sp, sp, 16)
		c.addi(0, sp, 0)
		c.load(1, 8)
		c.load(2, 0)
		c.syscall(sysEntropy)
		c.ldr(0, sp, 0)
		c.lsri(0, 0, 16)
		c.addi(sp, sp, 16)
	}
	system["syscall.sleep"] = func(c *compiler) {
		c.subi(sp, sp, 16)
		c.load(3, 1000)
		c.udiv(1, 0, 3)
		c.msub(2, 1, 3, 0)
		if c.linux {
			c.load(3, 1000000) // nanoseconds, and microseconds on macOS
		}
		c.mul(2, 2, 3)
		c.str(1, sp, 0)
		c.str(2, sp, 1)
		c.addi(4, sp, 0)
		c.load(0, 0)
		if c.linux {
			c.mov(0, 4)
		}
		c.load(1, 0)
		c.load(2, 0)
		c.load(3, 0)
		c.asks(sysSleep)
		c.addi(sp, sp, 16)
	}
}

// here says on Linux that a path starts in the current directory.
const here = ^uint64(99)

// fill asks for input, x0 the file, x1 where to put it and x2 how much, and
// adds it to the sequence in x1 to x3.
func (c *compiler) fill(ask func()) {
	c.mov(4, 1)
	c.mov(5, 2)
	c.mov(6, 3)
	c.add(1, 1, 2)
	c.sub(2, 3, 2)
	c.limit(2)
	ask()
	c.mov(1, 4)
	c.cmpi(0, 0)
	c.csel(2, 0, zr, gt)
	c.add(2, 2, 5)
	c.mov(3, 6)
}

// stat gives what get leaves in x1, when what the system knows of the file in
// x0 is on the stack.
func (c *compiler) stat(get func()) {
	c.subi(sp, sp, 256)
	c.addi(1, sp, 0)
	c.asks(sysFstat)
	get()
	c.addi(sp, sp, 256)
	c.cmpi(0, 0)
	c.csel(0, 1, 0, eq)
}

// resolve(name, out) asks the library of macOS for the addresses of a host.
// Linux has nothing to ask. The library may change every register but some that
// no function here uses, so all that is still needed waits on the stack.
func (c *compiler) resolve() {
	if c.linux {
		c.load(0, ^uint64(77)) // not supported
		c.mov(1, 2)
		c.mov(2, 3)
		c.mov(3, 4)
		return
	}
	const back, hints, found, frame = 0, 4, 10, 96
	unknown, one, six, next, end := c.unique("unknown"), c.unique("one"), c.unique("six"), c.unique("next"), c.unique("end")
	c.subi(sp, sp, frame)
	c.str(30, sp, back)
	c.str(2, sp, back+1)
	c.str(3, sp, back+2)
	c.str(4, sp, back+3)
	c.load(1, 0x400) // only kinds of address that this computer has itself
	c.str(1, sp, hints)
	c.load(1, 1) // for streams
	c.str(1, sp, hints+1)
	for i := 2; i < 6; i++ {
		c.str(zr, sp, hints+i)
	}
	c.str(zr, sp, found)
	c.load(1, 0)
	c.addi(2, sp, 8*hints)
	c.addi(3, sp, 8*found)
	c.library("_getaddrinfo")
	c.ldr(5, sp, back+1)
	c.ldr(6, sp, back+2)
	c.ldr(7, sp, back+3)
	c.lsli(0, 0, 32)
	c.cbnz(0, unknown)
	c.ldr(9, sp, found)
	c.label(one)
	c.cbz(9, end)
	c.addi(10, 6, 17)
	c.cmp(10, 7)
	c.bcond(gt, end)
	c.add(10, 5, 6)
	c.addi(13, 10, 1)
	c.ldr(11, 9, 4) // its size, its kind, and after 4 or 8 bytes the address
	c.ldrb(12, 11, 1)
	c.cmpi(12, 30)
	c.bcond(eq, six)
	c.cmpi(12, 2)
	c.bcond(ne, next)
	c.load(12, 4)
	c.ldr(14, 11, 0)
	c.lsri(14, 14, 32)
	c.str(14, 13, 0)
	c.str(zr, 13, 1)
	c.strb(12, 10, 0)
	c.addi(6, 6, 17)
	c.b(next)
	c.label(six)
	c.load(12, 16)
	c.ldr(14, 11, 1)
	c.ldr(15, 11, 2)
	c.str(14, 13, 0)
	c.str(15, 13, 1)
	c.strb(12, 10, 0)
	c.addi(6, 6, 17)
	c.label(next)
	c.ldr(9, 9, 5)
	c.b(one)
	c.label(end)
	c.ldr(1, sp, back+2)
	c.sub(1, 6, 1)
	c.str(1, sp, back+2)
	c.str(6, sp, back+3) // the room is still in x7, which goes where the hints were
	c.str(7, sp, hints)
	c.ldr(0, sp, found)
	c.library("_freeaddrinfo")
	c.ldr(0, sp, back+2)
	c.ldr(1, sp, back+1)
	c.ldr(2, sp, back+3)
	c.ldr(3, sp, hints)
	done := c.unique("done")
	c.b(done)
	c.label(unknown)
	c.load(0, ^uint64(67))
	c.mov(1, 5)
	c.mov(2, 6)
	c.mov(3, 7)
	c.label(done)
	c.pin(func(reg) bool { return true })
	c.ldr(30, sp, back)
	c.addi(sp, sp, frame)
}

// place leaves on the stack, in four words, how the system writes the port in
// port and the address of size bytes at address. Its own size goes to x2.
func (c *compiler) place(address, size, port reg) {
	six, end := c.unique("six"), c.unique("end")
	c.subi(sp, sp, 32)
	c.str(zr, sp, 1)
	c.str(zr, sp, 3)
	c.lsri(2, port, 8)
	c.lsli(14, 2, 16)
	c.andi(2, port, must(bitmask(0xFF)))
	c.addShift(14, 14, 2, 24)
	family := [2]uint64{0x02_10, 0x1E_1C} // on macOS with the size of it all
	if c.linux {
		family = [2]uint64{2, 10}
	}
	c.cmpi(size, 16)
	c.bcond(eq, six)
	c.load(2, family[0])
	c.orr(14, 14, 2)
	for i := range 4 {
		c.ldrb(2, address, i)
		c.addShift(14, 14, 2, 32+8*i)
	}
	c.str(14, sp, 0)
	c.load(2, 16)
	c.b(end)
	c.label(six)
	c.load(2, family[1])
	c.orr(14, 14, 2)
	c.str(14, sp, 0)
	c.ldr(14, address, 0)
	c.str(14, sp, 1)
	c.ldr(14, address, 1)
	c.str(14, sp, 2)
	c.load(2, 28)
	c.label(end)
}

// family leaves the kind of socket for an address of size bytes in x0.
func (c *compiler) family(size reg) {
	c.load(0, 2)
	c.load(17, 30)
	if c.linux {
		c.load(17, 10)
	}
	c.cmpi(size, 16)
	c.csel(0, 17, 0, eq)
}

// connect takes the address, the port, whether to send datagrams, and how many
// seconds a read may wait.
func (c *compiler) connect() {
	end := c.unique("end")
	c.mov(12, 0)
	c.mov(13, 1)
	c.mov(10, 2)
	c.mov(11, 4)
	c.addi(9, 3, 1)
	if c.linux {
		c.deaf()
	}
	c.mov(1, 9)
	c.load(2, 0)
	c.family(13)
	c.asks(sysSocket)
	c.cmpi(0, 0)
	c.bcond(lt, end)
	c.mov(6, 0)
	c.subi(sp, sp, 16)
	c.str(11, sp, 0)
	c.str(zr, sp, 1)
	c.load(1, 0xFFFF)
	c.load(2, 0x1006) // SO_RCVTIMEO
	if c.linux {
		c.load(1, 1)
		c.load(2, 20)
	}
	c.addi(3, sp, 0)
	c.load(4, 16)
	c.syscall(sysSetOpt)
	c.addi(sp, sp, 16)
	if !c.linux {
		c.option(0x1022) // SO_NOSIGPIPE
	}
	if c.tasked {
		c.unblock()
	}
	c.place(12, 13, 10)
	c.mov(0, 6)
	c.addi(1, sp, 0)
	c.asks(sysConnect)
	c.addi(sp, sp, 32)
	c.mov(7, 0)
	c.mov(0, 6)
	c.cbz(7, end)
	if c.tasked {
		underWay := 36
		if c.linux {
			underWay = 115
		}
		c.cmni(7, underWay)
		c.bcond(eq, end)
	}
	c.syscall(sysClose)
	c.mov(0, 7)
	c.label(end)
}
