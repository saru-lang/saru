package arm64

// The functions of std.syscall that programs need for files, for connections that
// they open and for time. How they get their arguments is told in system.go.

func init() {
	// open_to(path, how, mode): 0 reads, 1 writes anew and 2 adds to the end.
	system["syscall.open_to"] = func(c *compiler) {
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
	system["syscall.read_at"] = func(c *compiler) {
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
	system["syscall.entry_kind"] = func(c *compiler) {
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
	system["syscall.remove_directory"] = func(c *compiler) {
		if c.linux {
			c.mov(1, 0)
			c.load(0, here)
			c.load(2, 0x200) // it is a directory
		}
		c.asks(sysRemoveDirectory)
	}
	system["syscall.make_directory"] = func(c *compiler) {
		if c.linux {
			c.mov(1, 0)
			c.load(0, here)
			c.load(2, 0o777)
		} else {
			c.load(1, 0o777)
		}
		c.asks(sysMakeDirectory)
	}
	// resolve(name) asks the library of macOS. Linux has nothing to ask.
	system["syscall.resolve"] = func(c *compiler) {
		if c.linux {
			c.load(0, ^uint64(77)) // not supported
			return
		}
		unknown := c.unique("unknown")
		c.push(30)
		c.library("_gethostbyname")
		c.pin(func(reg) bool { return true }) // the library may have changed them
		c.pop(30)
		c.load(1, ^uint64(67))
		c.cbz(0, unknown)
		c.ldr(2, 0, 2) // the kind of address and its length
		c.ldr(0, 0, 3)
		c.ldr(0, 0, 0)
		c.lsri(2, 2, 32)
		c.cmpi(2, 4)
		c.bcond(ne, unknown)
		c.ldr(0, 0, 0)
		c.one(0xDAC00C00, 1, 0) // the address with its highest byte first
		c.lsri(1, 1, 32)
		c.label(unknown)
		c.mov(0, 1)
	}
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

// connect takes the address, the port, whether to send datagrams, and how many
// seconds a read may wait.
func (c *compiler) connect() {
	end := c.unique("end")
	c.one(0xDAC00C00, 9, 0) // the address with its highest byte first
	c.mov(10, 1)
	c.mov(11, 3)
	c.addi(1, 2, 1)
	if c.linux {
		c.mov(12, 1)
		c.deaf()
		c.mov(1, 12)
	}
	c.load(0, 2)
	c.load(2, 0)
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
	family := uint64(0x02_10)
	if c.linux {
		family = 2
	} else {
		c.option(0x1022) // SO_NOSIGPIPE
	}
	c.load(1, family)
	c.orr(1, 1, 9)
	c.lsri(2, 10, 8)
	c.addShift(1, 1, 2, 16)
	c.andi(2, 10, must(bitmask(0xFF)))
	c.addShift(1, 1, 2, 24)
	c.str(1, sp, 0)
	c.str(zr, sp, 1)
	c.mov(0, 6)
	c.addi(1, sp, 0)
	c.load(2, 16)
	c.asks(sysConnect)
	c.addi(sp, sp, 16)
	c.mov(7, 0)
	c.mov(0, 6)
	c.cbz(7, end)
	c.syscall(sysClose)
	c.mov(0, 7)
	c.label(end)
}
