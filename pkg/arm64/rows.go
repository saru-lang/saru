package arm64

// Row adds x5 times the words at x3, of which x4 says how many there are, to
// those at x0 from word x2 on, or takes that away. What is carried is in x0.
func (c *compiler) Row(away bool) {
	const (
		adds   = 0xAB000000
		adcs   = 0xBA000000
		adc    = 0x9A000000
		subs   = 0xEB000000
		sbcs   = 0xFA000000
		load2  = 0xA9400000 // ldp
		load2p = 0xA8C00000 // and the address moves on by 16 bytes
		put2   = 0xA9000000 // stp
		put2p  = 0xA8800000
		carry  = 1
		low    = 7 // to 10
		high   = 11
		had    = 15
	)
	hads := []reg{15, 16, 17, 2}
	pair := func(op uint32, a, b, n reg, words int) {
		c.emit(op | uint32(words)<<15 | uint32(b)<<10 | uint32(n)<<5 | uint32(a))
	}
	name := "row"
	first, next := uint32(adds), uint32(adcs)
	if away {
		name, first, next = "row away", subs, sbcs
	}
	// last ends the second sum, whose carry says that one is borrowed if it is clear.
	last := func() {
		if away {
			c.emit(0x9A800400 | carry<<16 | uint32(hs)<<12 | carry<<5 | carry) // cinc, if clear
			return
		}
		c.rrr(adc, carry, carry, zr)
	}
	c.AddShift(0, 0, 2, 3)
	c.Load(carry, 0)
	c.Lsri(6, 4, 2)
	c.Cbz(6, name+" by one")
	c.Label(name)
	pair(load2, low+2, low+3, 3, 2)
	pair(load2p, low, low+1, 3, 4)
	for i := range reg(4) {
		c.umulh(high+i, low+i, 5)
		c.Mul(low+i, low+i, 5)
	}
	c.rrr(adds, low, low, carry)
	for i := range reg(3) {
		c.rrr(adcs, low+1+i, low+1+i, high+i)
	}
	c.rrr(adc, carry, high+3, zr)
	pair(load2, hads[2], hads[3], 0, 2)
	pair(load2, hads[0], hads[1], 0, 0)
	c.rrr(first, hads[0], hads[0], low)
	for i := range reg(3) {
		c.rrr(next, hads[1+i], hads[1+i], low+1+i)
	}
	last()
	pair(put2, hads[2], hads[3], 0, 2)
	pair(put2p, hads[0], hads[1], 0, 4)
	c.Subi(6, 6, 1)
	c.Cbnz(6, name)
	c.Label(name + " by one")
	c.Andi(4, 4, 3)
	c.Cbz(4, name+" done")
	c.Label(name + " one")
	c.one(0xF8408400, low, 3) // ldr, and the address moves on by 8 bytes
	c.umulh(high, low, 5)
	c.Mul(low, low, 5)
	c.rrr(adds, low, low, carry)
	c.rrr(adc, carry, high, zr)
	c.Ldr(had, 0, 0)
	c.rrr(first, had, had, low)
	last()
	c.one(0xF8008400, had, 0) // str
	c.Subi(4, 4, 1)
	c.Cbnz(4, name+" one")
	c.Label(name + " done")
	c.Mov(0, carry)
}
