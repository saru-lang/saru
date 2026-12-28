package arm64

import (
	"encoding/binary"

	"github.com/saru-lang/saru/pkg/ir"
	"github.com/saru-lang/saru/pkg/native"
)

// Skills asks Linux, which leaves what the processor can do behind the
// arguments and the environment.
func (c *compiler) Skills(d reg) {
	const hardware = 16 // the name of the word, whose bits these are
	const aes, pmull, sha1, sha2, sha3, sha512 = 3, 4, 5, 6, 17, 21
	c.AddShift(16, 20, 19, 3)
	c.Label("environment")
	c.Addi(16, 16, 8) // behind the zero after the arguments, and on to the next
	c.Ldr(17, 16, 0)
	c.Cbnz(17, "environment")
	c.Addi(16, 16, 8)
	c.Load(d, 0)
	c.Label("next fact")
	c.Ldr(17, 16, 0)
	c.Cbz(17, "all facts")
	c.Addi(16, 16, 16)
	c.Cmpi(17, hardware)
	c.Bcond(ne, "next fact")
	c.LdrNear(16, 16, -8)
	c.Lsri(17, 16, sha2)
	c.Andi(d, 17, ir.SkillSHA256)
	for _, x := range [][2]int{{sha1, 2}, {sha512, 3}, {sha3, 4}} { // SkillSHA1, SkillSHA512 and SkillSHA3
		c.Lsri(17, 16, x[0])
		c.Andi(17, 17, 1)
		c.AddShift(d, d, 17, x[1])
	}
	c.Lsri(17, 16, aes)
	c.Lsri(16, 16, pmull)
	c.And(16, 16, 17)
	c.Andi(16, 16, 1)
	c.AddShift(d, d, 16, 1) // SkillAES
	c.Label("all facts")
}

const (
	load4 = 0x4CDF2000 // ld1 of four registers, and the address moves on
	put4  = 0x4C9F2000 // st1, the same
	extB  = 0x6E000000 // 16 bytes of n and m behind it, from a place on
)

// keys256 are the constants of SHA-256.
var keys256 = func() string {
	var b []byte
	for _, k := range native.Keys256 {
		b = binary.LittleEndian.AppendUint32(b, k)
	}
	return string(b)
}()

// Compress takes the state at x0, the data from x2 + x4 on and the count of
// blocks in x5.
func (c *compiler) Compress() {
	const (
		load2  = 0x4C40A000
		store2 = 0x4C00A000
		turn   = 0x6E200800 // rev32
		h, h2  = 0x5E004000, 0x5E005000
		su0    = 0x5E282800
		su1    = 0x5E006000
	)
	c.Cmpi(5, 1)
	c.Bcond(lt, "compressed")
	c.Add(2, 2, 4)
	c.Adr(16, c.Data(keys256))
	for k := reg(16); k < 32; k += 4 {
		c.one(load4, k, 16)
	}
	c.one(load2, 0, 0)
	c.Label("compress")
	c.one(load4, 4, 2)
	for m := reg(4); m < 8; m++ {
		c.one(turn, m, m)
	}
	c.rrr(orrV, 2, 0, 0)
	c.rrr(orrV, 3, 1, 1)
	for i := range reg(16) {
		m := func(n reg) reg { return 4 + (i+n)%4 }
		c.rrr(addS, 8, m(0), 16+i)
		if i < 12 {
			c.one(su0, m(0), m(1))
		}
		c.rrr(orrV, 9, 2, 2)
		c.rrr(h, 2, 3, 8)
		c.rrr(h2, 3, 9, 8)
		if i < 12 {
			c.rrr(su1, m(0), m(2), m(3))
		}
	}
	c.rrr(addS, 0, 0, 2)
	c.rrr(addS, 1, 1, 3)
	c.Subi(5, 5, 1)
	c.Cbnz(5, "compress")
	c.one(store2, 0, 0)
	c.Pin() // the constants of the program are in some of these registers
	c.Label("compressed")
}

// Compress1 is the same for SHA-1.
func (c *compiler) Compress1() {
	const (
		turn    = 0x6E200800 // rev32
		next    = 0x5E280800 // sha1h, for the fifth number
		su0     = 0x5E003000
		su1     = 0x5E281800
		loadS   = 0xBC400000
		storeS  = 0xBC000000
		choose  = 0x5E000000
		parity  = 0x5E001000
		major   = 0x5E002000
		keys    = 16
		message = 4
	)
	c.Cmpi(5, 1)
	c.Bcond(lt, "compressed 1")
	c.Add(2, 2, 4)
	for i, k := range native.Keys1 {
		c.Load(16, uint64(k))
		c.one(repeat4, reg(keys+i), 16)
	}
	c.one(quad, 0, 0)
	c.near(loadS, 1, 0, 16)
	c.Label("compress 1")
	c.one(load4, message, 2)
	for m := reg(message); m < message+4; m++ {
		c.one(turn, m, m)
	}
	c.rrr(orrV, 2, 0, 0)
	c.rrr(orrV, 3, 1, 1)
	for i := range reg(20) {
		m := func(n reg) reg { return message + (i+n)%4 }
		c.rrr(addS, 20, m(0), keys+i/5)
		if i < 16 {
			c.rrr(su0, m(0), m(1), m(2))
		}
		// The fifth number of the next round goes to the other register, so
		// that no round waits on a move.
		e := [2]reg{1, 21}
		c.one(next, e[(i+1)%2], 0)
		c.rrr([]uint32{choose, parity, major, parity}[i/5], 0, e[i%2], 20)
		if i < 16 {
			c.one(su1, m(0), m(3))
		}
	}
	c.rrr(addS, 0, 0, 2)
	c.rrr(addS, 1, 1, 3)
	c.Subi(5, 5, 1)
	c.Cbnz(5, "compress 1")
	c.one(0x3D800000, 0, 0)
	c.near(storeS, 1, 0, 16)
	c.Pin()
	c.Label("compressed 1")
}

// Compress512 is the same for SHA-512, with two numbers in a register.
func (c *compiler) Compress512() {
	const (
		words   = 0x4E200800 // rev64
		h, h2   = 0xCE608000, 0xCE608400
		su0     = 0xCEC08000
		su1     = 0xCE608800
		addD    = 0x4EE08400
		load1   = 0x4CDF7000 // and the address moves on
		swap    = extB | 8<<11
		message = 16
		keep    = 24
	)
	c.Cmpi(5, 1)
	c.Bcond(lt, "compressed 512")
	c.Add(2, 2, 4)
	var b []byte
	for _, k := range native.Keys512 {
		b = binary.LittleEndian.AppendUint64(b, k)
	}
	c.Adr(6, c.Data(string(b)))
	for i := range reg(4) {
		c.near(loadQ, i, 0, 16*int(i))
	}
	c.Label("compress 512")
	c.Mov(16, 6)
	c.one(load4, message, 2)
	c.one(load4, message+4, 2)
	for m := reg(message); m < message+8; m++ {
		c.one(words, m, m)
	}
	for i := range reg(4) {
		c.rrr(orrV, keep+i, i, i)
	}
	ab, cd, ef, gh, free := reg(0), reg(1), reg(2), reg(3), reg(4)
	for i := range reg(40) {
		m := func(n reg) reg { return message + (i+n)%8 }
		c.one(load1, 5, 16)
		c.rrr(addD, 5, 5, m(0))
		c.rrr(swap, 5, 5, 5)
		c.rrr(swap, 6, ef, gh)
		c.rrr(swap, 7, cd, ef)
		c.rrr(addD, gh, gh, 5)
		if i < 32 {
			c.rrr(swap, 5, m(4), m(5))
			c.one(su0, m(0), m(1))
		}
		c.rrr(h, gh, 6, 7)
		if i < 32 {
			c.rrr(su1, m(0), m(7), 5)
		}
		c.rrr(addD, free, cd, gh)
		c.rrr(h2, gh, cd, ab)
		ab, cd, ef, gh, free = gh, ab, free, ef, cd
	}
	// After 40 steps each number is in its register again.
	for i := range reg(4) {
		c.rrr(addD, i, i, keep+i)
	}
	c.Subi(5, 5, 1)
	c.Cbnz(5, "compress 512")
	for i := range reg(4) {
		c.near(0x3C800000, i, 0, 16*int(i)) // stur
	}
	c.Pin()
	c.Label("compressed 512")
}

// CrossBlocks takes the blocks to change at x0, the stretched key at x2 with
// its length in x3, the first number at x4, in the last bytes of its block,
// and the count of blocks in x6.
func (c *compiler) CrossBlocks() {
	const (
		round = 0x4E284800 // aese: adds a part of the key, and then all but mixes the columns
		mix   = 0x4E286800 // aesmc
		last  = 30         // the register of the last part of the key
		start = 31
	)
	c.one(quad, start, 4)
	c.near(loadW, 7, 4, 12)
	c.emit(0x5AC00800 | 7<<5 | 7) // rev w7, w7
	// The last 11 parts of the key are in v20 to v30 for each length.
	c.Cmpi(3, 16*13)
	c.Bcond(lo, "aes 128")
	c.Bcond(eq, "aes 192")
	c.near(loadQ, 16, 2, 0)
	c.near(loadQ, 17, 2, 16)
	c.Addi(2, 2, 32)
	c.Label("aes 192")
	c.near(loadQ, 18, 2, 0)
	c.near(loadQ, 19, 2, 16)
	c.Addi(2, 2, 32)
	c.Label("aes 128")
	c.one(load4, 20, 2)
	c.one(load4, 24, 2)
	for k := reg(28); k <= last; k++ {
		c.near(loadQ, k, 2, 16*int(k-28))
	}
	// stream leaves in v0 and on the bits for the next blocks.
	stream := func(blocks reg) {
		name := map[reg]string{1: "one", 8: "eight", 12: "twelve"}[blocks]
		for i := range blocks {
			c.Addi(16, 7, int(i))
			c.emit(0x5AC00800 | 16<<5 | 16)
			c.rrr(orrV, i, start, start)
			c.one(0x4E1C1C00, i, 16) // mov v.s[3], w16
		}
		c.Addi(7, 7, int(blocks))
		rounds := func(from, to reg) {
			for k := from; k < to; k++ {
				for i := range blocks {
					c.one(round, i, k)
					c.one(mix, i, i)
				}
			}
		}
		c.Cmpi(3, 16*13)
		c.Bcond(lo, name+" 128")
		c.Bcond(eq, name+" 192")
		rounds(16, 18)
		c.Label(name + " 192")
		rounds(18, 20)
		c.Label(name + " 128")
		rounds(20, last-1)
		for i := range blocks {
			c.one(round, i, last-1)
			c.rrr(eorV, i, i, last)
		}
	}
	// Twelve blocks at a time keep the processor busy while each waits for its last round.
	c.Label("cross twelve")
	c.Cmpi(6, 12)
	c.Bcond(lt, "cross eight")
	stream(12)
	c.Mov(16, 0)
	for g := range reg(3) {
		c.one(load4, 12, 16)
		for i := range reg(4) {
			c.rrr(eorV, 4*g+i, 4*g+i, 12+i)
		}
	}
	for g := range reg(3) {
		c.one(put4, 4*g, 0)
	}
	c.Subi(6, 6, 12)
	c.B("cross twelve")
	c.Label("cross eight")
	c.Cmpi(6, 8)
	c.Bcond(lt, "cross few")
	stream(8)
	c.Mov(16, 0)
	c.one(load4, 8, 16)
	c.one(load4, 12, 16)
	for i := range reg(8) {
		c.rrr(eorV, i, i, 8+i)
	}
	c.one(put4, 0, 0)
	c.one(put4, 4, 0)
	c.Subi(6, 6, 8)
	c.B("cross eight")
	c.Label("cross few")
	c.Cmpi(6, 1)
	c.Bcond(lt, "crossed")
	stream(1)
	c.one(quad, 8, 0)
	c.rrr(eorV, 0, 0, 8)
	c.one(0x3D800000, 0, 0)
	c.Addi(0, 0, 16)
	c.Subi(6, 6, 1)
	c.B("cross few")
	c.Label("crossed")
	c.Pin()
}

// Substitute changes the four bytes at x0. The instruction also moves the rows, which
// changes nothing where all columns are the same.
func (c *compiler) Substitute() {
	const (
		all   = 0x4D40C800 // ld1r of 4 bytes
		round = 0x4E284800 // aese, with a part of the key that is zero
		put   = 0x0D008000 // st1 of the first 4 bytes
	)
	c.one(all, 0, 0)
	c.rrr(eorV, 1, 1, 1)
	c.one(round, 0, 1)
	c.one(put, 0, 0)
	c.Pin()
}

// OpenBlocks takes the blocks to decrypt at x0, the stretched key at x2 with its
// length in x3, and the count of blocks in x4.
func (c *compiler) OpenBlocks() {
	const (
		round = 0x4E285800 // aesd: adds a part of the key, and then undoes all but the mixing of the columns
		unmix = 0x4E287800 // aesimc
		last  = 30
	)
	// The parts of the key in the order of their use end in v30 for each length. All but
	// the first and the last are added to columns that are not mixed.
	parts := func(from, to reg) {
		for k := from; k <= to; k++ {
			c.near(loadQ, k, 2, 16*int(last-k))
		}
	}
	unmixed := func(from, to reg) {
		for k := from; k <= to; k++ {
			c.one(unmix, k, k)
		}
	}
	parts(20, last)
	unmixed(21, last-1)
	c.Cmpi(3, 16*13)
	c.Bcond(lo, "key unmixed")
	parts(18, 19)
	unmixed(19, 20)
	c.Bcond(eq, "key unmixed")
	parts(16, 17)
	unmixed(17, 18)
	c.Label("key unmixed")
	open := func(blocks reg) {
		name := "open eight"
		if blocks == 1 {
			name = "open one"
		}
		rounds := func(from, to reg) {
			for k := from; k < to; k++ {
				for i := range blocks {
					c.one(round, i, k)
					c.one(unmix, i, i)
				}
			}
		}
		c.Cmpi(3, 16*13)
		c.Bcond(lo, name+" 128")
		c.Bcond(eq, name+" 192")
		rounds(16, 18)
		c.Label(name + " 192")
		rounds(18, 20)
		c.Label(name + " 128")
		rounds(20, last-1)
		for i := range blocks {
			c.one(round, i, last-1)
			c.rrr(eorV, i, i, last)
		}
	}
	c.Label("open eight")
	c.Cmpi(4, 8)
	c.Bcond(lt, "open few")
	c.Mov(16, 0)
	c.one(load4, 0, 16)
	c.one(load4, 4, 16)
	open(8)
	c.one(put4, 0, 0)
	c.one(put4, 4, 0)
	c.Subi(4, 4, 8)
	c.B("open eight")
	c.Label("open few")
	c.Cmpi(4, 1)
	c.Bcond(lt, "opened")
	c.one(quad, 0, 0)
	open(1)
	c.one(0x3D800000, 0, 0)
	c.Addi(0, 0, 16)
	c.Subi(4, 4, 1)
	c.B("open few")
	c.Label("opened")
	c.Pin()
}

// AddUp takes the sum at x0 and the key at x2, each as two numbers with the
// higher one first, the data at x4 and the count of blocks in x6.
//
// With the bits of each byte turned around, bit n of a register stands for the
// power n of X. A product has twice as many, and as X**128 is
// X**7 + X**2 + X + 1, which is the number 0x87, its upper half comes down as a
// multiple of that.
func (c *compiler) AddUp() {
	const (
		bits    = 0x6E605800 // turns the bits of each byte around
		words   = 0x4E200800 // turns the bytes of each word around
		mulLow  = 0x0EE0E000 // of the lower words
		mulHigh = 0x4EE0E000
		sum     = 0
		powers  = 8 // the key, its square and so on, and from 16 on the same with their words exchanged
		zero    = 24
		poly    = 25
	)
	swap := func(d, n reg) { c.rrr(extB|8<<11, d, n, n) }
	// Products add up in two sets of the lower, upper and middle parts, so that
	// half of them do not wait for the other half: v1, v2 and v3, and v24, v30 and v31.
	sets := [2][3]reg{{1, 2, 3}, {zero, 30, 31}}
	// times adds the product of x and a power to a set, or starts the set with it.
	times := func(x, power reg, set int, start bool) {
		lo, hi, mid := sets[set][0], sets[set][1], sets[set][2]
		if start {
			c.rrr(mulLow, lo, x, powers+power)
			c.rrr(mulHigh, hi, x, powers+power)
			c.rrr(mulLow, mid, x, powers+8+power)
			c.rrr(mulHigh, 29, x, powers+8+power)
			c.rrr(eorV, mid, mid, 29)
			return
		}
		c.rrr(mulLow, 26, x, powers+power)
		c.rrr(mulHigh, 27, x, powers+power)
		c.rrr(mulLow, 28, x, powers+8+power)
		c.rrr(mulHigh, 29, x, powers+8+power)
		c.rrr(eorV, 28, 28, 29)
		c.rrr(eorV, lo, lo, 26)
		c.rrr(eorV, hi, hi, 27)
		c.rrr(eorV, mid, mid, 28)
	}
	// down leaves in d what all that makes.
	down := func(d reg) {
		c.rrr(extB|8<<11, 26, zero, 3)
		c.rrr(extB|8<<11, 27, 3, zero)
		c.rrr(eorV, 1, 1, 26)
		c.rrr(eorV, 2, 2, 27)
		c.rrr(mulHigh, 28, 2, poly)
		c.rrr(extB|8<<11, 26, zero, 28)
		c.rrr(extB|8<<11, 27, 28, zero)
		c.rrr(eorV, 1, 1, 26)
		c.rrr(eorV, 2, 2, 27)
		c.rrr(mulLow, 28, 2, poly)
		c.rrr(eorV, d, 1, 28)
	}
	c.rrr(eorV, zero, zero, zero)
	c.Load(16, 0x87)
	c.one(0x4E080C00, poly, 16) // dup v.2d, x16
	c.one(quad, sum, 0)
	c.one(words, sum, sum)
	c.one(bits, sum, sum)
	c.one(quad, powers, 2)
	c.one(words, powers, powers)
	c.one(bits, powers, powers)
	swap(powers+8, powers)
	c.Cmpi(6, 16)
	c.Bcond(lt, "add few")
	for i := reg(1); i < 8; i++ {
		times(powers+i-1, 0, 0, true)
		down(powers + i)
		swap(powers+8+i, powers+i)
	}
	c.Label("add eight")
	// The first of them needs the sum, so it comes last, and the others do not wait.
	c.Addi(16, 4, 64)
	for half := range reg(2) {
		c.one(load4, 4, 16-12*half)
		for i := range reg(4) {
			c.one(bits, 4+i, 4+i)
		}
		if half == 1 {
			c.rrr(eorV, 4, 4, sum)
		}
		for i := range reg(4) {
			times(7-i, i+4*half, 1-int(half), i == 0)
		}
	}
	c.Addi(4, 4, 64)
	for k := range 3 {
		c.rrr(eorV, sets[0][k], sets[0][k], sets[1][k])
	}
	c.rrr(eorV, zero, zero, zero)
	down(sum)
	c.Subi(6, 6, 8)
	c.Cmpi(6, 8)
	c.Bcond(ge, "add eight")
	c.Label("add few")
	c.Cmpi(6, 1)
	c.Bcond(lt, "added up")
	c.one(quad, 4, 4)
	c.Addi(4, 4, 16)
	c.one(bits, 4, 4)
	c.rrr(eorV, 4, 4, sum)
	times(4, 0, 0, true)
	down(sum)
	c.Subi(6, 6, 1)
	c.B("add few")
	c.Label("added up")
	c.one(bits, sum, sum)
	c.one(words, sum, sum)
	c.one(0x3D800000, sum, 0)
	c.Pin()
}
