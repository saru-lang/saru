package arm64

import (
	"encoding/binary"

	"github.com/saru-lang/saru/pkg/native"
)

// FoldSum takes the place of the sum at x0, its polynomial in x2, the data at x3
// and in x5 how many times 64 bytes there are, at least one.
func (c *compiler) FoldSum() {
	const (
		mulLow  = 0x0EE0E000 // of the lower words
		mulHigh = 0x4EE0E000
		andV    = 0x4E201C00
		loadS   = 0xBC400000
		far     = 16 // the pairs of numbers, as Foldings has them
		near    = 17
		half    = 18
		last    = 19
		poly    = 20
		inverse = 21
		mask    = 22
		zero    = 23
	)
	c.Adr(16, c.Data(native.Foldings()))
	c.Andi(2, 2, 8)
	c.AddShift(16, 16, 2, 4)
	for i := range reg(7) {
		c.near(loadQ, far+i, 16, 16*int(i))
	}
	c.rrr(eorV, zero, zero, zero)
	c.near(loadS, 4, 0, 0)
	c.one(load4, 0, 3)
	c.rrr(eorV, 0, 0, 4)
	// moved leaves in v24 what stands for x further on.
	moved := func(x, by reg) {
		c.rrr(mulLow, 24, x, by)
		c.rrr(mulHigh, 25, x, by)
		c.rrr(eorV, 24, 24, 25)
	}
	c.Subi(5, 5, 1)
	c.Cbz(5, "folded far")
	c.Label("fold")
	c.one(load4, 4, 3)
	for i := range reg(4) {
		moved(i, far)
		c.rrr(eorV, i, 24, 4+i)
	}
	c.Subi(5, 5, 1)
	c.Cbnz(5, "fold")
	c.Label("folded far")
	for i := range reg(3) {
		moved(i, near)
		c.rrr(eorV, i+1, i+1, 24)
	}
	// From 16 bytes to 8, and to 4.
	c.rrr(mulLow, 24, 3, half)
	c.rrr(extB|8<<11, 3, 3, zero)
	c.rrr(eorV, 3, 3, 24)
	c.rrr(andV, 24, 3, mask)
	c.rrr(mulLow, 24, 24, last)
	c.rrr(extB|4<<11, 3, 3, zero)
	c.rrr(eorV, 3, 3, 24)
	c.rrr(andV, 24, 3, mask)
	c.rrr(mulLow, 24, 24, inverse)
	c.rrr(andV, 24, 24, mask)
	c.rrr(mulLow, 24, 24, poly)
	c.rrr(eorV, 3, 3, 24)
	c.one(0x0E0C3C00, 16, 3)     // umov w16, v3.s[1]
	c.near(0xB8000000, 16, 0, 0) // stur w16
	c.Pin()
}

// Turn24 takes the 25 numbers of the state of SHA-3 at x0. Each has the lower
// half of a register.
func (c *compiler) Turn24() {
	const (
		load4x = 0x0CDF2C00 // ld1 of 8 bytes for each of four registers, and the address moves on
		put4x  = 0x0C9F2C00
		load1x = 0x0C407C00
		put1x  = 0x0C007C00
		again  = 0x4DDFCC00 // ld1r.2d
		xor3   = 0xCE000000
		clear  = 0xCE200000 // bcax: n ^ (m &^ a)
		rax    = 0xCE608C00 // n ^ m turned left by 1
		xar    = 0xCE800000 // (n ^ m) turned right
	)
	four := func(op uint32, d, n, m, a reg) { c.rrr(op|uint32(a)<<10, d, n, m) }
	var b []byte
	for _, k := range native.KeysSHA3 {
		b = binary.LittleEndian.AppendUint64(b, k)
	}
	c.Adr(16, c.Data(string(b)))
	c.Mov(17, 0)
	for r := reg(0); r < 24; r += 4 {
		c.one(load4x, r, 17)
	}
	c.one(load1x, 24, 17)
	c.Load(17, 12)
	c.Label("turn 24")
	// Each round reads the state from some registers and leaves it in others, so
	// that no number has to move. This is the order of Go's keccakF1600 for ARM64,
	// in which two rounds bring each number back to its register.
	for range 2 {
		four(xor3, 25, 10, 15, 20)
		four(xor3, 26, 11, 16, 21)
		four(xor3, 27, 12, 17, 22)
		four(xor3, 28, 13, 18, 23)
		four(xor3, 29, 14, 19, 24)
		four(xor3, 25, 0, 5, 25)
		four(xor3, 26, 1, 6, 26)
		four(xor3, 27, 2, 7, 27)
		four(xor3, 28, 3, 8, 28)
		four(xor3, 29, 4, 9, 29)
		c.rrr(rax, 30, 25, 27)
		c.rrr(rax, 31, 26, 28)
		c.rrr(rax, 27, 27, 29)
		c.rrr(rax, 28, 28, 25)
		c.rrr(rax, 29, 29, 26)
		c.rrr(eorV, 0, 0, 29)
		four(xar, 25, 1, 30, 63)
		four(xar, 1, 6, 30, 20)
		four(xar, 6, 9, 28, 44)
		four(xar, 9, 22, 31, 3)
		four(xar, 22, 14, 28, 25)
		four(xar, 14, 20, 29, 46)
		four(xar, 26, 2, 31, 2)
		four(xar, 2, 12, 31, 21)
		four(xar, 12, 13, 27, 39)
		four(xar, 13, 19, 28, 56)
		four(xar, 19, 23, 27, 8)
		four(xar, 23, 15, 29, 23)
		four(xar, 15, 4, 28, 37)
		four(xar, 28, 24, 28, 50)
		four(xar, 24, 21, 30, 62)
		four(xar, 8, 8, 27, 9)
		four(xar, 4, 16, 30, 19)
		four(xar, 16, 5, 29, 28)
		four(xar, 5, 3, 27, 36)
		four(xar, 27, 18, 27, 43)
		four(xar, 3, 17, 31, 49)
		four(xar, 30, 11, 30, 54)
		four(xar, 31, 7, 31, 58)
		four(xar, 29, 10, 29, 61)
		four(clear, 20, 26, 22, 8)
		four(clear, 21, 8, 23, 22)
		four(clear, 22, 22, 24, 23)
		four(clear, 23, 23, 26, 24)
		four(clear, 24, 24, 8, 26)
		c.one(again, 26, 16)
		four(clear, 17, 30, 19, 3)
		four(clear, 18, 3, 15, 19)
		four(clear, 19, 19, 16, 15)
		four(clear, 15, 15, 30, 16)
		four(clear, 16, 16, 3, 30)
		four(clear, 10, 25, 12, 31)
		four(clear, 11, 31, 13, 12)
		four(clear, 12, 12, 14, 13)
		four(clear, 13, 13, 25, 14)
		four(clear, 14, 14, 31, 25)
		four(clear, 7, 29, 9, 4)
		four(clear, 8, 4, 5, 9)
		four(clear, 9, 9, 6, 5)
		four(clear, 5, 5, 29, 6)
		four(clear, 6, 6, 4, 29)
		four(clear, 3, 27, 0, 28)
		four(clear, 4, 28, 1, 0)
		four(clear, 0, 0, 2, 1)
		four(clear, 1, 1, 27, 2)
		four(clear, 2, 2, 28, 27)
		c.rrr(eorV, 0, 0, 26)
	}
	c.Subi(17, 17, 1)
	c.Cbnz(17, "turn 24")
	for r := reg(0); r < 24; r += 4 {
		c.one(put4x, r, 0)
	}
	c.one(put1x, 24, 0)
	c.Pin()
}
