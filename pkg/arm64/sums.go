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
	c.Load(17, 24)
	c.Label("turn 24")
	// The sums of the columns are in v25 to v29, and what each column gets.
	sum := func(x reg) reg { return 25 + x%5 }
	for x := range reg(5) {
		four(xor3, sum(x), x, x+5, x+10)
	}
	for x := range reg(5) {
		four(xor3, sum(x), sum(x), x+15, x+20)
	}
	c.rrr(rax, 30, sum(4), sum(1)) // for column 0
	c.rrr(rax, sum(1), sum(1), sum(3))
	c.rrr(rax, sum(3), sum(3), sum(0))
	c.rrr(rax, sum(0), sum(0), sum(2))
	c.rrr(rax, sum(2), sum(2), sum(4))
	gets := func(i reg) reg { return []reg{30, sum(0), sum(1), sum(2), sum(3)}[i%5] }
	c.rrr(eorV, 0, 0, gets(0))
	// Each number but the first goes to the place of the next in one circle.
	turned := func(d, i reg) { four(xar, d, i, gets(i), reg(64-native.TurnsSHA3[i])) }
	to := func(i reg) reg { x, y := i%5, i/5; return y + 5*((2*x+3*y)%5) }
	from := map[reg]reg{}
	for i := range reg(25) {
		from[to(i)] = i
	}
	turned(sum(4), 1)
	d := reg(1)
	for ; from[d] != 1; d = from[d] {
		turned(d, from[d])
	}
	c.rrr(orrV, d, sum(4), sum(4))
	for y := reg(0); y < 25; y += 5 {
		c.rrr(orrV, 25, y, y)
		c.rrr(orrV, 26, y+1, y+1)
		four(clear, y, y, y+2, y+1)
		four(clear, y+1, y+1, y+3, y+2)
		four(clear, y+2, y+2, y+4, y+3)
		four(clear, y+3, y+3, 25, y+4)
		four(clear, y+4, y+4, 26, 25)
	}
	c.one(again, 25, 16)
	c.rrr(eorV, 0, 0, 25)
	c.Subi(17, 17, 1)
	c.Cbnz(17, "turn 24")
	for r := reg(0); r < 24; r += 4 {
		c.one(put4x, r, 0)
	}
	c.one(put1x, 24, 0)
	c.Pin()
}
