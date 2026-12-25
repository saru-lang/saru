package arm64

import (
	"encoding/binary"

	"github.com/saru-lang/saru/pkg/native"
)

const (
	repeat4 = 0x4E040C00 // dup v.4s, w, and with 8 more in the place of the lane from a lane
	trnS    = 0x4E802800
	trnS2   = 0x4E806800
	trnD    = 0x4EC02800
	trnD2   = 0x4EC06800
)

// Four blocks are made at once: each of v0 to v15 has one word of the state for
// all of them. What they began with is in v16 to v19, in the order of the state,
// where v20 has the count of each block instead of the first word of v19.
const (
	starts = 16
	counts = 20
	turn8  = 21
	four   = 22
	spare  = 23
)

// chachaStarts leaves what does not change, from the key at x2 for the rest.
func (c *compiler) chachaStarts(key, count reg) {
	var b []byte
	for _, n := range native.ChaChaWords {
		b = binary.LittleEndian.AppendUint32(b, n)
	}
	b = append(b, native.ChaChaTurn8...)
	b = append(b, "\x00\x00\x00\x00\x01\x00\x00\x00\x02\x00\x00\x00\x03\x00\x00\x00"...)
	c.Adr(16, c.Data(string(b)))
	c.near(loadQ, starts, 16, 0)
	c.near(loadQ, turn8, 16, 16)
	c.near(loadQ, spare, 16, 32)
	c.near(loadQ, starts+1, key, 0)
	c.near(loadQ, starts+2, key, 16)
	c.one(repeat4, counts, count)
	c.rrr(addS, counts, counts, spare)
}

// chachaRepeat leaves in d the number that word i begins with.
func (c *compiler) chachaRepeat(d reg, i int) {
	if i == 12 {
		c.rrr(orrV, d, counts, counts)
		return
	}
	c.emit(0x4E040400 | uint32(i%4)<<19 | uint32(starts+i/4)<<5 | uint32(d))
}

// chachaRounds makes twice as many rounds.
func (c *compiler) chachaRounds(name string, doubles int) {
	for i := range 16 {
		c.chachaRepeat(reg(i), i)
	}
	turn := func(d, n reg, by uint32) {
		c.emit(0x4F005400 | (32+by)<<16 | uint32(n)<<5 | uint32(d)) // shl
		c.emit(0x6F004400 | (32+by)<<16 | uint32(n)<<5 | uint32(d)) // sri by 32-by
	}
	// Two steps for four quarters each keep the units of the processor busy.
	quarters := func(k [4][4]reg) {
		each := func(f func(a, b, c, d, t reg)) {
			for i, q := range k {
				f(q[0], q[1], q[2], q[3], reg(24+i))
			}
		}
		for _, by := range [][2]uint32{{16, 12}, {8, 7}} {
			each(func(a, b, _, _, _ reg) { c.rrr(addS, a, a, b) })
			each(func(a, _, _, d, _ reg) { c.rrr(eorV, d, d, a) })
			each(func(_, _, _, d, _ reg) {
				if by[0] == 16 {
					c.one(0x6E600800, d, d) // rev32 v.8h
				} else {
					c.rrr(tblB, d, d, turn8)
				}
			})
			each(func(_, _, x, d, _ reg) { c.rrr(addS, x, x, d) })
			each(func(_, b, x, _, t reg) { c.rrr(eorV, t, b, x) })
			each(func(_, b, _, _, t reg) { turn(b, t, by[1]) })
		}
	}
	c.Load(17, uint64(doubles))
	c.Label(name)
	quarters([4][4]reg{{0, 4, 8, 12}, {1, 5, 9, 13}, {2, 6, 10, 14}, {3, 7, 11, 15}})
	quarters([4][4]reg{{0, 5, 10, 15}, {1, 6, 11, 12}, {2, 7, 8, 13}, {3, 4, 9, 14}})
	c.Subi(17, 17, 1)
	c.Cbnz(17, name)
}

// CrossFours takes the bytes to change at x0 and their count in x1, the key at
// x2, the number of the first block in x4 and the nonce at x5.
func (c *compiler) CrossFours() {
	c.Cmpi(1, 256)
	c.Bcond(lt, "crossed fours")
	c.chachaStarts(2, 4)
	c.near(loadX, 16, 5, 0)
	c.near(loadW, 17, 5, 8)
	c.Lsli(6, 16, 32)
	c.one(0x4E081C00, starts+3, 6) // mov v.d[0], x6
	c.Lsri(16, 16, 32)
	c.AddShift(16, 16, 17, 32)
	c.one(0x4E181C00, starts+3, 16)  // mov v.d[1], x16
	c.emit(0x4F000400 | 4<<5 | four) // movi v.4s, 4
	c.Label("cross fours")
	c.chachaRounds("rounds", 10)
	for i := range 16 {
		c.chachaRepeat(24, i)
		c.rrr(addS, reg(i), reg(i), 24)
	}
	// The words of a block come together, four at a time.
	for r := reg(0); r < 16; r += 4 {
		c.rrr(trnS, 24, r, r+1)
		c.rrr(trnS2, 25, r, r+1)
		c.rrr(trnS, 26, r+2, r+3)
		c.rrr(trnS2, 27, r+2, r+3)
		c.rrr(trnD, r, 24, 26)
		c.rrr(trnD, r+1, 25, 27)
		c.rrr(trnD2, r+2, 24, 26)
		c.rrr(trnD2, r+3, 25, 27)
	}
	c.Mov(16, 0)
	for b := range reg(4) {
		c.one(load4, 24, 16)
		for i := range reg(4) {
			c.rrr(eorV, 24+i, 24+i, 4*i+b)
		}
		c.one(put4, 24, 0)
	}
	c.rrr(addS, counts, counts, four)
	c.Subi(1, 1, 256)
	c.Cmpi(1, 256)
	c.Bcond(ge, "cross fours")
	c.Pin()
	c.Label("crossed fours")
}

// Draw takes the key at x0 and the number of the first block in x2, and leaves
// the numbers at x3.
func (c *compiler) Draw() {
	c.chachaStarts(0, 2)
	c.rrr(eorV, starts+3, starts+3, starts+3)
	c.chachaRounds("rounds to draw", 4)
	for i := 4; i < 12; i++ {
		c.chachaRepeat(24, i)
		c.rrr(addS, reg(i), reg(i), 24)
	}
	for r := reg(0); r < 16; r += 4 {
		c.one(put4, r, 3)
	}
	c.Pin()
}
