package x86

import (
	"encoding/binary"

	"github.com/saru-lang/saru/pkg/native"
)

// chacha makes a block of the state in each lane of 4 bytes, 4 or 8 at once.
// The first words are in registers 0 to 3, and so on, but the third four are on
// the stack while the rounds run, as two registers must be free. Behind them on
// the stack is the number of the first of these blocks.
type chacha struct {
	*compiler
	wide   vop
	data   string
	starts [16]arg
}

const (
	chachaRoom   = 144
	chachaCount  = 128
	chachaTurn8  = 0
	chachaTurn16 = 32
	chachaSteps  = 64
	chachaWords  = 96
)

func (c *compiler) chacha(wide vop, key, nonce hw) chacha {
	b := []byte(native.ChaChaTurn8 + native.ChaChaTurn8 + native.ChaChaTurn16 + native.ChaChaTurn16)
	for i := range uint32(8) {
		b = binary.LittleEndian.AppendUint32(b, i)
	}
	for _, n := range native.ChaChaWords {
		b = binary.LittleEndian.AppendUint32(b, n)
	}
	x := chacha{compiler: c, wide: wide, data: c.Data(string(b))}
	for i := range 4 {
		x.starts[i] = text(x.data, chachaWords+4*i)
		x.starts[4+i] = at(key, 4*i)
		x.starts[8+i] = at(key, 16+4*i)
		if i > 0 && nonce != nothing {
			x.starts[12+i] = at(nonce, 4*i-4)
		}
	}
	x.starts[12] = at(rsp, chachaCount)
	return x
}

func (x chacha) lanes() int { return 4 << (x.wide / v256) }

func (x chacha) third(i int) arg { return at(rsp, 32*(i-8)) }

// begin leaves in d what word i begins with.
func (x chacha) begin(d hw, i int) {
	if x.starts[i] == (arg{}) {
		x.vex(xorV, d, d, in(d))
		return
	}
	x.vex(every4|x.wide, d, nothing, x.starts[i])
	if i == 12 {
		x.vex(add4|x.wide, d, d, text(x.data, chachaSteps))
	}
}

// rounds makes twice as many rounds.
func (x chacha) rounds(name string, doubles int) {
	const third, spare = 12, 13
	home := func(i int) hw { // but for 8 to 11
		if i > 11 {
			i -= 4
		}
		return hw(i)
	}
	for i := range 16 {
		if i/4 == 2 {
			x.begin(third, i)
			x.vex(storeV|x.wide, third, nothing, x.third(i))
		} else {
			x.begin(home(i), i)
		}
	}
	x.load(rcx, uint64(doubles))
	x.Label(name)
	for by := range 2 {
		for i := range 4 {
			a, b, d := home(i), home(4+(i+by)%4), home(12+(i+3*by)%4)
			slot := x.third(8 + (i+2*by)%4)
			turn := func(n byte) {
				x.vex(shift4|x.wide, 6, spare, in(b), n)
				x.vex(shift4|x.wide, 2, b, in(b), 32-n)
				x.vex(orV|x.wide, b, b, in(spare))
			}
			x.vex(add4|x.wide, a, a, in(b))
			x.vex(xorV|x.wide, d, d, in(a))
			x.vex(lookup|x.wide, d, d, text(x.data, chachaTurn16))
			x.vex(add4|x.wide, third, d, slot)
			x.vex(xorV|x.wide, b, b, in(third))
			turn(12)
			x.vex(add4|x.wide, a, a, in(b))
			x.vex(xorV|x.wide, d, d, in(a))
			x.vex(lookup|x.wide, d, d, text(x.data, chachaTurn8))
			x.vex(add4|x.wide, third, third, in(d))
			x.vex(storeV|x.wide, third, nothing, slot)
			x.vex(xorV|x.wide, b, b, in(third))
			turn(7)
		}
	}
	x.with(0, sub, in(rcx), 1)
	x.Bcond(native.Ne, name)
}

// cross changes the bytes at rdi with the blocks.
func (x chacha) cross() {
	const t, u, w = 12, 13, 14
	for _, row := range []int{0, 1, 3, 2} {
		r := hw(row * 4)
		switch row {
		case 2:
			r = 0
			for i := range 4 {
				x.vex(loadV|x.wide, hw(i), nothing, x.third(8+i))
			}
		case 3:
			r = 8
		}
		for i := range hw(4) {
			x.begin(t, 4*row+int(i))
			x.vex(add4|x.wide, r+i, r+i, in(t))
		}
		// The four words of a block come together.
		x.vex(low4|x.wide, t, r, in(r+1))
		x.vex(high4|x.wide, u, r, in(r+1))
		x.vex(low4|x.wide, w, r+2, in(r+3))
		x.vex(high4|x.wide, r+3, r+2, in(r+3))
		x.vex(low8|x.wide, r, t, in(w))
		x.vex(high8|x.wide, r+1, t, in(w))
		x.vex(low8|x.wide, r+2, u, in(r+3))
		x.vex(high8|x.wide, r+3, u, in(r+3))
		for i := range 4 {
			from := at(rdi, 64*i+16*row)
			if x.wide != 0 {
				x.vex(upper, r+hw(i), nothing, in(t), 1)
				behind := at(rdi, 64*(4+i)+16*row)
				x.vex(xorV, t, t, behind)
				x.vex(storeV, t, nothing, behind)
			}
			x.vex(xorV, r+hw(i), r+hw(i), from)
			x.vex(storeV, r+hw(i), nothing, from)
		}
	}
}

// CrossFours takes the bytes to change at rdi and their count in rsi, the key at
// rdx, the number of the first block in r8 and the nonce at r9.
func (c *compiler) CrossFours() {
	c.with(wide, sub, in(rsp), chachaRoom)
	for _, v := range []vop{v256, 0} {
		x := c.chacha(v, rdx, r9)
		name := []string{"cross four", "cross eight at once"}[v/v256]
		size := 64 * x.lanes()
		c.Label(name)
		c.with(wide, cmp, in(rsi), size)
		c.Bcond(native.Lt, name+" done")
		c.op(0, 0x89, r8, at(rsp, chachaCount))
		x.rounds(name+" rounds", 10)
		x.cross()
		c.with(wide, add, in(rdi), size)
		c.with(wide, sub, in(rsi), size)
		c.with(0, add, in(r8), x.lanes())
		c.B(name)
		c.Label(name + " done")
	}
	c.with(wide, add, in(rsp), chachaRoom)
	c.bytes(0xC5, 0xF8, 0x77) // vzeroupper
}

// Draw takes the key at rdi and the number of the first block in rdx, and leaves
// the numbers at r10.
func (c *compiler) Draw() {
	c.with(wide, sub, in(rsp), chachaRoom)
	c.op(0, 0x89, rdx, at(rsp, chachaCount))
	x := c.chacha(0, rdi, nothing)
	x.rounds("rounds to draw", 4)
	for i := range 16 {
		r := hw(i)
		switch i / 4 {
		case 1:
			x.begin(12, i)
			x.vex(add4, r, r, in(12))
		case 2:
			x.begin(12, i)
			x.vex(add4, 12, 12, x.third(i))
			r = 12
		case 3:
			r -= 4
		}
		x.vex(storeV, r, nothing, at(r10, 16*i))
	}
	c.with(wide, add, in(rsp), chachaRoom)
}
