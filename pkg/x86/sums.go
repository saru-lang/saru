package x86

import "github.com/saru-lang/saru/pkg/native"

// FoldSum takes the place of the sum at rdi, its polynomial in rdx, the data at r10
// and in r9 how many times 64 bytes there are, at least one. The one for ARM64
// is the same.
func (c *compiler) FoldSum() {
	const (
		product = v66 | t0F3A | 0x44 // of a word of each of two registers
		right   = 3                  // the operation of shift8 that moves bytes
		far     = 8
		near    = 9
		mask    = 10
		t       = 11
		u       = 12
	)
	row := func(n int) arg { return at(r11, 16*n) }
	c.bytes(0xC5, 0xF8, 0x77) // vzeroupper
	c.with(wide, and, in(rdx), 8)
	c.op(wide, 0xC1, 4, in(rdx), 4)
	c.op(wide, 0x8D, r11, text(c.Data(native.Foldings()), 0))
	c.op(wide, 0x01, rdx, in(r11))
	c.vex(loadV, far, nothing, row(0))
	c.vex(loadV, near, nothing, row(1))
	c.vex(loadV, mask, nothing, row(6))
	for i := range hw(4) {
		c.vex(loadV, i, nothing, at(r10, 16*int(i)))
	}
	c.vex(load4, t, nothing, at(rdi, 0))
	c.vex(xorV, 0, 0, in(t))
	moved := func(x, by hw) {
		c.vex(product, t, x, in(by), 0x00)
		c.vex(product, u, x, in(by), 0x11)
		c.vex(xorV, t, t, in(u))
	}
	c.Label("fold")
	c.with(wide, add, in(r10), 64)
	c.with(wide, sub, in(r9), 1)
	c.Bcond(native.Eq, "folded far")
	for i := range hw(4) {
		moved(i, far)
		c.vex(xorV, i, t, at(r10, 16*int(i)))
	}
	c.B("fold")
	c.Label("folded far")
	for i := range hw(3) {
		moved(i, near)
		c.vex(xorV, i+1, i+1, in(t))
	}
	c.vex(product, t, 3, row(2), 0x00)
	c.vex(shift8, right, 3, in(3), 8)
	c.vex(xorV, 3, 3, in(t))
	c.vex(andV, t, 3, in(mask))
	c.vex(product, t, t, row(3), 0x00)
	c.vex(shift8, right, 3, in(3), 4)
	c.vex(xorV, 3, 3, in(t))
	c.vex(andV, t, 3, in(mask))
	c.vex(product, t, t, row(5), 0x00)
	c.vex(andV, t, t, in(mask))
	c.vex(product, t, t, row(4), 0x00)
	c.vex(xorV, 3, 3, in(t))
	c.vex(take8&^vW, 3, nothing, at(rdi, 0), 1)
}

// Turn24 is never called: these processors have no instructions for SHA-3, and
// Skills does not look for them.
func (c *compiler) Turn24() { c.bytes(0x0F, 0x0B) }
