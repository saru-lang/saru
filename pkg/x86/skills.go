package x86

import (
	"encoding/binary"
	"strings"

	"github.com/saru-lang/saru/pkg/ir"
	"github.com/saru-lang/saru/pkg/native"
)

// Skills asks the processor.
func (c *compiler) Skills(d reg) {
	const aes, products, sha = 25, 1, 29
	c.bytes(0x53) // push rbx
	c.load(rax, 7)
	c.load(rcx, 0)
	c.bytes(0x0F, 0xA2) // cpuid
	c.op(wide, 0xC1, 5, in(rbx), sha)
	c.with(wide, and, in(rbx), ir.SkillSHA256)
	c.op(wide, 0x8D, rsi, indexed(rbx, rbx, 2, 0)) // SkillSHA1, which comes with it
	c.load(rax, 1)
	c.bytes(0x0F, 0xA2)
	c.op(wide, 0x89, rcx, in(rax))
	c.op(wide, 0xC1, 5, in(rax), aes)
	c.op(wide, 0xC1, 5, in(rcx), products)
	c.op(wide, 0x21, rcx, in(rax))
	c.with(wide, and, in(rax), 1)
	c.op(wide, 0x8D, rsi, indexed(rsi, rax, 1, 0)) // SkillAES
	c.bytes(0x5B)                                  // pop rbx
	c.Mov(d, 1)
}

// keys256 are the constants of SHA-256, behind the order in which a register
// has the bytes of its four numbers.
var keys256 = func() string {
	b := []byte{3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8, 15, 14, 13, 12}
	for _, k := range native.Keys256 {
		b = binary.LittleEndian.AppendUint32(b, k)
	}
	return string(b)
}()

// Compress takes the state at rdi, the data from rdx + r8 on and the count of
// blocks in r9. The processor wants the numbers a, b, e, f of the state in one
// register and c, d, g, h in another, each with the first one highest.
func (c *compiler) Compress() {
	const (
		rounds = 0x0F38CB // two of them, with the numbers for them in xmm0
		msg1   = 0x0F38CC
		msg2   = 0x0F38CD
		order4 = v66 | t0F | 0x70   // pshufd
		join   = v66 | t0F3A | 0x0F // palignr
		pick2  = v66 | t0F3A | 0x0E // pblendw
		abef   = 1
		cdgh   = 2
		spare  = 7
	)
	c.with(wide, cmp, in(r9), 1)
	c.Bcond(native.Lt, "compressed")
	c.bytes(0xC5, 0xF8, 0x77) // vzeroupper
	c.op(wide, 0x8D, rdx, indexed(rdx, r8, 0, 0))
	keys := c.Data(keys256)
	c.vex(loadV, 8, nothing, text(keys, 0))
	c.vex(loadV, spare, nothing, at(rdi, 0))
	c.vex(loadV, cdgh, nothing, at(rdi, 16))
	c.vex(order4, spare, nothing, in(spare), 0xB1)
	c.vex(order4, cdgh, nothing, in(cdgh), 0x1B)
	c.vex(join, abef, spare, in(cdgh), 8)
	c.vex(pick2, cdgh, cdgh, in(spare), 0xF0)
	c.Label("compress")
	for m := range hw(4) {
		c.vex(loadV, 3+m, nothing, at(rdx, 16*int(m)))
		c.vex(lookup, 3+m, 3+m, in(8))
	}
	c.vex(moveD, 9, nothing, in(abef))
	c.vex(moveD, 10, nothing, in(cdgh))
	for i := range hw(16) {
		m := func(n hw) hw { return 3 + (i+n)%4 }
		c.vex(add4, 0, m(0), text(keys, 16+16*int(i)))
		c.op(0, rounds, cdgh, in(abef))
		c.vex(order4, 0, nothing, in(0), 0x0E)
		c.op(0, rounds, abef, in(cdgh))
		if i < 12 {
			c.op(0, msg1, m(0), in(m(1)))
			c.vex(join, spare, m(3), in(m(2)), 4)
			c.vex(add4, m(0), m(0), in(spare))
			c.op(0, msg2, m(0), in(m(3)))
		}
	}
	c.vex(add4, abef, abef, in(9))
	c.vex(add4, cdgh, cdgh, in(10))
	c.with(wide, add, in(rdx), 64)
	c.with(wide, sub, in(r9), 1)
	c.Bcond(native.Ne, "compress")
	c.vex(order4, spare, nothing, in(abef), 0x1B)
	c.vex(order4, cdgh, nothing, in(cdgh), 0xB1)
	c.vex(pick2, abef, spare, in(cdgh), 0xF0)
	c.vex(join, cdgh, cdgh, in(spare), 8)
	c.vex(storeV, abef, nothing, at(rdi, 0))
	c.vex(storeV, cdgh, nothing, at(rdi, 16))
	c.Label("compressed")
}

// Compress1 is the same for SHA-1.
func (c *compiler) Compress1() {
	const (
		rounds = 0x0F3ACC // four of them
		next   = 0x0F38C8 // the fifth number, which is added to the message
		msg1   = 0x0F38C9
		msg2   = 0x0F38CA
		order4 = v66 | t0F | 0x70 // pshufd
		abcd   = 1
		e      = 2
	)
	c.with(wide, cmp, in(r9), 1)
	c.Bcond(native.Lt, "compressed 1")
	c.bytes(0xC5, 0xF8, 0x77) // vzeroupper
	c.op(wide, 0x8D, rdx, indexed(rdx, r8, 0, 0))
	keys := c.Data("\x0f\x0e\x0d\x0c\x0b\x0a\x09\x08\x07\x06\x05\x04\x03\x02\x01\x00")
	c.vex(loadV, 8, nothing, text(keys, 0))
	c.vex(order4, abcd, nothing, at(rdi, 0), 0x1B)
	c.vex(xorV, e, e, in(e))
	c.vex(put4, e, e, at(rdi, 16), 3)
	c.Label("compress 1")
	for m := range hw(4) {
		c.vex(loadV, 3+m, nothing, at(rdx, 16*int(m)))
		c.vex(lookup, 3+m, 3+m, in(8))
	}
	c.vex(moveD, 9, nothing, in(abcd))
	c.vex(moveD, 10, nothing, in(e))
	for i := range hw(20) {
		m := func(n hw) hw { return 3 + (i+n)%4 }
		// Two registers have the fifth number by turns.
		now, then := hw(e), hw(7)
		if i%2 == 1 {
			now, then = then, now
		}
		if i == 0 {
			c.vex(add4, now, now, in(m(0)))
		} else {
			c.op(0, next, now, in(m(0)))
		}
		c.vex(moveD, then, nothing, in(abcd))
		c.op(0, rounds, abcd, in(now), byte(i/5))
		if i < 16 {
			c.op(0, msg1, m(0), in(m(1)))
			c.vex(xorV, m(0), m(0), in(m(2)))
			c.op(0, msg2, m(0), in(m(3)))
		}
	}
	c.op(0, next, e, in(10))
	c.vex(add4, abcd, abcd, in(9))
	c.with(wide, add, in(rdx), 64)
	c.with(wide, sub, in(r9), 1)
	c.Bcond(native.Ne, "compress 1")
	c.vex(order4, abcd, nothing, in(abcd), 0x1B)
	c.vex(storeV, abcd, nothing, at(rdi, 0))
	c.vex(take8&^vW, e, nothing, at(rdi, 16), 3)
	c.Label("compressed 1")
}

// Compress512 is never called: few of these processors have instructions for it,
// and Skills does not look for them.
func (c *compiler) Compress512() { c.bytes(0x0F, 0x0B) }

// CrossBlocks takes the blocks to change at rdi, the stretched key at rdx with
// its length in r10, the first number at r8, in the last bytes of its block,
// and the count of blocks in rax.
func (c *compiler) CrossBlocks() {
	const (
		round = v66 | t0F38 | 0xDC // adds a part of the key at its end
		last  = v66 | t0F38 | 0xDD
		start = 8
		key   = 9 // the first part
	)
	swap := func(r hw) { // the four bytes of a register
		if r >= r8 {
			c.bytes(0x41)
		}
		c.bytes(0x0F, 0xC8|byte(r)&7)
	}
	c.bytes(0xC5, 0xF8, 0x77) // vzeroupper
	c.vex(loadV, start, nothing, at(r8, 0))
	c.vex(loadV, key, nothing, at(rdx, 0))
	c.op(0, 0x8B, r9, at(r8, 12))
	swap(r9)
	stream := func(blocks hw) {
		again := "eight more"
		if blocks == 1 {
			again = "one more"
		}
		for i := range blocks {
			c.op(0, 0x8D, rcx, at(r9, int(i)))
			swap(rcx)
			c.vex(put4, i, start, in(rcx), 3)
			c.vex(xorV, i, i, in(key))
		}
		c.with(0, add, in(r9), int(blocks))
		c.load(rcx, 16)
		c.Label(again)
		for i := range blocks {
			c.vex(round, i, i, indexed(rdx, rcx, 0, 0))
		}
		c.with(wide, add, in(rcx), 16)
		c.op(wide, 0x8D, r11, at(rcx, 16))
		c.op(wide, cmp, r11, in(r10))
		c.Bcond(native.Lt, again)
		for i := range blocks {
			c.vex(last, i, i, indexed(rdx, rcx, 0, 0))
		}
	}
	c.Label("cross eight")
	c.with(wide, cmp, in(rax), 8)
	c.Bcond(native.Lt, "cross few")
	stream(8)
	for i := range hw(8) {
		c.vex(xorV, i, i, at(rdi, 16*int(i)))
		c.vex(storeV, i, nothing, at(rdi, 16*int(i)))
	}
	c.with(wide, add, in(rdi), 128)
	c.with(wide, sub, in(rax), 8)
	c.B("cross eight")
	c.Label("cross few")
	c.with(wide, cmp, in(rax), 1)
	c.Bcond(native.Lt, "crossed")
	stream(1)
	c.vex(xorV, 0, 0, at(rdi, 0))
	c.vex(storeV, 0, nothing, at(rdi, 0))
	c.with(wide, add, in(rdi), 16)
	c.with(wide, sub, in(rax), 1)
	c.B("cross few")
	c.Label("crossed")
}

// Substitute changes the four bytes at rdi. The instruction also moves the rows, which
// changes nothing where all columns are the same.
func (c *compiler) Substitute() {
	const last = v66 | t0F38 | 0xDD
	c.vex(every4, 0, nothing, at(rdi, 0))
	c.vex(xorV, 1, 1, in(1))
	c.vex(last, 0, 0, in(1))
	c.vex(storeX&^vW, 0, nothing, at(rdi, 0))
}

// OpenBlocks takes the blocks to decrypt at rdi, the stretched key at rdx with its
// length in r10, and the count of blocks in r8.
func (c *compiler) OpenBlocks() {
	const (
		round = v66 | t0F38 | 0xDE // undoes all, and adds a part of the key whose columns are not mixed
		last  = v66 | t0F38 | 0xDF
		unmix = v66 | t0F38 | 0xDB
		first = 8
	)
	c.bytes(0xC5, 0xF8, 0x77) // vzeroupper
	// The parts of the key lie on the stack in the order of their use, up to r9.
	c.with(wide, sub, in(rsp), 256)
	c.with(wide, sub, in(r10), 16)
	c.vex(loadV, first, nothing, indexed(rdx, r10, 0, 0))
	c.op(wide, 0x8D, r9, at(rsp, 0))
	c.Label("unmix key")
	c.with(wide, sub, in(r10), 16)
	c.vex(loadV, 0, nothing, indexed(rdx, r10, 0, 0))
	c.Bcond(native.Eq, "key unmixed")
	c.vex(unmix, 0, nothing, in(0))
	c.vex(storeV, 0, nothing, at(r9, 0))
	c.with(wide, add, in(r9), 16)
	c.B("unmix key")
	c.Label("key unmixed")
	c.vex(storeV, 0, nothing, at(r9, 0))
	open := func(blocks hw) {
		again := "open eight more"
		if blocks == 1 {
			again = "open one more"
		}
		for i := range blocks {
			c.vex(xorV, i, first, at(rdi, 16*int(i)))
		}
		c.op(wide, 0x8D, rcx, at(rsp, 0))
		c.Label(again)
		c.vex(loadV, 9, nothing, at(rcx, 0))
		for i := range blocks {
			c.vex(round, i, i, in(9))
		}
		c.with(wide, add, in(rcx), 16)
		c.op(wide, cmp, rcx, in(r9))
		c.Bcond(native.Ne, again)
		c.vex(loadV, 9, nothing, at(r9, 0))
		for i := range blocks {
			c.vex(last, i, i, in(9))
			c.vex(storeV, i, nothing, at(rdi, 16*int(i)))
		}
		c.with(wide, add, in(rdi), 16*int(blocks))
		c.with(wide, sub, in(r8), int(blocks))
	}
	c.Label("open eight")
	c.with(wide, cmp, in(r8), 8)
	c.Bcond(native.Lt, "open few")
	open(8)
	c.B("open eight")
	c.Label("open few")
	c.with(wide, cmp, in(r8), 1)
	c.Bcond(native.Lt, "opened")
	open(1)
	c.B("open few")
	c.Label("opened")
	c.with(wide, add, in(rsp), 256)
}

// AddUp takes the sum at rdi and the key at rdx, each as two numbers with the
// higher one first, the data at r8 and the count of blocks in rax. The one for
// ARM64 explains what happens.
func (c *compiler) AddUp() {
	const (
		product = v66 | t0F3A | 0x44 // of a word of each of two registers
		right4  = v66 | t0F | 0x71   // of each two bytes, with 2 for the operation
		exwords = v66 | t0F | 0x70   // vpshufd
		left    = 7                  // operations of shift8 that move bytes
		right   = 3
		sum     = 0
		key     = 8
		swapped = 9
		poly    = 10
		low4    = 11
		up      = 12
		down    = 13
	)
	tables := c.Data(turning)
	// turn turns the bits of each byte around.
	turn := func(r hw) {
		c.vex(right4, 2, 14, in(r), 4)
		c.vex(andV, 14, 14, in(low4))
		c.vex(andV, r, r, in(low4))
		c.vex(lookup, r, up, in(r))
		c.vex(lookup, 14, down, in(14))
		c.vex(orV, r, r, in(14))
	}
	words := func(r hw) { c.vex(lookup, r, r, text(tables, 48)) }
	c.bytes(0xC5, 0xF8, 0x77) // vzeroupper
	c.vex(loadV, low4, nothing, text(tables, 0))
	c.vex(loadV, up, nothing, text(tables, 16))
	c.vex(loadV, down, nothing, text(tables, 32))
	c.vex(loadV, poly, nothing, text(tables, 64))
	c.vex(loadV, sum, nothing, at(rdi, 0))
	c.vex(loadV, key, nothing, at(rdx, 0))
	for _, r := range []hw{sum, key} {
		words(r)
		turn(r)
	}
	c.vex(exwords, swapped, nothing, in(key), 0x4E)
	// reduce leaves in d what the product in v1 (lower), v2 and v3 (middle) makes.
	reduce := func(d hw) {
		c.vex(shift8, left, 4, in(3), 8)
		c.vex(shift8, right, 5, in(3), 8)
		c.vex(xorV, 1, 1, in(4))
		c.vex(xorV, 2, 2, in(5))
		c.vex(product, 6, 2, in(poly), 0x01)
		c.vex(shift8, left, 4, in(6), 8)
		c.vex(shift8, right, 5, in(6), 8)
		c.vex(xorV, 1, 1, in(4))
		c.vex(xorV, 2, 2, in(5))
		c.vex(product, 6, 2, in(poly), 0x00)
		c.vex(xorV, d, 1, in(6))
	}
	c.with(wide, cmp, in(rax), 16)
	c.Bcond(native.Lt, "add one")
	// The first eight powers of the key lie on the stack, and behind each the same with
	// its words exchanged.
	c.with(wide, sub, in(rsp), 256)
	c.vex(storeV, key, nothing, at(rsp, 0))
	c.vex(storeV, swapped, nothing, at(rsp, 16))
	c.vex(loadV, 7, nothing, at(rsp, 0))
	for i := 1; i < 8; i++ {
		c.vex(product, 1, 7, in(key), 0x00)
		c.vex(product, 2, 7, in(key), 0x11)
		c.vex(product, 3, 7, in(swapped), 0x00)
		c.vex(product, 4, 7, in(swapped), 0x11)
		c.vex(xorV, 3, 3, in(4))
		reduce(7)
		c.vex(storeV, 7, nothing, at(rsp, 32*i))
		c.vex(exwords, 4, nothing, in(7), 0x4E)
		c.vex(storeV, 4, nothing, at(rsp, 32*i+16))
	}
	c.Label("add eight")
	for power := 0; power < 256; power += 32 {
		i := 7 - power/32
		c.vex(loadV, 7, nothing, at(r8, 16*i))
		turn(7)
		if i == 0 {
			c.vex(xorV, 7, 7, in(sum)) // which comes last, so that the others do not wait
		}
		if i == 7 {
			c.vex(product, 1, 7, at(rsp, power), 0x00)
			c.vex(product, 2, 7, at(rsp, power), 0x11)
			c.vex(product, 3, 7, at(rsp, power+16), 0x00)
		} else {
			c.vex(product, 4, 7, at(rsp, power), 0x00)
			c.vex(product, 5, 7, at(rsp, power), 0x11)
			c.vex(product, 6, 7, at(rsp, power+16), 0x00)
			c.vex(xorV, 1, 1, in(4))
			c.vex(xorV, 2, 2, in(5))
			c.vex(xorV, 3, 3, in(6))
		}
		c.vex(product, 4, 7, at(rsp, power+16), 0x11)
		c.vex(xorV, 3, 3, in(4))
	}
	reduce(sum)
	c.with(wide, add, in(r8), 128)
	c.with(wide, sub, in(rax), 8)
	c.with(wide, cmp, in(rax), 8)
	c.Bcond(native.Ge, "add eight")
	c.with(wide, add, in(rsp), 256)
	c.Label("add one")
	c.with(wide, cmp, in(rax), 1)
	c.Bcond(native.Lt, "added up")
	c.vex(loadV, 7, nothing, at(r8, 0))
	c.with(wide, add, in(r8), 16)
	turn(7)
	c.vex(xorV, 7, 7, in(sum))
	c.vex(product, 1, 7, in(key), 0x00)
	c.vex(product, 2, 7, in(key), 0x11)
	c.vex(product, 3, 7, in(swapped), 0x00)
	c.vex(product, 4, 7, in(swapped), 0x11)
	c.vex(xorV, 3, 3, in(4))
	reduce(sum)
	c.with(wide, sub, in(rax), 1)
	c.B("add one")
	c.Label("added up")
	turn(sum)
	words(sum)
	c.vex(storeV, sum, nothing, at(rdi, 0))
}

// turning has the lower half of each byte, that half and the upper one with
// their bits turned around and in the other place, the order of bytes that
// turns two words around, and the number 0x87.
var turning = func() string {
	var b []byte
	nibble := func(i int) int { return i&1<<3 | i&2<<1 | i&4>>1 | i&8>>3 }
	for range 16 {
		b = append(b, 15)
	}
	for i := range 16 {
		b = append(b, byte(nibble(i)<<4))
	}
	for i := range 16 {
		b = append(b, byte(nibble(i)))
	}
	for i := range 16 {
		b = append(b, byte(i^7))
	}
	return string(b) + "\x87" + strings.Repeat("\x00", 15)
}()
