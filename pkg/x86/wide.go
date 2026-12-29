package x86

import (
	"fmt"
	"math/bits"
	"strings"

	"github.com/saru-lang/saru/pkg/ir"
	"github.com/saru-lang/saru/pkg/native"
)

// The registers for vectors belong to the code in this file, from one
// instruction of a program to the next: 0 to 10 for what a Lane computes, and
// the others for sums. A constant is an operand in the program.

const (
	// below is how much of the stack a loop writes to without taking it.
	below = 64
	block = 32
)

// both gives sixteen bytes for each half of a register, as lookups want them.
func both(s string) string { return s + s }

func same(n int) string { return native.Ramp(n, 0, block) }

var (
	columns  = both("\x01\x02\x04\x08\x10\x20\x40\x80" + native.Ramp(255, 0, 8)) // no bit for what is not below 128
	falling  = native.Ramp(64, -1, 64) + native.Ramp(0, 0, block)
	leading  = native.Ramp(255, 0, block) + native.Ramp(0, 0, block)
	pairs    = strings.Repeat("\x01\x00", block/2)
	tens     = strings.Repeat("\x0a\x01", 8)
	hundreds = strings.Repeat("\x64\x00\x01\x00", 4)
	myriads  = strings.Repeat("\x10\x27\x00\x00\x00\x00\x00\x00", 2)
	bitsIn   = both("\x00\x01\x01\x02\x01\x02\x02\x03\x01\x02\x02\x03\x02\x03\x03\x04")
	oneNaN   = strings.Repeat(word(ir.NaN), 4)

	// What turns the halves of a number into floats, and what that adds to them.
	lowHalf  = strings.Repeat(word(0x4330000000000000), 4)
	highHalf = strings.Repeat(word(0x4530000080000000), 4)
	twoTo52  = strings.Repeat(word(0x4330000000000000), 4)
	bothOf   = strings.Repeat(word(0x4530000080100000), 4)
)

// lane computes on 32 bytes at once.
type lane struct {
	*compiler
	v      *ir.Value
	params []hw
	loads  []hw
	round  hw          // the numbers of the rounds, if they matter
	base   []hw        // the registers with the addresses
	next   hw          // the first that is free for what is computed on the way
	at     hw          // how many rounds are done
	size   vop         // v256, or 0 to compute on one element
	near   map[int]arg // what one instruction reads from memory by itself
}

func (c *compiler) data(s string) arg { return text(c.Data(s), 0) }

// prepare puts all that stays the same in registers.
func (c *compiler) prepare(v *ir.Value) *lane {
	n := 1 + int(v.Imm)
	l := &lane{compiler: c, v: v, at: home(reg(n + v.Size)), size: v256}
	for i := range v.Size {
		l.base = append(l.base, home(reg(n+i)))
	}
	every := every1
	switch {
	case v.Op != ir.Map && v.Op != ir.Weave:
	case v.Shift == 3:
		every = every8
	case v.Shift == 2:
		every = every4
	}
	for i := n + v.Size; i < len(v.Args); i++ {
		x := c.arg(reg(i))
		if x.reg != nothing {
			c.vex(loadX, l.next, nothing, x)
			x = in(l.next)
		}
		c.vex(every|v256, l.next, nothing, x)
		l.params = append(l.params, l.next)
		l.next++
	}
	for range l.base {
		l.loads = append(l.loads, l.next)
		l.next++
	}
	return l
}

// run gives the register with the result of x, or a constant. Those from t on
// are free, as is the one behind all that a Lane may need.
const behind hw = 11

func (l *lane) run(x *ir.Lane, t hw) arg {
	switch x.Op {
	case ir.Load:
		return in(l.loads[x.N])
	case ir.Param:
		return in(l.params[x.N])
	case ir.Const:
		return l.data(same(x.N))
	}
	op := func(o vop, d, n hw, m arg) { l.vex(o|v256, d, n, m) }
	if x.Op == ir.Xor && x.Y.Op == ir.Const && x.Y.N == 255 {
		if x.X.Op == ir.Ult {
			return l.run(&ir.Lane{Op: ir.Ule, X: x.X.Y, Y: x.X.X}, t)
		}
		op(xorV, t, l.sure(l.run(x.X, t), t), l.data(same(255)))
		return in(t)
	}
	p := l.sure(l.run(x.X, t), t)
	if x.Op == ir.In {
		l.vex(shift2|v256, 2, behind, in(p), 4)
		op(andV, behind, behind, l.data(same(15)))
		op(loadV, t+1, nothing, l.data(both(x.Table)))
		op(lookup, t, t+1, in(p)) // which gives 0 for what is not below 128
		op(loadV, t+1, nothing, l.data(columns))
		op(lookup, behind, t+1, in(behind))
		op(andV, t, t, in(behind))
		op(sameB, t, t, in(behind))
		return in(t)
	}
	q := l.run(x.Y, t+1)
	switch x.Op {
	case ir.Select:
		r := l.sure(l.run(x.Z, t+2), t+2)
		l.vex(pickB|v256, t, r, q, byte(p)<<4)
	case ir.Ule:
		op(minB, behind, p, q)
		op(sameB, t, behind, in(p))
	case ir.Ult:
		// Not q <= p.
		op(minB, behind, p, q)
		op(sameB, t, behind, q)
		op(xorV, t, t, l.data(same(255)))
	default:
		op(map[ir.Op]vop{ir.Add: addB, ir.Sub: subB, ir.And: andV, ir.Or: orV, ir.Xor: xorV, ir.Eq: sameB}[x.Op], t, p, q)
	}
	return in(t)
}

// sure gives a register with x, which is t if x is a constant.
func (l *lane) sure(x arg, t hw) hw {
	if x.reg == nothing {
		l.vex(loadV|v256, t, nothing, x)
		return t
	}
	return x.reg
}

// full reads 32 bytes at each address and so many behind it.
func (l *lane) full(behind int) {
	for i, b := range l.base {
		l.vex(loadV|v256, l.loads[i], nothing, indexed(b, l.at, 0, behind))
	}
}

// part reads as many bytes at each address as rcx says, which are at most 32,
// and others around them. All that are wanted have to exist: it never reads from a
// page that none of them is on.
func (l *lane) part() {
	for i, b := range l.base {
		cross, done := l.Unique("cross"), l.Unique("done")
		l.crossing(indexed(b, l.at, 0, 0), cross)
		l.vex(loadV|v256, l.loads[i], nothing, indexed(b, l.at, 0, 0))
		l.After(func() {
			// Read the bytes that end with the last one, and move them.
			l.Label(cross)
			l.op(wide, 0x8D, r11, indexed(b, l.at, 0, 0))
			l.vex(loadV|v256, l.loads[i], nothing, indexed(r11, rcx, 0, -block))
			l.vex(storeV|v256, l.loads[i], nothing, at(rsp, -below))
			l.move(r11, in(rsp))
			l.op(wide, sub, r11, in(rcx))
			l.vex(loadV|v256, l.loads[i], nothing, at(r11, block-below))
			l.B(done)
		})
		l.Label(done)
	}
}

// crossing jumps if 32 bytes at an address are on two pages.
func (c *compiler) crossing(from arg, to string) {
	c.op(0, 0x8D, r11, from)
	c.with(0, and, in(r11), 4095)
	c.with(0, cmp, in(r11), 4096-block)
	c.Bcond(native.Hi, to)
}

// within makes rcx smaller if fewer bytes than that are left on the page of one of
// the addresses. It changes r11.
func (l *lane) within() {
	for _, b := range l.base {
		l.op(wide, 0x8D, r11, indexed(b, l.at, 0, 0))
		l.op(wide, 0xF7, 2, in(r11)) // not
		l.with(0, and, in(r11), 4095)
		l.with(0, add, in(r11), 1)
		l.least(rcx, r11)
	}
}

// least leaves in d the smaller of two numbers without a sign.
func (c *compiler) least(d, x hw) {
	c.op(wide, cmp, d, in(x))
	c.op(wide, 0x0F47, d, in(x)) // cmova
}

func (c *compiler) wide(v *ir.Value) {
	switch v.Op {
	case ir.Scan:
		c.scan(v)
	case ir.Map:
		if v.Shift > 0 {
			c.words(v)
		} else {
			c.mapping(v)
		}
	case ir.Weave:
		c.words(v)
	case ir.Fill:
		c.fill(v)
	case ir.Fold:
		c.fold(v)
	case ir.Decimal:
		c.decimal()
	case ir.Mask:
		c.mask(v)
	}
}

// guess goes on with small numbers in x by a jump for each. What follows a scan
// often waits for how far it got, as where the next one begins. The processor
// foresees a jump and does not wait.
func (c *compiler) guess(x hw, done string) {
	const most = 8
	names := make([]string, most)
	for i := range names {
		names[i] = c.Unique("guess")
		c.with(wide, cmp, in(x), i)
		c.Bcond(native.Eq, names[i])
	}
	c.After(func() {
		for i, name := range names {
			c.Label(name)
			c.load(x, uint64(i))
			c.B(done)
		}
	})
}

func (c *compiler) scan(v *ir.Value) {
	l := c.prepare(v)
	// look leaves a bit for each byte in rcx, set where the search ends.
	body, not := v.Lane, true
	if body.Op == ir.Xor && body.Y.Op == ir.Const && body.Y.N == 255 {
		body, not = body.X, false
	}
	look := func() {
		c.vex(signs|v256, rcx, nothing, in(l.sure(l.run(body, l.next), l.next)))
		if not {
			c.with(0, xor, in(rcx), -1)
		} else {
			c.op(0, 0x85, rcx, in(rcx))
		}
	}
	first := func(d hw) { c.op(pF3, 0x0FBC, d, in(rcx)) } // tzcnt
	again, tail, found, end, done := c.Unique("scan"), c.Unique("tail"), c.Unique("found"), c.Unique("end"), c.Unique("done")
	if v.Shift == ir.Guarded {
		// Nobody has said that there is something to read at all addresses.
		c.load(l.at, 0)
		c.Label(again)
		c.op(wide, cmp, l.at, in(rdi))
		c.Bcond(native.Ge, end)
		for _, b := range l.base {
			c.crossing(indexed(b, l.at, 0, 0), end)
		}
		l.full(0)
		look()
		c.Bcond(native.Ne, found)
		c.with(wide, add, in(l.at), block)
		c.B(again)
		c.Label(found)
		first(rcx)
		c.op(wide, add, l.at, in(rcx))
		c.Label(end)
		// It gets no further than it was to go, which is nowhere if that is
		// below 0.
		c.load(rcx, 0)
		c.test(in(rdi))
		c.op(wide, 0x0F48, rdi, in(rcx)) // cmovs
		c.op(wide, cmp, rdi, in(l.at))
		c.op(wide, 0x0F47, rdi, in(l.at)) // cmova
		return
	}
	const kept = 12
	short, none, near, more, page := c.Unique("short"), c.Unique("none"), c.Unique("near"), c.Unique("more"), c.Unique("page")
	// Unless all are there, only the first byte at each address is for sure.
	begin := func(there bool) {
		for i, b := range l.base {
			if !there {
				c.crossing(at(b, 0), near+" start")
			}
			c.vex(loadV|v256, l.loads[i], nothing, at(b, 0))
		}
	}
	c.with(wide, cmp, in(rdi), block)
	c.Bcond(native.Lt, short)
	begin(v.Shift == ir.Covered)
	look()
	c.Bcond(native.Eq, more)
	first(rdi)
	c.guess(rdi, done)
	c.After(func() {
		// With fewer rounds than that, their number is as if it were the place
		// of a byte that ends the search.
		c.Label(short)
		c.test(in(rdi))
		c.Bcond(native.Le, none)
		begin(false)
		look()
		c.op(0, 0x0FAB, rdi, in(rcx)) // bts
		first(rdi)
		c.guess(rdi, done)
		c.B(done)
		c.Label(none)
		c.load(rdi, 0)
		c.B(done)

		covered := v.Shift == ir.Covered
		c.Label(more)
		c.load(l.at, block)
		var others []hw
		limit := rdi
		if covered {
			l.farther(body, not, look, first, found, tail, done)
		} else {
			// The first address is a multiple of 32 in each round, so nothing that is read
			// there is on two pages.
			others = l.base[1:]
			c.move(rcx, in(l.base[0]))
			c.with(0, and, in(rcx), block-1)
			c.op(wide, sub, l.at, in(rcx))
			// limit has the round where one of the others comes to its next page.
			c.Label(page)
			if len(others) > 0 {
				limit = home(reg(1 + len(l.base) + 1))
				c.move(limit, in(rdi))
				for _, b := range others {
					c.op(wide, 0x8D, r11, indexed(b, l.at, 0, 0))
					c.with(0, and, in(r11), 4095)
					c.op(wide, 0xF7, 3, in(r11)) // neg
					c.op(wide, 0x8D, r11, indexed(r11, l.at, 0, 4096))
					c.op(wide, cmp, limit, in(r11))
					c.op(wide, 0x0F4F, limit, in(r11)) // cmovg
				}
			}
			c.Label(again)
			c.op(wide, 0x8D, r11, at(l.at, block))
			c.op(wide, cmp, r11, in(limit))
			c.Bcond(native.Gt, tail)
			l.full(0)
			look()
			c.Bcond(native.Ne, found)
			c.with(wide, add, in(l.at), block)
			c.B(again)
		}
		c.Label(tail)
		if limit != rdi {
			c.op(wide, cmp, limit, in(rdi))
			c.Bcond(native.Lt, near)
		}
		c.op(wide, cmp, l.at, in(rdi))
		c.Bcond(native.Ge, done)
		if covered {
			c.op(wide, 0x8D, l.at, at(rdi, -block))
		}
		for _, b := range others {
			c.crossing(indexed(b, l.at, 0, 0), near)
		}
		l.full(0)
		look()
		c.Bcond(native.Eq, done)
		c.Label(found)
		first(rcx)
		c.op(wide, add, rcx, in(l.at))
		c.least(rdi, rcx)
		c.B(done)
		// Where something would be on two pages, a step ends with the first.
		c.Label(near + " start")
		c.load(l.at, 0)
		c.Label(near)
		c.op(wide, 0x8D, r11, indexed(l.base[0], l.at, 0, 0))
		c.with(0, and, in(r11), block-1)
		c.load(rcx, block)
		c.op(wide, sub, rcx, in(r11))
		c.move(r11, in(rdi))
		c.op(wide, sub, r11, in(l.at))
		c.least(rcx, r11)
		l.within()
		l.part()
		c.vex(load4, kept, nothing, in(rcx))
		look()
		first(rcx)
		c.vex(storeX&^vW, kept, nothing, in(r11))
		c.op(0, cmp, rcx, in(r11))
		c.Bcond(native.Lo, found+" near")
		c.op(wide, add, l.at, in(r11))
		c.op(wide, cmp, l.at, in(rdi))
		c.Bcond(native.Ge, done)
		c.op(wide, 0x8D, r11, indexed(l.base[0], l.at, 0, 0))
		c.with(0, and, in(r11), block-1)
		c.Bcond(native.Ne, near)
		if covered {
			c.B(near) // with less than 32 rounds in all
		} else {
			c.B(page)
		}
		c.Label(found + " near")
		c.op(wide, 0x8D, rdi, indexed(l.at, rcx, 0, 0))
		c.B(done)
	})
	c.Label(done)
}

// farther goes on with a search that found nothing in 32 rounds, and knows that all bytes
// are there. It does so from where it is, and the last step reads some for the second time.
// When it gets to done, rdi has the round where the search ends.
func (l *lane) farther(body *ir.Lane, not bool, look func(), first func(hw), found, tail, done string) {
	c, step, behind := l.compiler, l.Unique("step"), l.Unique("behind")
	const kept, long = 12, 16 * block      // rounds, after which it is worth it to do more
	last := home(reg(1 + len(l.base) + 1)) // the last round that a step can begin with
	c.op(wide, 0x8D, last, at(rdi, -block))
	c.load(rcx, long-block)
	c.op(wide, cmp, last, in(rcx))
	c.op(wide, 0x0F4F, last, in(rcx)) // cmovg
	c.op(wide, cmp, l.at, in(last))
	c.Bcond(native.Gt, behind)
	c.Loop(6+body.Nodes(), false)
	c.Label(step)
	l.full(0)
	look()
	c.Bcond(native.Ne, found)
	c.with(wide, add, in(l.at), block)
	c.op(wide, cmp, l.at, in(last))
	c.Bcond(native.Le, step)
	c.Label(behind)
	c.op(wide, 0x8D, r11, at(l.at, block))
	c.op(wide, cmp, r11, in(rdi))
	c.Bcond(native.Gt, tail)
	// From here on it reads from one line of the cache at a time.
	c.move(rcx, in(l.base[0]))
	c.with(0, and, in(rcx), block-1)
	c.op(wide, sub, l.at, in(rcx))
	if body.Far() {
		// Four steps are taken at once.
		rest := c.Unique("rest")
		blocks := c.Unique("blocks")
		c.Label(blocks)
		c.op(wide, 0x8D, r11, at(l.at, 4*block))
		c.op(wide, cmp, r11, in(rdi))
		c.Bcond(native.Gt, rest)
		for i := range 4 {
			l.full(i * block)
			r := l.run(body, l.next)
			switch {
			case i == 0:
				c.vex(loadV|v256, kept, nothing, r)
			case not:
				c.vex(andV|v256, kept, kept, r)
			default:
				c.vex(orV|v256, kept, kept, r)
			}
		}
		c.with(wide, add, in(l.at), 4*block)
		c.vex(signs|v256, rcx, nothing, in(kept))
		if not {
			c.with(0, xor, in(rcx), -1)
		} else {
			c.op(0, 0x85, rcx, in(rcx))
		}
		c.Bcond(native.Eq, blocks)
		// Which of the four it is nobody can guess, so all are looked at again, and
		// the first place comes last.
		back := c.Unique("back")
		c.op(wide, 0x8D, r11, at(l.at, -4*block))
		c.Label(back)
		c.with(wide, sub, in(l.at), block)
		l.full(0)
		look()
		first(rcx)
		c.op(wide, 0x8D, rcx, indexed(rcx, l.at, 0, 0))
		c.op(wide, 0x0F43, rdi, in(rcx)) // cmovae, if there was any
		c.op(wide, cmp, l.at, in(r11))
		c.Bcond(native.Ne, back)
		c.B(done)
		c.Label(rest)
	}
	c.op(wide, 0x8D, last, at(rdi, -block))
	c.op(wide, cmp, l.at, in(last))
	c.Bcond(native.Le, step)
	c.B(tail)
}

// mask leaves in rdi one bit for each of 64 rounds, or for as many as are left.
// What is read lies on the page of the first byte at each address, or behind
// rounds of which none is true. Those that come behind others are said to be true.
func (c *compiler) mask(v *ir.Value) {
	const kept, count = 12, 13
	l := c.prepare(v)
	few, next, rest, end, done := c.Unique("few"), c.Unique("next"), c.Unique("rest"), c.Unique("end"), c.Unique("done")
	look := func(d hw) {
		c.vex(signs|v256, d, nothing, in(l.sure(l.run(v.Lane, l.next), l.next)))
	}
	c.with(wide, cmp, in(rdi), 2*block)
	c.Bcond(native.Lt, few)
	for _, b := range l.base {
		if v.Shift == ir.Covered {
			break
		}
		c.op(0, 0x8B, r11, in(b))
		c.with(0, and, in(r11), 4095)
		c.with(0, cmp, in(r11), 4096-2*block)
		c.Bcond(native.Hi, few)
	}
	c.load(l.at, 0)
	l.full(0)
	look(rcx)
	l.full(block)
	look(rdi)
	c.op(wide, 0xC1, 4, in(rdi), block)
	c.op(wide, or, rdi, in(rcx))
	c.After(func() {
		c.Label(few)
		c.load(rcx, 2*block)
		c.op(wide, cmp, rdi, in(rcx))
		c.op(wide, 0x0F4F, rdi, in(rcx)) // cmovg
		c.load(l.at, 0)
		c.vex(xorV, kept, kept, in(kept))
		c.Label(next)
		c.move(rcx, in(rdi))
		c.op(wide, sub, rcx, in(l.at))
		c.Bcond(native.Le, end)
		c.load(r11, block)
		c.least(rcx, r11)
		l.within()
		l.part()
		c.vex(load4, count, nothing, in(rcx))
		look(rcx)
		c.vex(storeX&^vW, count, nothing, in(r11))
		c.vex(cutX, rcx, r11, in(rcx))
		c.vex(shlX, rcx, l.at, in(rcx))
		c.op(wide, add, l.at, in(r11))
		c.vex(storeX, kept, nothing, in(r11))
		c.op(wide, or, rcx, in(r11))
		c.vex(loadX, kept, nothing, in(rcx))
		c.test(in(rcx))
		c.Bcond(native.Eq, next)
		for _, b := range l.base {
			c.op(wide, 0x8D, r11, indexed(b, l.at, 0, 0))
			c.with(0, and, in(r11), 4095)
			c.Bcond(native.Eq, rest)
		}
		c.B(next)
		c.Label(rest)
		c.op(wide, cmp, l.at, in(rdi))
		c.Bcond(native.Ge, end)
		c.load(r11, ^uint64(0))
		c.vex(shlX, r11, l.at, in(r11))
		c.op(wide, or, rcx, in(r11))
		c.vex(loadX, kept, nothing, in(rcx))
		c.Label(end)
		c.vex(storeX, kept, nothing, in(rcx))
		c.vex(cutX, rdi, rdi, in(rcx))
		c.B(done)
	})
	c.Label(done)
}

// decimal adds up pairs of digits, pairs of those, and so on. A digit may be any
// byte, and no sum on the way is too large for its place.
func (c *compiler) decimal() {
	cross, done := c.Unique("cross"), c.Unique("done")
	c.op(0, 0x8D, r11, indexed(rsi, rdi, 0, -1))
	c.with(0, and, in(r11), 4095)
	c.with(0, cmp, in(r11), 15)
	c.Bcond(native.Lo, cross)
	c.op(wide, 0x8D, r11, c.data(native.LastOnes))
	c.vex(loadV, 0, nothing, indexed(rsi, rdi, 0, -16))
	c.vex(andV, 0, 0, indexed(r11, rdi, 0, 0))
	c.After(func() {
		c.Label(cross)
		c.op(wide, 0x8D, r11, c.data(native.MovedUp))
		c.vex(loadV, 0, nothing, at(rsi, 0))
		c.vex(lookup, 0, 0, indexed(r11, rdi, 0, 0))
		c.B(done)
	})
	c.Label(done)
	c.vex(pairs1, 0, 0, c.data(tens))
	c.vex(pairs2, 0, 0, c.data(hundreds))
	c.vex(mul4, 1, 0, c.data(myriads))
	c.vex(shift8, 2, 0, in(0), 32)
	c.vex(add8, 0, 0, in(1))
	c.vex(storeX, 0, nothing, in(r11))
	c.vex(take8, 0, nothing, in(rdi), 1)
	c.op(wide, 0x69, r11, in(r11), small(100000000)...)
	c.op(wide, add, rdi, in(r11))
}

// fill writes rdi elements of rdx at rsi and not a byte more: the last block
// overlaps the one before it, which holds the same.
func (c *compiler) fill(v *ir.Value) {
	again, few, done := c.Unique("fill"), c.Unique("few"), c.Unique("filled")
	c.vex(loadX, 0, nothing, in(rdx))
	c.vex(map[int64]vop{1: every1, 2: every2, 4: every4, 8: every8}[v.Imm]|v256, 0, nothing, in(0))
	if v.Imm > 1 {
		c.op(wide, 0xC1, 4, in(rdi), byte(bits.TrailingZeros(uint(v.Imm))))
	}
	c.with(wide, cmp, in(rdi), block)
	c.Bcond(native.Lo, few)
	c.op(wide, 0x8D, r10, indexed(rsi, rdi, 0, -block))
	c.Label(again)
	c.vex(storeV|v256, 0, nothing, at(rsi, 0))
	c.with(wide, add, in(rsi), block)
	c.with(wide, sub, in(rdi), block)
	c.with(wide, cmp, in(rdi), block)
	c.Bcond(native.Hs, again)
	c.vex(storeV|v256, 0, nothing, at(r10, 0))
	c.B(done)
	c.Label(few)
	c.with(wide, cmp, in(rdi), 16)
	c.Bcond(native.Lo, few+" 8")
	c.vex(storeV, 0, nothing, at(rsi, 0))
	c.vex(storeV, 0, nothing, indexed(rsi, rdi, 0, -16))
	c.B(done)
	c.Label(few + " 8")
	c.vex(storeX, 0, nothing, in(r11))
	for _, s := range []struct {
		size int
		w    flags
	}{{8, wide}, {4, 0}, {2, p66}} {
		next := fmt.Sprintf("%s %d", few, s.size/2)
		c.with(wide, cmp, in(rdi), s.size)
		c.Bcond(native.Lo, next)
		c.op(s.w, 0x89, r11, at(rsi, 0))
		c.op(s.w, 0x89, r11, indexed(rsi, rdi, 0, -s.size))
		c.B(done)
		c.Label(next)
	}
	c.test(in(rdi))
	c.Bcond(native.Eq, done)
	c.op(low, 0x88, r11, at(rsi, 0))
	c.Label(done)
}

func (c *compiler) mapping(v *ir.Value) {
	l := c.prepare(v)
	again, tail, end := c.Unique("map"), c.Unique("tail"), c.Unique("end")
	put := func() {
		r := l.sure(l.run(v.Lane, l.next), l.next)
		c.vex(storeV|v256, r, nothing, indexed(rsi, l.at, 0, 0))
	}
	c.load(l.at, 0)
	c.with(wide, cmp, in(rdi), block)
	c.Bcond(native.Lt, tail)
	c.Label(again)
	l.full(0)
	put()
	c.with(wide, add, in(l.at), block)
	c.op(wide, 0x8D, r11, at(l.at, block))
	c.op(wide, cmp, r11, in(rdi))
	c.Bcond(native.Le, again)
	c.Label(tail)
	c.move(rcx, in(rdi))
	c.op(wide, sub, rcx, in(l.at))
	c.Bcond(native.Le, end)
	l.part()
	put()
	c.Label(end)
}

// fold adds up bytes, 64 in a round. If each sum is added up too, a byte counts
// as often as there are sums from its own on, and all that was there before a
// round counts 64 times.
func (c *compiler) fold(v *ir.Value) {
	const plain, weighted, before, spare = 12, 13, 14, 15
	l := c.prepare(v)
	twice := v.Shift == 1
	big, again, small, end := c.Unique("big"), c.Unique("again"), c.Unique("small"), c.Unique("end")
	zeros := c.data(same(0))
	// sum adds the four numbers in x to a register.
	sum := func(to, x hw) {
		c.vex(upper, x, nothing, in(spare), 1)
		c.vex(add8, x, x, in(spare))
		c.vex(storeX, x, nothing, in(r11))
		c.op(wide, add, to, in(r11))
		c.vex(take8, x, nothing, in(r11), 1)
		c.op(wide, add, to, in(r11))
	}
	// widen makes four numbers of eight.
	widen := func(x hw) {
		c.vex(shift8|v256, 2, spare, in(x), 32)
		c.vex(andV|v256, x, x, c.data(strings.Repeat(word(1<<32-1), 4)))
		c.vex(add8|v256, x, x, in(spare))
	}
	c.load(l.at, 0)
	c.with(wide, cmp, in(rdi), 2*block)
	c.Bcond(native.Lt, small)
	c.Label(big)
	// The sums with weights have 32 bits, which is enough for so many rounds.
	c.move(rcx, in(rdi))
	c.op(wide, 0xC1, 5, in(rcx), 6)
	c.load(r11, 16384)
	c.op(wide, cmp, rcx, in(r11))
	c.op(wide, 0x0F47, rcx, in(r11)) // cmova
	c.move(r11, in(rcx))
	c.op(wide, 0xC1, 4, in(r11), 6)
	c.op(wide, sub, rdi, in(r11))
	if twice {
		c.op(wide, 0x0FAF, r11, in(rsi))
		c.op(wide, add, rdx, in(r11))
	}
	for x := hw(plain); x <= before; x++ {
		c.vex(xorV, x, x, in(x))
	}
	c.Label(again)
	if twice {
		c.vex(add8|v256, before, before, in(plain))
	}
	for i := range 2 {
		l.full(block * i)
		r := l.sure(l.run(v.Lane, l.next), l.next)
		if twice {
			c.vex(pairs1|v256, spare, r, text(c.Data(falling), block*i))
			c.vex(pairs2|v256, spare, spare, c.data(pairs))
			c.vex(add4|v256, weighted, weighted, in(spare))
		}
		c.vex(sumB|v256, spare, r, zeros)
		c.vex(add8|v256, plain, plain, in(spare))
	}
	c.with(wide, add, in(l.at), 2*block)
	c.with(wide, sub, in(rcx), 1)
	c.Bcond(native.Ne, again)
	if twice {
		widen(weighted)
		c.vex(shift8|v256, 6, before, in(before), 6) // times 64
		c.vex(add8|v256, weighted, weighted, in(before))
		sum(rdx, weighted)
	}
	sum(rsi, plain)
	c.with(wide, cmp, in(rdi), 2*block)
	c.Bcond(native.Ge, big)
	c.Label(small)
	c.test(in(rdi))
	c.Bcond(native.Le, end)
	c.load(rcx, block)
	c.op(wide, cmp, rdi, in(rcx))
	c.op(wide, 0x0F4C, rcx, in(rdi)) // cmovl
	l.part()
	r := l.sure(l.run(v.Lane, l.next), l.next)
	c.op(wide, 0x8D, r11, text(c.Data(leading), block))
	c.op(wide, sub, r11, in(rcx))
	c.vex(andV|v256, plain, r, at(r11, 0))
	if twice {
		c.op(wide, 0x8D, r11, text(c.Data(falling), 2*block))
		c.op(wide, sub, r11, in(rcx))
		c.vex(pairs1|v256, weighted, plain, at(r11, 0))
		c.vex(pairs2|v256, weighted, weighted, c.data(pairs))
		widen(weighted)
		sum(rdx, weighted)
		c.move(r11, in(rcx))
		c.op(wide, 0x0FAF, r11, in(rsi))
		c.op(wide, add, rdx, in(r11))
	}
	c.vex(sumB|v256, plain, plain, zeros)
	sum(rsi, plain)
	c.op(wide, add, l.at, in(rcx))
	c.op(wide, sub, rdi, in(rcx))
	c.B(small)
	c.Label(end)
	c.move(rdi, in(rsi))
	c.move(rsi, in(rdx))
}
