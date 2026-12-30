package x86

import (
	"encoding/binary"
	"math"
	"math/bits"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/ir"
	"github.com/saru-lang/saru/pkg/native"
)

func word(n uint64) string { return string(binary.LittleEndian.AppendUint64(nil, n)) }

func (c *compiler) Adjust(n int) {
	if n != 0 {
		c.with(wide, add, in(rsp), n)
	}
}

func (c *compiler) Keep(rs []reg, slot int, back bool) {
	for i, r := range rs {
		if back {
			c.Ldr(r, sp, slot+i)
		} else {
			c.Str(r, sp, slot+i)
		}
	}
}

func (c *compiler) StackLow(to string) {
	c.op(wide, cmp, rsp, at(r15, 8*native.HeapStack))
	c.Bcond(native.Lo, to)
}

func (c *compiler) Literal(d reg, n uint64) bool {
	if n == 0 {
		c.vex(xorPS, home(d), home(d), in(home(d)))
	} else {
		c.vex(loadD, home(d), nothing, text(c.Data(word(n)), 0))
	}
	return true
}

// operand gives the place where v is, which may be its slot. It is t if v has
// none.
func (c *compiler) operand(v *ir.Value, t hw) arg {
	if n, ok := c.Slot(v); ok {
		return at(rsp, 8*n)
	}
	return in(c.word(v, t))
}

// word gives the register with v, which is t if it has none.
func (c *compiler) word(v *ir.Value, t hw) hw {
	return home(c.In(v, reg(slices.Index(homes[:], t))))
}

// float gives the register with the float v, which may be the n-th for that
// purpose, and number the place where it is.
//
// A constant is always read from the program: what computes with floats does not
// count as a use of its register, which may hold something else by then.
func (c *compiler) float(v *ir.Value, n int) hw {
	if v.Op == ir.Const {
		c.Make(v, floats+reg(n))
		return home(floats + reg(n))
	}
	return home(c.In(v, floats+reg(n)))
}

func (c *compiler) number(v *ir.Value, n int) arg {
	if v.Op == ir.Const && v.Imm != 0 {
		return text(c.Data(word(uint64(v.Imm))), 0)
	}
	if s, ok := c.Slot(v); ok && v.Op != ir.Const {
		return at(rsp, 8*s)
	}
	return in(c.float(v, n))
}

// out runs with the register for the result of v.
func (c *compiler) out(v *ir.Value, run func(d hw)) {
	c.Out(v, func(d reg) { run(home(d)) })
}

// size says whether v is computed on 64 bits. Otherwise the upper half becomes
// 0.
func size(v *ir.Value) flags {
	if v.Size == 4 {
		return 0
	}
	return wide
}

// Compare sets the flags for v and returns the condition for its truth. No
// comparison of floats is true if one of the two is NaN, for which the carry is
// set. So they are compared the other way round, as larger ones.
func (c *compiler) Compare(v *ir.Value) cond {
	x, y := v.Args[0], v.Args[1%len(v.Args)]
	if c.carried(v) {
		return native.Lo
	}
	switch v.Op {
	case ir.FNaN:
		n := c.float(x, 0)
		c.vex(testD, n, nothing, in(n))
		return native.Vs
	case ir.FLt, ir.FLe:
		c.vex(testD, c.float(y, 1), nothing, c.number(x, 0))
		if v.Op == ir.FLt {
			return native.Hi
		}
		return native.Hs
	case ir.In:
		// The bit goes to the top, where it makes a number negative, and
		// nothing is left of it if the place is not below 64.
		n, set := c.word(x, r11), c.word(y, rcx)
		c.vex(shlX, rcx, n, in(set))
		c.with(wide, cmp, in(n), 64)
		c.op(wide, sbb, r11, in(r11))
		c.op(wide, 0x85, r11, in(rcx))
		return native.Mi
	}
	conditions := map[ir.Op]cond{ir.Eq: native.Eq, ir.Ne: native.Ne, ir.Lt: native.Lt, ir.Le: native.Le, ir.Ult: native.Lo, ir.Ule: native.Ls}
	if c.Constant(v, 0) {
		x, y = y, x
		conditions = map[ir.Op]cond{ir.Eq: native.Eq, ir.Ne: native.Ne, ir.Lt: native.Gt, ir.Le: native.Ge, ir.Ult: native.Hi, ir.Ule: native.Hs}
	}
	if c.Constant(v, 0) || c.Constant(v, 1) {
		if y.Imm == 0 {
			c.test(c.operand(x, r11))
		} else {
			c.with(wide, cmp, c.operand(x, r11), int(y.Imm))
		}
	} else if p := c.operand(x, r11); p.reg == nothing {
		c.op(wide, 0x39, c.word(y, rcx), p)
	} else {
		c.op(wide, cmp, p.reg, c.operand(y, rcx))
	}
	return conditions[v.Op]
}

// carried says that the flags still tell the carry that v asks for.
func (c *compiler) carried(v *ir.Value) bool {
	return v.Carries && c.last != nil && c.ends == len(c.code)
}

// truth leaves in d whether a condition holds.
func (c *compiler) truth(d hw, k cond) {
	c.op(low, 0x0F90|uint32(codes[k]), 0, in(d))
	c.op(low, 0x0FB6, d, in(d))
}

func (c *compiler) Value(v *ir.Value) {
	told := c.flags
	if v.Op != ir.Over {
		c.flags = nil
	}
	switch v.Op {
	case ir.Machine:
		c.machine(v)
	case ir.AddWith, ir.SubWith:
		carry := v.Args[2]
		c.out(v, func(d hw) {
			if !v.GoesOn(carry) || carry.Args[0] != told {
				c.op(wide, 0x0FBA, 4, c.operand(carry, r11), 0) // bt, which makes the bit the carry
			}
			op := uint32(adc)
			if v.Op == ir.SubWith {
				op = sbb
			}
			x := c.operand(v.Args[0], r11)
			if c.Constant(v, 1) {
				c.move(d, x)
				c.with(wide, op, in(d), int(v.Args[1].Imm))
			} else if y := c.operand(v.Args[1], rcx); op == sbb && y.is(d) && !x.is(d) {
				c.move(r11, x)
				c.op(wide, sbb, r11, y)
				c.move(d, in(r11))
			} else if op == sbb {
				c.move(d, x)
				c.op(wide, sbb, d, y)
			} else {
				c.join(wide, adc, d, x, y)
			}
			c.flags = v
		})
	case ir.Over:
		if c.flags != v.Args[0] {
			panic("a carry is lost")
		}
		c.out(v, func(d hw) { c.truth(d, native.Lo) })
	case ir.Add, ir.Sub, ir.And, ir.Or, ir.Xor, ir.Mul:
		c.out(v, func(d hw) { c.sum(v, d) })
	case ir.High:
		c.out(v, func(d hw) {
			x, y := c.operand(v.Args[0], r11), c.operand(v.Args[1], rcx)
			if y.is(rdx) {
				x, y = y, x
			}
			c.move(rdx, x)
			c.vex(mulX, d, r11, y)
		})
	case ir.Div, ir.Mod, ir.Udiv, ir.Umod:
		c.out(v, func(d hw) { c.divide(v, d) })
	case ir.Shl, ir.Shr, ir.Asr:
		c.out(v, func(d hw) {
			x, y := v.Args[0], v.Args[1]
			if y.Op == ir.Const {
				c.move(d, c.operand(x, d))
				c.op(wide, 0xC1, map[ir.Op]hw{ir.Shl: 4, ir.Shr: 5, ir.Asr: 7}[v.Op], in(d), byte(y.Imm))
				return
			}
			c.vex(map[ir.Op]vop{ir.Shl: shlX, ir.Shr: shrX, ir.Asr: sarX}[v.Op], d, c.word(y, rcx), c.operand(x, r11))
		})
	case ir.Neg:
		c.out(v, func(d hw) {
			c.move(d, c.operand(v.Args[0], d))
			c.op(wide, 0xF7, 3, in(d))
		})
	case ir.Repunit:
		c.out(v, func(d hw) {
			n := c.word(v.Args[0], r11)
			c.op(wide, 0x8D, rcx, text(c.Data(native.Repunits), 0))
			c.move(d, indexed(rcx, n, 3, 0))
		})
	case ir.Low:
		c.out(v, func(d hw) { c.op(wide|pF3, 0x0FBC, d, c.operand(v.Args[0], d)) }) // tzcnt
	case ir.Clear:
		c.out(v, func(d hw) { c.op(wide|pF3, 0x0FBD, d, c.operand(v.Args[0], d)) }) // lzcnt
	case ir.Ones:
		c.out(v, func(d hw) { c.op(wide|pF3, 0x0FB8, d, c.operand(v.Args[0], d)) }) // popcnt
	case ir.Flip:
		// The masks come from memory, since r11 is d if the result goes to the frame.
		c.out(v, func(d hw) {
			c.move(d, c.operand(v.Args[0], d))
			c.swap(wide, d)
			for _, half := range []struct {
				by   byte
				mask uint64
			}{{4, 0x0F0F0F0F0F0F0F0F}, {2, 0x3333333333333333}, {1, 0x5555555555555555}} {
				mask := text(c.Data(word(half.mask)), 0)
				c.op(wide, 0x8B, rcx, in(d))
				c.op(wide, 0xC1, 5, in(rcx), half.by)
				c.op(wide, and, rcx, mask)
				c.op(wide, and, d, mask)
				c.op(wide, 0xC1, 4, in(d), half.by)
				c.op(wide, or, d, in(rcx))
			}
		})
	case ir.AddShl:
		c.out(v, func(d hw) {
			if v.Imm <= 3 {
				c.op(size(v), 0x8D, d, indexed(c.word(v.Args[0], r11), c.word(v.Args[1], rcx), int(v.Imm), 0))
				return
			}
			c.move(rcx, c.operand(v.Args[1], rcx))
			c.op(wide, 0xC1, 4, in(rcx), byte(v.Imm))
			c.join(size(v), add, d, c.operand(v.Args[0], d), in(rcx))
		})
	case ir.MulAdd:
		c.out(v, func(d hw) {
			x, y := c.operand(v.Args[0], r11), c.operand(v.Args[1], rcx)
			t := d
			// A constant that is added comes to r11, where d may be too.
			if r, ok := c.Place(v.Args[2]); ok && home(r) == d || d == r11 {
				t = rcx
			}
			c.join(size(v), 0x0FAF, t, x, y)
			c.join(size(v), add, d, in(t), c.operand(v.Args[2], r11))
		})
	case ir.AddUlt:
		c.out(v, func(d hw) {
			if !c.carried(v) {
				c.op(wide, cmp, c.word(v.Args[1], r11), c.operand(v.Args[2], rcx))
			}
			c.move(d, c.operand(v.Args[0], d))
			c.op(wide, 0x83, 2, in(d), 0) // adc
		})
	case ir.MulSub:
		c.out(v, func(d hw) {
			c.join(size(v), 0x0FAF, rcx, c.operand(v.Args[0], r11), c.operand(v.Args[1], rcx))
			c.move(d, c.operand(v.Args[2], d))
			c.op(size(v), sub, d, in(rcx))
		})
	case ir.Ror:
		c.out(v, func(d hw) { c.turn(d, c.operand(v.Args[0], d), v) })
	case ir.Rev:
		c.out(v, func(d hw) {
			c.move(d, c.operand(v.Args[0], d))
			f := flags(0)
			if v.Size == 8 {
				f = wide
			}
			c.swap(f, d)
			if v.Size == 2 {
				c.op(0, 0xC1, 5, in(d), 16)
			}
		})
	case ir.XorRor:
		c.out(v, func(d hw) {
			x := c.operand(v.Args[0], r11)
			t := d
			if x.is(d) {
				t = rcx
			}
			c.turn(t, c.operand(v.Args[1], rcx), v)
			w := flags(0) // as arm64 does, which drops the upper half of both
			if v.Size == 8 {
				w = wide
			}
			if t == d {
				c.op(w, xor, d, x)
			} else {
				c.op(w, xor, d, in(t))
			}
		})
	case ir.Without:
		c.out(v, func(d hw) { c.vex(andNot, d, c.word(v.Args[1], rcx), c.operand(v.Args[0], r11)) })
	case ir.Eq, ir.Ne, ir.Lt, ir.Le, ir.Ult, ir.Ule, ir.In, ir.FLt, ir.FLe, ir.FNaN:
		c.out(v, func(d hw) { c.truth(d, c.Compare(v)) })
	case ir.Select:
		c.Out(v, func(d reg) {
			if d.Float() {
				c.pick(v, home(d))
			} else {
				c.either(v, home(d))
			}
		})
	case ir.Load:
		c.Out(v, func(d reg) {
			from := c.address(v, 0, r11, rcx)
			switch {
			case d.Float():
				c.vex(loadD, home(d), nothing, from)
			case v.Size == 8:
				c.move(home(d), from)
			case v.Size == 4:
				c.op(0, 0x8B, home(d), from)
			default:
				c.op(0, map[int]uint32{1: 0x0FB6, 2: 0x0FB7}[v.Size], home(d), from)
			}
		})
	case ir.Store:
		c.put(v)
	case ir.FAdd, ir.FSub, ir.FMul, ir.FDiv:
		op := map[ir.Op]vop{ir.FAdd: addSD, ir.FSub: subSD, ir.FMul: mulSD, ir.FDiv: divSD}[v.Op]
		c.out(v, func(d hw) { c.vex(op, d, c.float(v.Args[0], 0), c.number(v.Args[1], 1)) })
	case ir.FSqrt:
		c.out(v, func(d hw) { x := c.float(v.Args[0], 0); c.vex(rootSD, d, x, in(x)) })
	case ir.FFloor, ir.FCeil:
		c.out(v, func(d hw) { x := c.float(v.Args[0], 0); c.vex(roundSD, d, x, in(x), toward(v.Op)) })
	case ir.FNeg:
		c.out(v, func(d hw) { c.vex(xorPD, d, c.float(v.Args[0], 0), text(c.Data(signBits), 0)) })
	case ir.FAbs:
		c.out(v, func(d hw) { c.vex(andPD, d, c.float(v.Args[0], 0), text(c.Data(otherBits), 0)) })
	case ir.FMA:
		c.out(v, func(d hw) {
			x, y, z := c.number(v.Args[0], 0), c.number(v.Args[1], 1), c.number(v.Args[2], 2)
			c.fuse(0, d, x, y, z)
		})
	case ir.FOf:
		c.out(v, func(d hw) {
			c.vex(xorPS, d, d, in(d)) // so that it waits for nothing
			c.vex(ofInt, d, d, c.operand(v.Args[0], r11))
		})
	case ir.Trunc:
		c.out(v, func(d hw) { c.trunc(v, d) })
	case ir.Plain:
		c.out(v, func(d hw) {
			odd, done := c.Unique("odd"), c.Unique("plain")
			x := c.float(v.Args[0], 0)
			if x != d {
				c.vex(moveD, d, nothing, in(x))
			}
			c.vex(testD, d, nothing, in(d))
			c.Bcond(native.Vs, odd)
			c.After(func() {
				c.Label(odd)
				c.vex(loadD, d, nothing, text(c.Data(word(ir.NaN)), 0))
				c.B(done)
			})
			c.Label(done)
		})
	case ir.Copy:
		if native.Small(v) {
			c.copySmall(c.word(v.Args[0], r11), c.word(v.Args[1], rcx), int(v.Args[2].Imm))
			break
		}
		c.Pass(v, func() {
			// One to sixteen bytes go at once, if there is room for as many.
			slow, done := c.Unique("slow"), c.Unique("copied")
			c.op(wide, 0x8D, r11, at(rdx, -1))
			c.with(wide, cmp, in(r11), 16)
			c.Bcond(native.Hs, slow)
			c.with(wide, cmp, in(r10), 16)
			c.Bcond(native.Lo, slow)
			c.op(0, 0x8B, r11, in(rsi))
			c.with(0, and, in(r11), 4095)
			c.with(0, cmp, in(r11), 4080)
			c.Bcond(native.Hi, slow)
			c.vex(loadV, 0, nothing, at(rsi, 0))
			c.vex(storeV, 0, nothing, at(rdi, 0))
			c.After(func() {
				c.Label(slow)
				c.Bl("copy")
				c.B(done)
			})
			c.Label(done)
		})
	case ir.Same:
		c.sameSmall(v)
	case ir.Scan, ir.Map, ir.Fill, ir.Fold, ir.Weave, ir.Decimal, ir.Mask:
		c.Pass(v, func() { c.wide(v) })
	default:
		panic("no instruction for " + v.String())
	}
}

const (
	down byte = 9 // ways to round, without a word about it
	up   byte = 10
)

func toward(op ir.Op) byte {
	if op == ir.FFloor {
		return down
	}
	return up
}

var (
	signBits  = strings.Repeat(word(1<<63), 4)
	otherBits = strings.Repeat(word(1<<63-1), 4)
)

// join computes d = x op y, for an op whose operands may be exchanged.
func (c *compiler) join(w flags, op uint32, d hw, x, y arg) {
	if y.is(d) {
		x, y = y, x
	}
	c.move(d, x)
	c.op(w, op, d, y)
}

// sum computes one of the simple operations on two words.
func (c *compiler) sum(v *ir.Value, d hw) {
	w := size(v)
	op := map[ir.Op]uint32{ir.Add: add, ir.Sub: sub, ir.And: and, ir.Or: or, ir.Xor: xor, ir.Mul: 0x0FAF}[v.Op]
	if c.Constant(v, 1) {
		x, n := c.operand(v.Args[0], d), int(v.Args[1].Imm)
		switch {
		case v.Op == ir.Mul && n == int(int8(n)):
			c.op(w, 0x6B, d, x, byte(n))
		case v.Op == ir.Mul:
			c.op(w, 0x69, d, x, small(n)...)
		case v.Op == ir.And && n == 255:
			c.op(low, 0x0FB6, d, x)
		case v.Op == ir.And && n == 65535:
			c.op(0, 0x0FB7, d, x)
		case v.Op == ir.And && n == 1<<32-1:
			c.op(0, 0x8B, d, x)
		case !v.Carries && (v.Op == ir.Add || v.Op == ir.Sub && n != math.MinInt32) && x.reg != nothing && !x.is(d):
			if v.Op == ir.Sub {
				n = -n
			}
			c.op(w, 0x8D, d, at(x.reg, n))
		default:
			if v.Op == ir.And && n >= 0 {
				w = 0
			}
			c.move(d, x)
			c.with(w, op, in(d), n)
		}
		c.flags = v
		return
	}
	x, y := c.operand(v.Args[0], r11), c.operand(v.Args[1], rcx)
	if v.Carries && (v.Op == ir.Add || v.Op == ir.Sub) {
		if v.Op == ir.Sub && y.is(d) && !x.is(d) {
			c.move(r11, x)
			c.op(w, sub, r11, y)
			c.move(d, in(r11))
		} else {
			c.join(w, op, d, x, y)
		}
		c.last, c.ends, c.flags = v, len(c.code), v
		return
	}
	switch {
	case v.Op == ir.Sub && y.is(d) && !x.is(d):
		c.op(w, 0xF7, 3, in(d)) // neg
		c.op(w, add, d, x)
	case v.Op == ir.Sub:
		c.move(d, x)
		c.op(w, sub, d, y)
	case v.Op == ir.Add && x.reg != nothing && y.reg != nothing && !x.is(d) && !y.is(d):
		c.op(w, 0x8D, d, indexed(x.reg, y.reg, 0, 0))
	default:
		c.join(w, op, d, x, y)
	}
}

// divide takes the short way if both numbers fit in 32 bits, which older
// processors do several times as fast.
func (c *compiler) divide(v *ir.Value, d hw) {
	long, done := c.Unique("long"), c.Unique("divided")
	y := c.operand(v.Args[1], rcx)
	if y.is(rax) || y.is(rdx) {
		c.move(rcx, y)
		y = in(rcx)
	}
	c.move(rax, c.operand(v.Args[0], rax))
	c.move(r11, in(rax))
	c.op(wide, or, r11, y)
	c.op(wide, 0xC1, 5, in(r11), 32)
	c.op(0, xor, rdx, in(rdx))
	c.test(in(r11))
	c.Bcond(native.Ne, long)
	c.op(0, 0xF7, 6, y)
	c.After(func() {
		c.Label(long)
		c.op(wide, 0xF7, 6, y)
		c.B(done)
	})
	c.Label(done)
	if v.Op == ir.Div || v.Op == ir.Udiv {
		c.move(d, in(rax))
	} else {
		c.move(d, in(rdx))
	}
}

// turn moves the bits of x to the right, and those that fall out come back at
// the top.
func (c *compiler) turn(d hw, x arg, v *ir.Value) {
	op := rorX
	if v.Size == 8 {
		op |= vW
	}
	c.vex(op, d, nothing, x, byte(v.Imm))
}

// swap turns the order of the bytes of a register around.
func (c *asm) swap(f flags, d hw) {
	rex := byte(0x40) | byte(d)>>3
	if f&wide != 0 {
		rex |= 8
	}
	if rex != 0x40 {
		c.bytes(rex)
	}
	c.bytes(0x0F, 0xC8|byte(d)&7)
}

// address gives where a Load or Store goes. Its first argument is at from.
func (c *compiler) address(v *ir.Value, from int, one, two hw) arg {
	base := c.word(v.Args[from], one)
	if len(v.Args) == from+1 {
		return at(base, int(v.Imm))
	}
	return indexed(base, c.word(v.Args[from+1], two), v.Shift, int(v.Imm))
}

func (c *compiler) put(v *ir.Value) {
	to := c.address(v, 1, r11, rcx)
	if c.Constant(v, 0) {
		n := int(v.Args[0].Imm)
		switch v.Size {
		case 1:
			c.op(0, 0xC6, 0, to, byte(n))
		case 2:
			c.op(p66, 0xC7, 0, to, byte(n), byte(n>>8))
		case 4:
			c.op(0, 0xC7, 0, to, small(n)...)
		default:
			c.op(wide, 0xC7, 0, to, small(n)...)
		}
		return
	}
	if v.Size == 8 && c.InFloats(v.Args[0]) {
		c.vex(storeD, c.float(v.Args[0], 0), nothing, to)
		return
	}
	if r, ok := c.Place(v.Args[0]); (!ok || r.Float()) && to.index == rcx {
		// There is a register for two of the three.
		c.op(wide, 0x8D, r11, to)
		to = at(r11, 0)
	}
	x := c.word(v.Args[0], rcx)
	switch v.Size {
	case 1:
		c.op(low, 0x88, x, to)
	case 2:
		c.op(p66, 0x89, x, to)
	case 4:
		c.op(0, 0x89, x, to)
	default:
		c.op(wide, 0x89, x, to)
	}
}

// asked sets the flags for what a Select asks.
func (c *compiler) asked(t *ir.Value) cond {
	if c.Fused(t) {
		return c.Compare(t)
	}
	c.test(c.operand(t, r11))
	return native.Ne
}

func (c *compiler) either(v *ir.Value, d hw) {
	k := codes[c.asked(v.Args[0])]
	x, y := v.Args[1], v.Args[2]
	if _, placed := c.Place(x); !placed && x.Op == ir.Const {
		// The constant goes where the result does, and the other one over it.
		x, y, k = y, x, k^1
	}
	over := c.operand(x, rcx)
	other := r11
	if _, placed := c.Place(y); !placed && !over.is(d) {
		other = d
	}
	c.choose(d, over, c.operand(y, other), k)
}

// pick chooses between floats, with a mask where cmov would have the flags.
func (c *compiler) pick(v *ir.Value, d hw) {
	const mask = 13
	if t := v.Args[0]; c.Fused(t) && (t.Op == ir.FLt || t.Op == ir.FLe) {
		how := byte(17) // less, and false for NaN
		if t.Op == ir.FLe {
			how = 18
		}
		c.vex(cmpSD, mask, c.float(t.Args[0], 0), c.number(t.Args[1], 1), how)
	} else {
		k := c.asked(t)
		c.truth(r11, k)
		c.op(wide, 0xF7, 3, in(r11))
		c.vex(loadX, mask, nothing, in(r11))
	}
	c.vex(pickPD, d, c.float(v.Args[2], 2), c.number(v.Args[1], 1), mask<<4)
}

// fuse computes d = x*y + z, rounded once, on floats or on whole registers of
// them. The instruction takes one of the three from the place of its result,
// and one may be in memory.
func (c *compiler) fuse(all vop, d hw, x, y, z arg) {
	bring := func(d hw, m arg) arg {
		switch {
		case m.reg == nothing && all != 0:
			c.vex(loadV|v256, d, nothing, m)
		case m.reg == nothing:
			c.vex(loadD, d, nothing, m)
		case m.reg != d:
			c.vex(moveD|all&v256, d, nothing, m)
		}
		return in(d)
	}
	if x.reg == nothing || y.is(d) {
		x, y = y, x
	}
	if z.is(d) {
		if x.reg == nothing {
			x = bring(13, x)
		}
		c.vex(fma231^all, d, x.reg, y)
		return
	}
	if x.is(d) && y.reg != nothing || z.reg != nothing {
		bring(d, x)
	} else {
		if y.reg == nothing {
			y = bring(15, y) // which is free, as z is in memory; a 0.0 in x may be in one of the others
		}
		bring(d, x)
	}
	if y.reg == nothing {
		c.vex(fma132^all, d, z.reg, y)
	} else {
		c.vex(fma213^all, d, y.reg, z)
	}
}

func (c *compiler) trunc(v *ir.Value, d hw) {
	odd, small, done := c.Unique("odd"), c.Unique("small"), c.Unique("whole")
	x := c.float(v.Args[0], 0)
	c.vex(toInt, d, nothing, in(x))
	// What does not fit gives the smallest number of all.
	c.with(wide, cmp, in(d), 1)
	c.jump(0, odd) // the difference overflows
	c.After(func() {
		c.Label(odd)
		c.vex(xorPS, 15, 15, in(15))
		c.vex(testD, x, nothing, in(15))
		c.Bcond(native.Vc, small)
		c.load(d, 0)
		c.B(done)
		c.Label(small)
		c.Bcond(native.Lo, done)
		c.load(d, math.MaxInt64)
		c.B(done)
	})
	c.Label(done)
}

// half gives the largest power of two that is not more than n.
func half(n int) int { return 1 << (bits.Len(uint(n)) - 1) }

// copySmall copies up to sixteen bytes, some of them twice if that takes fewer
// steps. Both ends are read before one is written.
func (c *compiler) copySmall(to, from hw, n int) {
	type step struct{ at, size int }
	var steps []step
	switch {
	case n == 0:
	case n == 3:
		steps = []step{{0, 2}, {2, 1}}
	default:
		size := half(n)
		if steps = []step{{0, size}}; size < n {
			steps = append(steps, step{n - size, size})
		}
	}
	for i, s := range steps {
		c.vex(map[int]vop{1: every1, 2: every2, 4: load4, 8: loadQ, 16: loadV}[s.size], hw(13+i), nothing, at(from, s.at))
	}
	for i, s := range steps {
		x, m := hw(13+i), at(to, s.at)
		switch s.size {
		case 1:
			c.vex(take1, x, nothing, m, 0)
		case 2:
			c.vex(take2, x, nothing, m, 0)
		case 4:
			c.vex(storeX&^vW, x, nothing, m)
		case 8:
			c.vex(storeQ, x, nothing, m)
		default:
			c.vex(storeV, x, nothing, m)
		}
	}
}

// sameSmall compares up to sixteen bytes, some of them twice.
func (c *compiler) sameSmall(v *ir.Value) {
	n := int(v.Args[2].Imm)
	c.out(v, func(d hw) {
		if n == 0 {
			c.load(d, 1)
			return
		}
		p, q := c.word(v.Args[0], r11), c.word(v.Args[1], rcx)
		for i, r := range []hw{p, q} {
			x := hw(13 + i)
			size := half(n)
			c.vex(map[int]vop{1: every1, 2: every2, 4: load4, 8: loadQ, 16: loadV}[size], x, nothing, at(r, 0))
			if rest := at(r, n-size); size < n {
				switch size {
				case 2:
					c.vex(put2, x, x, rest, 1)
				case 4:
					c.vex(put4, x, x, rest, 1)
				case 8:
					c.vex(put8, x, x, rest, 1)
				}
			}
		}
		c.vex(xorV, 13, 13, in(14))
		c.vex(testV, 13, nothing, in(13))
		c.truth(d, native.Eq)
	})
}
