package arm64

import (
	"math/bits"

	"github.com/saru-lang/saru/pkg/ir"
	"github.com/saru-lang/saru/pkg/native"
)

func (c *compiler) Adjust(n int) {
	switch {
	case n < 0 && -n > 4095:
		c.emit(0xD1400000 | uint32(-n>>12)<<10 | 31<<5 | 31)
		c.Adjust(-(-n & 4095))
	case n > 4095:
		c.emit(0x91400000 | uint32(n>>12)<<10 | 31<<5 | 31)
		c.Adjust(n & 4095)
	case n < 0:
		c.Subi(sp, sp, -n)
	case n > 0:
		c.Addi(sp, sp, n)
	}
}

// Keep takes two registers at a time where it can.
func (c *compiler) Keep(rs []reg, slot int, back bool) {
	pair, single := uint32(0xA9000000), c.Str
	if back {
		pair, single = 0xA9400000, c.Ldr
	}
	for i := 0; i < len(rs); i += 2 {
		if i+1 < len(rs) && slot+i < 64 {
			c.emit(pair | uint32(slot+i)<<15 | field(rs[i+1])<<10 | 31<<5 | field(rs[i]))
			continue
		}
		for k, r := range rs[i:min(i+2, len(rs))] {
			single(r, sp, slot+i+k)
		}
	}
}

func (c *compiler) StackLow(to string) {
	c.Ldr(16, 28, native.HeapStack)
	c.Addi(17, sp, 0)
	c.Cmp(17, 16)
	c.Bcond(lo, to)
}

// float gives the vector register that holds v, which may be the n-th for that
// purpose.
func (c *compiler) float(v *ir.Value, n reg) reg {
	if v.Op == ir.Const && v.Imm == 0 { // which In takes for the register zr
		if r, ok := c.Place(v); ok && r >= vector {
			return r - vector
		}
		c.Make(v, native.Scratch+n)
		return native.Scratch + n - vector
	}
	return c.In(v, native.Scratch+n) - vector
}

// Literal loads a float in one step, if there is one for its bits.
func (c *compiler) Literal(r reg, bits uint64) bool {
	if bits == 0 {
		c.emit(0x2F00E400 | uint32(r-vector)) // movi d, #0
		return true
	}
	// A sign, an exponent from -3 to 4 and four more bits.
	exponent, rest := bits>>52&0x7FF, bits&(1<<52-1)
	if exponent < 1020 || exponent > 1027 || rest&(1<<48-1) != 0 {
		return false
	}
	imm := bits>>63<<7 | ((exponent-1020)^4)<<4 | rest>>48
	c.emit(0x1E601000 | uint32(imm)<<13 | uint32(r-vector))
	return true
}

func (c *compiler) Compare(v *ir.Value) cond {
	if v.TakesFloats() {
		n := c.float(v.Args[0], 0)
		m := n // a number is equal to itself, but NaN is not
		if v.Op != ir.FNaN {
			m = c.float(v.Args[1], 1)
		}
		c.emit(0x1E602000 | uint32(m)<<16 | uint32(n)<<5) // fcmp
		return map[ir.Op]cond{ir.FLt: mi, ir.FLe: ls, ir.FNaN: vs}[v.Op]
	}
	x, y := v.Args[0], v.Args[1]
	if k, ok := c.carried(v); ok {
		return k
	}
	if v.Op == ir.In {
		// The bit goes to the top, where it makes a number negative.
		n := c.In(x, 16)
		if n == zr {
			c.Load(16, 0)
			n = 16
		}
		c.Lsl(15, c.In(y, 17), n)
		c.Cmpi(n, 64)
		c.emit(0xFA400800 | uint32(lo)<<12 | 15<<5) // ccmp x15, #0, #0, lo
		return lt
	}
	if c.Constant(v, 1) {
		if n := c.In(x, 16); n == zr {
			c.Load(16, 0)
			c.cmpNum(16, int(y.Imm))
		} else {
			c.cmpNum(n, int(y.Imm))
		}
	} else {
		c.Cmp(c.In(x, 16), c.In(y, 17))
	}
	return map[ir.Op]cond{ir.Eq: eq, ir.Ne: ne, ir.Lt: lt, ir.Le: le, ir.Ult: lo, ir.Ule: ls}[v.Op]
}

// carried lets the sum just written set the flags, if v asks for its carry.
func (c *compiler) carried(v *ir.Value) (cond, bool) {
	if !v.Carries || c.last == nil || c.ends != len(c.code) {
		return 0, false
	}
	c.code[c.ends-1] |= 1 << 29
	if c.last.Op == ir.Sub {
		return lo, true
	}
	return hs, true
}

// tells makes the sum just written set the flags, if a carry behind it is asked for.
func (c *compiler) tells(v *ir.Value) {
	if v.Carries {
		c.code[len(c.code)-1] |= 1 << 29
		c.flags = v
	}
}

func (c *compiler) cmpNum(r reg, n int) {
	if n < 0 {
		c.Cmni(r, -n)
	} else {
		c.Cmpi(r, n)
	}
}

// halve makes the instruction just written use the lower halves of registers,
// if v is to be computed modulo 2^32.
func (c *compiler) halve(v *ir.Value) {
	if v.Size == 4 {
		c.code[len(c.code)-1] &^= 1 << 31
	}
}

func (c *compiler) Value(v *ir.Value) {
	three := func(run func(d, n, m reg)) {
		c.Out(v, func(d reg) {
			run(d, c.In(v.Args[0], 16), c.In(v.Args[1], 17))
			c.halve(v)
			if v.Op == ir.Add || v.Op == ir.Sub {
				c.last, c.ends = v, len(c.code)
				c.tells(v)
			}
		})
	}
	told := c.flags
	if v.Op != ir.Over {
		c.flags = nil
	}
	if v.Op != ir.Select {
		c.tested = nil
	}
	switch v.Op {
	case ir.Machine:
		c.machine(v)
	case ir.AddWith, ir.SubWith:
		in := v.Args[2]
		c.Out(v, func(d reg) {
			n, m := c.In(v.Args[0], 16), c.In(v.Args[1], 17)
			op := uint32(0xBA000000) // adcs
			if v.Op == ir.SubWith {
				op = 0xFA000000 // sbcs, where the flag is set if nothing is borrowed
			}
			if !v.GoesOn(in) || in.Args[0] != told {
				if v.Op == ir.SubWith {
					c.Cmp(zr, c.In(in, 15))
				} else {
					c.Cmpi(c.In(in, 15), 1)
				}
			}
			c.rrr(op, d, n, m)
			c.flags = v
		})
	case ir.Over:
		if c.flags != v.Args[0] {
			panic("a carry is lost")
		}
		c.Out(v, func(d reg) {
			k := hs
			if c.flags.Op == ir.Sub || c.flags.Op == ir.SubWith {
				k = lo
			}
			c.cset(d, k)
		})
	case ir.Add:
		if !c.Constant(v, 1) {
			three(c.Add)
			break
		}
		c.Out(v, func(d reg) {
			n, imm := c.In(v.Args[0], 16), int(v.Args[1].Imm)
			if n == zr && v.Carries {
				c.Load(16, 0)
				n = 16
			} else if n == zr {
				// Not every way to load a number has a form for half a register.
				if v.Size == 4 {
					imm = int(uint32(imm))
				}
				c.Load(d, uint64(imm))
				return
			}
			switch {
			case imm > 4095:
				c.emit(0x91400000 | uint32(imm>>12)<<10 | uint32(n)<<5 | uint32(d))
			case imm < 0:
				c.Subi(d, n, -imm)
			default:
				c.Addi(d, n, imm)
			}
			c.halve(v)
			c.tells(v)
		})
	case ir.Sub:
		three(c.Sub)
	case ir.Mul:
		three(c.Mul)
	case ir.High:
		three(c.umulh)
	case ir.Div, ir.Udiv:
		three(c.Udiv)
	case ir.Mod, ir.Umod:
		c.Out(v, func(d reg) {
			n, m := c.In(v.Args[0], 16), c.In(v.Args[1], 17)
			c.Udiv(15, n, m)
			c.Msub(d, 15, m, n)
		})
	case ir.And, ir.Or, ir.Xor:
		if mask, ok := uint32(0), c.Constant(v, 1); ok {
			mask, _ = bitmask(uint64(v.Args[1].Imm))
			op := map[ir.Op]uint32{ir.And: 0x92000000, ir.Or: 0xB2000000, ir.Xor: 0xD2000000}[v.Op]
			c.Out(v, func(d reg) { c.emit(op | mask<<10 | field(c.In(v.Args[0], 16))<<5 | field(d)) })
			break
		}
		three(map[ir.Op]func(d, n, m reg){ir.And: c.And, ir.Or: c.Orr, ir.Xor: c.Eor}[v.Op])
	case ir.Shl, ir.Shr, ir.Asr:
		if v.Args[1].Op == ir.Const {
			c.Out(v, func(d reg) {
				map[ir.Op]func(d, n reg, by int){ir.Shl: c.Lsli, ir.Shr: c.Lsri, ir.Asr: c.asri}[v.Op](d, c.In(v.Args[0], 16), int(v.Args[1].Imm))
			})
			break
		}
		three(map[ir.Op]func(d, n, m reg){ir.Shl: c.Lsl, ir.Shr: c.Lsr, ir.Asr: c.asr}[v.Op])
	case ir.Neg:
		c.Out(v, func(d reg) { c.Sub(d, zr, c.In(v.Args[0], 16)) })
	case ir.Repunit:
		c.Out(v, func(d reg) {
			c.Adr(17, c.Data(native.Repunits))
			c.rrr(0xF8607800, d, 17, c.In(v.Args[0], 16)) // ldr from x17 + 8n
		})
	case ir.Low:
		c.Out(v, func(d reg) {
			c.one(0xDAC00000, d, c.In(v.Args[0], 16)) // rbit
			c.Clz(d, d)
		})
	case ir.Clear:
		c.Out(v, func(d reg) { c.Clz(d, c.In(v.Args[0], 16)) })
	case ir.Flip:
		c.Out(v, func(d reg) { c.one(0xDAC00000, d, c.In(v.Args[0], 16)) })
	case ir.Ones:
		c.Out(v, func(d reg) {
			c.one(0x9E670000, 13, c.In(v.Args[0], 16)) // fmov d13, x, which holds no value
			c.one(0x0E205800, 13, 13)                  // cnt
			c.one(0x0E31B800, 13, 13)                  // addv
			c.fmovX(d, 13)
		})
	case ir.AddShl:
		three(func(d, n, m reg) { c.AddShift(d, n, m, int(v.Imm)) })
	case ir.MulAdd, ir.MulSub:
		c.Out(v, func(d reg) {
			n, m, s := c.In(v.Args[0], 16), c.In(v.Args[1], 17), c.In(v.Args[2], 15)
			if v.Op == ir.MulAdd {
				c.Madd(d, n, m, s)
			} else {
				c.Msub(d, n, m, s)
			}
			c.halve(v)
		})
	case ir.AddUlt:
		c.Out(v, func(d reg) {
			k, ok := c.carried(v)
			if !ok {
				c.Cmp(c.In(v.Args[1], 16), c.In(v.Args[2], 17))
				k = lo
			}
			n := c.In(v.Args[0], 16)
			c.emit(0x9A800400 | field(n)<<16 | uint32(k^1)<<12 | field(n)<<5 | field(d)) // cinc
		})
	case ir.Ror:
		c.Out(v, func(d reg) {
			n := c.In(v.Args[0], 16)
			op := uint32(0x13800000)
			if v.Size == 8 {
				op = 0x93C00000
			}
			c.rrr(op|uint32(v.Imm)<<10, d, n, n)
		})
	case ir.Rev:
		c.Out(v, func(d reg) {
			c.one(map[int]uint32{2: 0x5AC00400, 4: 0x5AC00800, 8: 0xDAC00C00}[v.Size], d, c.In(v.Args[0], 16))
		})
	case ir.XorRor:
		op := uint32(0x4AC00000)
		if v.Size == 8 {
			op = 0xCAC00000
		}
		three(func(d, n, m reg) { c.rrr(op|uint32(v.Imm)<<10, d, n, m) })
	case ir.Without:
		three(func(d, n, m reg) { c.rrr(0x8A200000, d, n, m) })
	case ir.Eq, ir.Ne, ir.Lt, ir.Le, ir.Ult, ir.Ule, ir.In, ir.FLt, ir.FLe, ir.FNaN:
		c.Out(v, func(d reg) { c.cset(d, c.Compare(v)) })
	case ir.Select:
		c.Out(v, func(d reg) {
			// Choices by one condition, one after the other, compare once.
			t := v.Args[0]
			k := c.told
			switch {
			case c.tested == t:
			case c.Fused(t):
				k = c.Compare(t)
			default:
				c.Cmp(c.In(t, 16), zr)
				k = ne
			}
			c.tested, c.told = t, k
			if d >= vector {
				c.emit(0x1E600C00 | uint32(c.float(v.Args[2], 1))<<16 | uint32(k)<<12 | uint32(c.float(v.Args[1], 0))<<5 | uint32(d-vector))
				return
			}
			x, y := v.Args[1], v.Args[2]
			if i := c.Negated(v); i > 0 && c.Fused(v.Args[i]) {
				if i == 1 {
					x, y, k = y, x, k^1
				}
				c.rrr(0xDA800400|uint32(k)<<12, d, c.In(x, 16), c.In(y.Args[0], 17)) // csneg
				return
			}
			c.Csel(d, c.In(x, 16), c.In(y, 17), k)
		})
	case ir.Load:
		c.Out(v, func(d reg) {
			kind := uint32(0)
			if d >= vector {
				kind, d = 1<<26, d-vector
			}
			n := c.In(v.Args[0], 16)
			if len(v.Args) == 1 {
				c.moved(kind|sized(0x39400000, v.Size), d, n, v)
			} else {
				c.rrr(kind|indexed(sized(0x38606800, v.Size), v.Shift), d, n, c.In(v.Args[1], 17))
			}
		})
	case ir.Store:
		var x reg
		kind := uint32(0)
		if v.Size == 8 && c.InFloats(v.Args[0]) && !c.Constant(v, 0) {
			kind, x = 1<<26, c.float(v.Args[0], 0)
		} else {
			x = c.In(v.Args[0], 15)
		}
		n := c.In(v.Args[1], 16)
		if len(v.Args) == 2 {
			c.moved(kind|sized(0x39000000, v.Size), x, n, v)
		} else {
			c.rrr(kind|indexed(sized(0x38206800, v.Size), v.Shift), x, n, c.In(v.Args[2], 17))
		}
	case ir.FAdd, ir.FSub, ir.FMul, ir.FDiv:
		op := map[ir.Op]uint32{ir.FAdd: 0x1E602800, ir.FSub: 0x1E603800, ir.FMul: 0x1E600800, ir.FDiv: 0x1E601800}[v.Op]
		c.Out(v, func(d reg) { c.rrr(op, d-vector, c.float(v.Args[0], 0), c.float(v.Args[1], 1)) })
	case ir.FNeg, ir.FAbs, ir.FSqrt, ir.FFloor, ir.FCeil:
		op := map[ir.Op]uint32{ir.FNeg: 0x1E614000, ir.FAbs: 0x1E60C000, ir.FSqrt: 0x1E61C000, ir.FFloor: 0x1E654000, ir.FCeil: 0x1E64C000}[v.Op]
		c.Out(v, func(d reg) { c.one(op, d-vector, c.float(v.Args[0], 0)) })
	case ir.FMA:
		c.Out(v, func(d reg) {
			c.rrr(0x1F400000|uint32(c.float(v.Args[2], 2))<<10, d-vector, c.float(v.Args[0], 0), c.float(v.Args[1], 1))
		})
	case ir.FOf:
		c.Out(v, func(d reg) { c.one(0x9E620000, d-vector, c.In(v.Args[0], 16)) }) // scvtf
	case ir.Trunc:
		c.Out(v, func(d reg) { c.one(0x9E780000, d, c.float(v.Args[0], 0)) }) // fcvtzs
	case ir.Copy:
		if native.Small(v) {
			c.copySmall(c.In(v.Args[0], 15), c.In(v.Args[1], 16), int(v.Args[2].Imm))
			break
		}
		c.Pass(v, func() {
			// One to sixteen bytes go at once, if there is room for as many.
			slow, done := c.Unique("slow"), c.Unique("copied")
			c.Subi(17, 2, 1)
			c.Cmpi(17, 16)
			c.emit(0xFA400800 | 16<<16 | uint32(lo)<<12 | 3<<5) // ccmp x3, #16, #0, lo
			c.Bcond(lo, slow)
			c.Andi(16, 1, 4095)
			c.Cmpi(16, 4080)
			c.Bcond(hi, slow)
			c.near(loadQ, 0, 1, 0)
			c.near(storeQ, 0, 0, 0)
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

// moved loads or stores x for v, whose address is a register and v.Imm. That can be too large for
// the instruction where a value has many fields.
func (c *compiler) moved(op uint32, x, n reg, v *ir.Value) {
	bytes := int(v.Imm)
	if bytes/v.Size > 4095 {
		n = c.near4K(17, n, &bytes)
	}
	c.imm12(op, x, n, bytes/v.Size)
}

// sized turns an instruction that moves a byte into one that moves 1, 2, 4 or
// 8 bytes.
func sized(op uint32, bytes int) uint32 { return op | uint32(bits.TrailingZeros(uint(bytes)))<<30 }

func indexed(op uint32, shift int) uint32 {
	if shift > 0 {
		op |= 1 << 12
	}
	return op
}

// copySmall copies a few bytes.
func (c *compiler) copySmall(to, from reg, n int) {
	at := 0
	for _, w := range []struct {
		size        int
		load, store uint32
	}{{8, loadX, storeX}, {4, loadW, storeW}, {1, loadB, storeB}} {
		for n-at >= w.size {
			c.near(w.load, 17, from, at)
			c.near(w.store, 17, to, at)
			at += w.size
		}
	}
}

// sameSmall compares up to sixteen bytes, some of them twice if that takes
// fewer steps.
func (c *compiler) sameSmall(v *ir.Value) {
	n := int(v.Args[2].Imm)
	c.Out(v, func(d reg) {
		p, q := c.In(v.Args[0], 15), c.In(v.Args[1], 16)
		if n == 0 {
			c.Load(d, 1)
			return
		}
		// Two overlapping pieces cover any length up to twice their own.
		size, load := 1, uint32(0x3C400000)
		for _, w := range []struct {
			size int
			load uint32
		}{{2, 0x7C400000}, {4, 0xBC400000}, {8, 0xFC400000}} {
			if n >= w.size {
				size, load = w.size, w.load
			}
		}
		for i, at := range []int{0, n - size} {
			if i > 0 && at == 0 {
				break
			}
			t := reg(12 + i)
			c.near(load, t, p, at)
			c.near(load, 14, q, at)
			c.rrr(eorV, t, t, 14)
			if i > 0 {
				c.rrr(orrV, 12, 12, 13)
			}
		}
		c.fmovX(16, 12)
		c.Cmp(16, zr)
		c.cset(d, eq)
	})
}
