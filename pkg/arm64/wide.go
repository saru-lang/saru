package arm64

import (
	"cmp"
	"encoding/binary"
	"math/bits"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/ir"
)

// The vector registers belong to the code in this file, from one instruction
// of a program to the next: v0 to v11 for what a Lane computes, v12 to v14 for
// the last rounds, and the others for sums.

const (
	addB  = 0x4E208400
	subB  = 0x6E208400
	andV  = 0x4E201C00
	orrV  = 0x4EA01C00
	eorV  = 0x6E201C00
	sameB = 0x6E208C00
	overB = 0x6E203400 // n > m
	fromB = 0x6E203C00 // n >= m
	pickV = 0x6E601C00
	notV  = 0x6E205800
	tblB  = 0x4E000000
	udotV = 0x6E809400
	addS  = 0x4EA08400
	addpB = 0x4E20BC00
	readQ = 0x3CE06800 // from n + m
	putQ  = 0x3CA06800
	quad  = 0x3DC00000 // from n
)

// ones gives the numbers 0, 1, 11, 111 and so on.
func ones() string {
	var b []byte
	n := uint64(0)
	for range 17 {
		b = binary.LittleEndian.AppendUint64(b, n)
		n = n*10 + 1
	}
	return string(b)
}

func ramp(from, step, n int) string {
	var b strings.Builder
	for i := range n {
		b.WriteByte(byte(from + i*step))
	}
	return b.String()
}

var (
	shifted  = ramp(0, 1, 16) + ramp(128, 0, 16) // lookups past the end give 0
	masks    = ramp(255, 0, 16) + ramp(0, 0, 16)
	eight    = "\x01\x02\x04\x08\x10\x20\x40\x80\x01\x02\x04\x08\x10\x20\x40\x80"
	tens     = strings.Repeat("\x0a\x01", 8)
	hundreds = strings.Repeat("\x64\x00\x01\x00", 4)
	myriads  = strings.Repeat("\x10\x27\x00\x00\x01\x00\x00\x00", 2)
	lastOnes = ramp(0, 0, 16) + ramp(255, 0, 16)
	movedUp  = ramp(128, 0, 16) + ramp(0, 1, 16)
	repunits = ones()
	nibble   = ramp(15, 0, 16)
	columns  = "\x01\x02\x04\x08\x10\x20\x40\x80" + ramp(0, 0, 8)
	weights  = ramp(64, -1, 64)
)

func (a *asm) movi(d reg, n int) {
	a.emit(0x4F00E400 | uint32(n>>5&7)<<16 | uint32(n&31)<<5 | uint32(d))
}
func (a *asm) dup(d, n reg)            { a.rrr(0x4E010C00, d, n, 0) }
func (a *asm) fmovX(d, n reg)          { a.rrr(0x9E660000, d, n, 0) }
func (a *asm) fmovW(d, n reg)          { a.rrr(0x1E260000, d, n, 0) }
func (a *asm) smaller(d, n reg)        { a.cmp(d, n); a.csel(d, d, n, lo) }
func (a *asm) one(op uint32, d, n reg) { a.rrr(op, d, n, 0) }

// lane computes on sixteen bytes at once.
type lane struct {
	*compiler
	v      *ir.Value
	tables map[string]reg
	params []reg
	loads  []reg
	base   []reg // the registers with the addresses
	next   reg   // the first that is free for what is computed on the way
	at     reg   // how many rounds are done
	spare  reg
}

// fixed lists what x needs in registers, apart from its operands.
func fixed(x *ir.Lane) []string {
	switch x.Op {
	case ir.Const:
		return []string{ramp(x.N, 0, 16)}
	case ir.In:
		return []string{x.Table, columns, nibble}
	}
	return nil
}

// wants lists what v itself needs in registers.
func wants(v *ir.Value) []string {
	switch v.Op {
	case ir.Mask:
		return []string{eight}
	case ir.Decimal:
		return []string{tens, hundreds, myriads}
	}
	return nil
}

func (c *compiler) splat(d reg, s string) {
	if s == ramp(int(s[0]), 0, 16) {
		c.movi(d, int(s[0]))
		return
	}
	c.adr(16, c.data(s))
	c.one(quad, d, 16)
}

// firstPin is the first register that keeps a constant all the time.
const firstPin = 16

// pins finds the constants that loops over bytes use most. They stay in
// registers while the program runs.
func (c *compiler) pins() {
	weight := map[string]int{}
	var order []string
	for _, f := range c.funcs {
		for _, b := range f.Blocks {
			for _, v := range b.Values {
				var walk func(x *ir.Lane)
				walk = func(x *ir.Lane) {
					if x == nil {
						return
					}
					for _, s := range fixed(x) {
						if weight[s] == 0 {
							order = append(order, s)
						}
						weight[s] += 1 + b.Depth
					}
					walk(x.X)
					walk(x.Y)
					walk(x.Z)
				}
				walk(v.Lane)
				for _, s := range wants(v) {
					if weight[s] == 0 {
						order = append(order, s)
					}
					weight[s] += 1 + b.Depth
				}
			}
		}
	}
	slices.SortFunc(order, func(x, y string) int {
		return cmp.Or(weight[y]-weight[x], strings.Compare(x, y))
	})
	c.pinned = order[:min(len(order), 32-firstPin)]
}

// pin loads the constants whose registers are wanted.
func (c *compiler) pin(wanted func(reg) bool) {
	for i, s := range c.pinned {
		if r := firstPin + reg(i); wanted(r) {
			c.splat(r, s)
		}
	}
}

func (c *compiler) adopt(l *lane) {
	for i, s := range c.pinned {
		l.tables[s] = firstPin + reg(i)
	}
}

// prepare puts all that stays the same in registers.
func (c *compiler) prepare(v *ir.Value) *lane {
	n := reg(1 + v.Imm)
	l := &lane{compiler: c, v: v, tables: map[string]reg{}, at: reg(len(v.Args)), spare: reg(len(v.Args) + 1)}
	for i := range v.Size {
		l.base = append(l.base, n+reg(i))
	}
	if v.Op != ir.Fold { // which needs those registers for its sums
		c.adopt(l)
	}
	for i := int(n) + v.Size; i < len(v.Args) && v.Op != ir.Decimal; i++ {
		c.dup(l.next, reg(i))
		l.params = append(l.params, l.next)
		l.next++
	}
	var walk func(x *ir.Lane)
	walk = func(x *ir.Lane) {
		if x == nil {
			return
		}
		for _, s := range fixed(x) {
			if _, ok := l.tables[s]; !ok {
				c.splat(l.next, s)
				l.tables[s] = l.next
				l.next++
			}
		}
		walk(x.X)
		walk(x.Y)
		walk(x.Z)
	}
	walk(v.Lane)
	for _, s := range wants(v) {
		if _, ok := l.tables[s]; !ok {
			c.splat(l.next, s)
			l.tables[s] = l.next
			l.next++
		}
	}
	for range l.base {
		l.loads = append(l.loads, l.next)
		l.next++
	}
	return l
}

// run gives the register with the result of x. Those from t on are free.
func (l *lane) run(x *ir.Lane, t reg) reg {
	switch x.Op {
	case ir.Load:
		return l.loads[x.N]
	case ir.Param:
		return l.params[x.N]
	case ir.Const:
		return l.tables[ramp(x.N, 0, 16)]
	}
	p := l.run(x.X, t)
	if x.Op == ir.Xor && x.Y.Op == ir.Const && x.Y.N == 255 {
		l.one(notV, t, p)
		return t
	}
	if x.Op == ir.In {
		l.one(0x6F0C0400, t+1, p) // ushr by 4
		l.rrr(andV, t, p, l.tables[nibble])
		l.rrr(tblB, t, l.tables[x.Table], t)
		l.rrr(tblB, t+1, l.tables[columns], t+1)
		l.rrr(0x4E208C00, t, t, t+1) // cmtst
		return t
	}
	q := l.run(x.Y, t+1)
	switch x.Op {
	case ir.Select:
		r := l.run(x.Z, t+2)
		if p != t {
			l.rrr(orrV, t, p, p)
		}
		l.rrr(pickV, t, q, r)
	case ir.Ult:
		l.rrr(overB, t, q, p)
	case ir.Ule:
		l.rrr(fromB, t, q, p)
	default:
		l.rrr(map[ir.Op]uint32{ir.Add: addB, ir.Sub: subB, ir.And: andV, ir.Or: orrV, ir.Xor: eorV, ir.Eq: sameB}[x.Op], t, p, q)
	}
	return t
}

// full reads sixteen bytes at each address.
func (l *lane) full() {
	for i, b := range l.base {
		l.rrr(readQ, l.loads[i], b, l.at)
	}
}

// part reads x17 bytes at each address, which are at most sixteen, and others
// after them. It never reads from a page that the wanted bytes are not on.
func (l *lane) part() {
	for i, b := range l.base {
		cross, done := l.unique("cross"), l.unique("done")
		l.crossing(b, cross)
		l.one(quad, l.loads[i], 16)
		l.after(func() {
			// Read the sixteen bytes that end with the last one, and move them.
			l.label(cross)
			l.add(16, 16, 17)
			l.near(loadQ, l.loads[i], 16, -16)
			l.adr(15, l.data(shifted))
			l.addi(15, 15, 16)
			l.sub(15, 15, 17)
			l.one(quad, 12, 15)
			l.rrr(tblB, l.loads[i], l.loads[i], 12)
			l.b(done)
		})
		l.label(done)
	}
}

// crossing jumps if sixteen bytes at an address, which x16 gets, are on two
// pages.
func (l *lane) crossing(base reg, to string) {
	mask, _ := bitmask(4095)
	l.add(16, base, l.at)
	l.andi(15, 16, mask)
	l.cmpi(15, 4080)
	l.bcond(hi, to)
}

// after has code written behind that of the function.
func (c *compiler) after(run func()) {
	place := c.marks[len(c.marks)-1].Place
	c.late = append(c.late, func() { c.mark(place); run() })
}

func (c *compiler) wide(v *ir.Value) {
	switch v.Op {
	case ir.Scan:
		c.scan(v)
	case ir.Map:
		c.mapping(v)
	case ir.Fill:
		again := c.unique("fill")
		c.one(0x4E000C00|uint32(v.Imm)<<16, 0, 2) // dup v0, w2
		c.lsli(0, 0, bits.TrailingZeros(uint(v.Imm)))
		c.label(again)
		c.emit(0x3C810400 | 1<<5) // str q0, [x1], #16
		c.emit(0xF1004000)        // subs x0, x0, #16
		c.bcond(gt, again)
	case ir.Fold:
		c.fold(v)
	case ir.Decimal:
		c.decimal(v)
	case ir.Mask:
		c.mask(v)
	}
}

func (c *compiler) scan(v *ir.Value) {
	l := c.prepare(v)
	// look leaves four bits for each byte in x16, set where the search ends.
	look := func() {
		body, not := v.Lane, true
		if body.Op == ir.Xor && body.Y.Op == ir.Const && body.Y.N == 255 {
			body, not = body.X, false
		}
		c.one(0x0F0C8400, 12, l.run(body, l.next)) // shrn by 4
		c.fmovX(16, 12)
		if not {
			c.rrr(0xAA2003E0, 16, 0, 16) // mvn
		}
	}
	// place turns those bits into the number of bytes before the first, times 4.
	place := func() {
		c.one(0xDAC00000, 16, 16) // rbit
		c.clz(16, 16)
	}
	again, tail, found, end, done := c.unique("scan"), c.unique("tail"), c.unique("found"), c.unique("end"), c.unique("done")
	if v.Shift == 1 {
		c.load(l.at, 0)
		c.b(again)
		c.after(func() {
			c.label(again)
			c.cmp(l.at, 0)
			c.bcond(ge, end)
			for _, b := range l.base {
				l.crossing(b, end)
			}
			l.full()
			look()
			c.cbnz(16, found)
			c.addi(l.at, l.at, 16)
			c.b(again)
			c.label(found)
			place()
			c.addShiftRight(l.at, l.at, 16, 2)
			c.label(end)
			c.finishScan(l.at)
			c.b(done)
		})
		c.label(done)
		return
	}
	// Most searches end within sixteen bytes, and how far they get is easy to
	// foresee. A jump by that lets the processor go on before it knows.
	short, more := c.unique("short"), c.unique("more")
	c.cmpi(0, 16)
	c.bcond(lt, short)
	for i, b := range l.base {
		c.one(quad, l.loads[i], b)
	}
	look()
	c.cbz(16, more)
	place()
	c.adr(17, done+" table")
	c.addShift(17, 17, 16, 1)
	c.emit(0xD61F0000 | 17<<5) // br x17
	c.label(done + " table")
	for k := range 16 {
		c.load(0, uint64(k))
		c.b(done)
	}
	c.after(func() {
		// With fewer rounds than that, their number is as if it were the place
		// of a byte that ends the search.
		c.label(short)
		c.emit(0x8AA0FC00) // bic x0, x0, x0, asr #63, which is at least 0
		careful := c.unique("careful")
		c.cbz(0, done)
		for i, b := range l.base {
			c.andi(16, b, must(bitmask(4095)))
			c.cmpi(16, 4080)
			c.bcond(hi, careful)
			c.one(quad, l.loads[i], b)
		}
		look()
		c.load(17, 1)
		c.lsli(15, 0, 2)
		c.lsl(17, 17, 15)
		c.orr(16, 16, 17)
		place()
		c.lsri(0, 16, 2)
		c.b(done)
		c.label(careful)
		c.load(l.at, 0)
		c.b(again)
		c.label(more)
		c.load(l.at, 16)
		c.label(again)
		c.sub(17, 0, l.at)
		c.cmpi(17, 16)
		c.bcond(lt, tail)
		l.full()
		look()
		c.cbnz(16, found)
		c.addi(l.at, l.at, 16)
		c.b(again)
		c.label(tail)
		c.cmp(17, zr)
		c.bcond(le, end)
		l.part()
		look()
		c.cbz(16, end+" full")
		c.label(found)
		place()
		c.addShiftRight(l.at, l.at, 16, 2)
		c.label(end)
		c.finishScan(l.at)
		c.b(done)
		c.label(end + " full")
		c.addi(l.at, l.at, 16)
		c.b(end)
	})
	c.label(done)
}

// mask leaves in x0 one bit for each of 64 rounds, or for as many as are left.
func (c *compiler) mask(v *ir.Value) {
	l := c.prepare(v)
	few, again, end, done := c.unique("few"), c.unique("again"), c.unique("end"), c.unique("done")
	c.cmpi(0, 64)
	c.bcond(lt, few)
	for i := range 4 {
		for k, b := range l.base {
			c.near(loadQ, l.loads[k], b, 16*i)
		}
		c.rrr(andV, reg(12+i), l.run(v.Lane, l.next), l.tables[eight])
	}
	c.rrr(addpB, 12, 12, 13)
	c.rrr(addpB, 14, 14, 15)
	c.rrr(addpB, 12, 12, 14)
	c.rrr(addpB, 12, 12, 12)
	c.fmovX(0, 12)
	c.after(func() {
		// x0 counts the rounds that are left, and the spare register collects.
		c.label(few)
		c.load(l.at, 0)
		c.load(l.spare, 0)
		c.label(again)
		c.subs(17, 0, l.at)
		c.bcond(le, end)
		c.load(16, 16)
		c.smaller(17, 16)
		l.part()
		c.rrr(andV, 12, l.run(v.Lane, l.next), l.tables[eight])
		for range 3 {
			c.rrr(addpB, 12, 12, 12)
		}
		c.fmovX(16, 12)
		c.andi(16, 16, must(bitmask(0xFFFF)))
		c.lsl(16, 16, l.at)
		c.orr(l.spare, l.spare, 16)
		c.addi(l.at, l.at, 16)
		c.b(again)
		c.label(end)
		c.load(16, ^uint64(0))
		c.lsl(16, 16, 0)
		c.rrr(0x8A200000, 0, l.spare, 16) // bic
		c.b(done)
	})
	c.label(done)
}

// decimal adds up pairs of digits, pairs of those, and so on.
func (c *compiler) decimal(v *ir.Value) {
	l := c.prepare(v)
	cross, done := c.unique("cross"), c.unique("done")
	c.add(17, 1, 0) // the end
	c.subi(16, 17, 1)
	c.andi(16, 16, must(bitmask(4095)))
	c.cmpi(16, 15)
	c.bcond(lo, cross)
	c.near(loadQ, 12, 17, -16)
	c.adr(16, c.data(lastOnes))
	c.rrr(readQ, 13, 16, 0)
	c.rrr(andV, 12, 12, 13)
	c.after(func() {
		c.label(cross)
		c.one(quad, 12, 1)
		c.adr(16, c.data(movedUp))
		c.rrr(readQ, 13, 16, 0)
		c.rrr(tblB, 12, 12, 13)
		c.b(done)
	})
	c.label(done)
	for _, s := range []struct {
		weights string
		size    uint32
	}{{tens, 0}, {hundreds, 1}, {myriads, 2}} {
		w := l.tables[s.weights]
		c.rrr(0x6E20C000|s.size<<22, 13, 12, w)      // umull2
		c.rrr(0x2E20C000|s.size<<22, 12, 12, w)      // umull
		c.rrr(0x4E20BC00|(s.size+1)<<22, 12, 12, 13) // addp
	}
	c.fmovX(16, 12)
	c.emit(0x4E183C00 | 12<<5) // mov x0, v12.d[1]
	c.load(17, 100000000)
	c.madd(0, 16, 17, 0)
}

func must(n uint32, _ bool) uint32 { return n }

// finishScan leaves in x0 the smaller of how far it was to go, which is
// nowhere if that is below 0, and how far it got.
func (c *compiler) finishScan(at reg) {
	c.emit(0x8AA0FC00) // bic x0, x0, x0, asr #63
	c.smaller(0, at)
}

func (c *compiler) mapping(v *ir.Value) {
	if v.Shift == 3 {
		c.words(v)
		return
	}
	l := c.prepare(v)
	again, tail, end := c.unique("map"), c.unique("tail"), c.unique("end")
	c.load(l.at, 0)
	put := func() { c.rrr(putQ, l.run(v.Lane, l.next), 1, l.at) }
	c.subi(17, 0, 16)
	c.cmp(l.at, 17)
	c.bcond(gt, tail)
	c.label(again)
	l.full()
	put()
	c.addi(l.at, l.at, 16)
	c.cmp(l.at, 17)
	c.bcond(le, again)
	c.label(tail)
	c.sub(17, 0, l.at)
	c.cbz(17, end)
	l.part()
	put()
	c.label(end)
}

func (c *compiler) fold(v *ir.Value) {
	l := c.prepare(v)
	twice := v.Shift == 1
	big, again, small, end := c.unique("big"), c.unique("again"), c.unique("small"), c.unique("end")
	const plain, weighted, before, ones, weight = 16, 20, 24, 15, 28
	c.load(l.at, 0)
	c.lsri(l.spare, 0, 6)
	c.cbz(l.spare, small)
	c.movi(ones, 1)
	if twice {
		c.adr(16, c.data(weights))
		for i := range 4 {
			c.near(loadQ, weight+reg(i), 16, 16*i)
		}
	}
	c.label(big)
	// The sums have 32 bits, which is enough for this many blocks.
	c.load(17, 1024)
	c.smaller(l.spare, 17)
	c.rrr(0xCB000000|6<<10, 0, 0, l.spare)
	for i := reg(plain); i < before+4; i++ {
		c.movi(i, 0)
	}
	if twice {
		c.mul(16, l.spare, 1)
		c.addShift(2, 2, 16, 6)
	}
	c.label(again)
	for i := range 4 {
		for k, b := range l.base {
			c.add(16, b, l.at)
			c.near(loadQ, l.loads[k], 16, 16*i)
		}
		r := l.run(v.Lane, l.next)
		p := reg(plain + i)
		if twice {
			c.rrr(addS, before+reg(i), before+reg(i), p)
			c.rrr(udotV, weighted+reg(i), r, weight+reg(i))
		}
		c.rrr(udotV, p, r, ones)
	}
	c.addi(l.at, l.at, 64)
	c.subi(l.spare, l.spare, 1)
	c.cbnz(l.spare, again)
	sum := func(from reg) {
		c.rrr(addS, from, from, from+1)
		c.rrr(addS, from+2, from+2, from+3)
		c.rrr(addS, from, from, from+2)
		c.one(0x6EB03800, from, from) // uaddlv
		c.fmovX(16, from)
	}
	if twice {
		sum(weighted)
		c.add(2, 2, 16)
		sum(before)
		c.addShift(2, 2, 16, 6)
	}
	sum(plain)
	c.add(1, 1, 16)
	c.lsri(l.spare, 0, 6)
	c.cbnz(l.spare, big)
	c.pin(func(at reg) bool { return at >= plain })
	c.label(small)
	c.cbz(0, end)
	c.load(17, 16)
	c.smaller(17, 0)
	l.part()
	r := l.run(v.Lane, l.next)
	c.adr(16, c.data(masks))
	c.addi(16, 16, 16)
	c.sub(16, 16, 17)
	c.one(quad, 12, 16)
	c.rrr(andV, 12, 12, r)
	if twice {
		c.adr(16, c.data(shifted))
		c.one(quad, 14, 16)
		c.dup(13, 17)
		c.rrr(subB, 13, 13, 14)
		c.movi(14, 0)
		c.rrr(udotV, 14, 12, 13)
		c.one(0x4EB1B800, 14, 14) // addv
		c.fmovW(16, 14)
		c.add(2, 2, 16)
		c.madd(2, 17, 1, 2)
	}
	c.one(0x6E303800, 12, 12) // uaddlv
	c.fmovW(16, 12)
	c.add(1, 1, 16)
	c.add(l.at, l.at, 17)
	c.sub(0, 0, 17)
	c.b(small)
	c.label(end)
	c.mov(0, 1)
	c.mov(1, 2)
}
