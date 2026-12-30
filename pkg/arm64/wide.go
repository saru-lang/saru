package arm64

import (
	"cmp"
	"fmt"
	"math/bits"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/ir"
	"github.com/saru-lang/saru/pkg/native"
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

var (
	eight    = "\x01\x02\x04\x08\x10\x20\x40\x80\x01\x02\x04\x08\x10\x20\x40\x80"
	tens     = strings.Repeat("\x0a\x01", 8)
	hundreds = strings.Repeat("\x64\x00\x01\x00", 4)
	myriads  = strings.Repeat("\x10\x27\x00\x00\x01\x00\x00\x00", 2)
	nibble   = native.Ramp(15, 0, 16)
	columns  = "\x01\x02\x04\x08\x10\x20\x40\x80" + native.Ramp(0, 0, 8)
	weights  = native.Ramp(64, -1, 64)
)

func (a *asm) movi(d reg, n int) {
	a.emit(0x4F00E400 | uint32(n>>5&7)<<16 | uint32(n&31)<<5 | uint32(d))
}
func (a *asm) dup(d, n reg)            { a.rrr(0x4E010C00, d, n, 0) }
func (a *asm) fmovX(d, n reg)          { a.rrr(0x9E660000, d, n, 0) }
func (a *asm) fmovW(d, n reg)          { a.rrr(0x1E260000, d, n, 0) }
func (a *asm) smaller(d, n reg)        { a.Cmp(d, n); a.Csel(d, d, n, lo) }
func (a *asm) one(op uint32, d, n reg) { a.rrr(op, d, n, 0) }

// lane computes on sixteen bytes at once.
type lane struct {
	*compiler
	v      *ir.Value
	tables map[string]reg
	params []reg
	loads  []reg
	round  reg   // the numbers of the rounds, if they matter
	base   []reg // the registers with the addresses
	next   reg   // the first that is free for what is computed on the way
	at     reg   // how many rounds are done
	spare  reg
}

// fixed lists what x needs in registers, apart from its operands.
func fixed(x *ir.Lane) []string {
	switch x.Op {
	case ir.Const:
		return []string{native.Ramp(x.N, 0, 16)}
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
	if s == native.Ramp(int(s[0]), 0, 16) {
		c.movi(d, int(s[0]))
		return
	}
	c.Adr(16, c.Data(s))
	c.one(quad, d, 16)
}

// firstPin is the first register that keeps a constant all the time.
// pins finds the constants that loops over bytes use most. They stay in
// registers while the program runs.
func (c *compiler) pins(funcs []*ir.Func) {
	weight := map[string]int{}
	var order []string
	for _, f := range funcs {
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

// Pin loads all constants, and pin those whose registers are wanted.
func (c *compiler) Pin() { c.pin(func(reg) bool { return true }) }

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
		return l.tables[native.Ramp(x.N, 0, 16)]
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
// around them. All that are wanted have to exist: it never reads from a page that
// none of them is on.
func (l *lane) part() {
	for i, b := range l.base {
		cross, done := l.Unique("cross"), l.Unique("done")
		l.crossing(b, cross)
		l.one(quad, l.loads[i], 16)
		l.After(func() {
			// Read the sixteen bytes that end with the last one, and move them.
			l.Label(cross)
			l.Add(16, 16, 17)
			l.near(loadQ, l.loads[i], 16, -16)
			l.Adr(15, l.Data(native.MovedDown))
			l.Addi(15, 15, 16)
			l.Sub(15, 15, 17)
			l.one(quad, 12, 15)
			l.rrr(tblB, l.loads[i], l.loads[i], 12)
			l.B(done)
		})
		l.Label(done)
	}
}

// crossing jumps if sixteen bytes at an address, which x16 gets, are on two
// pages.
func (l *lane) crossing(base reg, to string) {
	l.Add(16, base, l.at)
	l.Andi(15, 16, 4095)
	l.Cmpi(15, 4080)
	l.Bcond(hi, to)
}

// within makes x17 smaller if fewer bytes than that are left on the page of one of
// the addresses. It changes x16.
func (l *lane) within() {
	for _, b := range l.base {
		l.Add(16, b, l.at)
		l.emit(0xAA3003E0 | 16<<16 | 16) // mvn x16, x16
		l.Andi(16, 16, 4095)
		l.Addi(16, 16, 1)
		l.smaller(17, 16)
	}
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
		c.decimal(v)
	case ir.Mask:
		c.mask(v)
	}
}

// fill writes x0 elements of x2 at x1 and not a byte more: the last piece
// overlaps the one before it, which holds the same.
func (c *compiler) fill(v *ir.Value) {
	again, few, done := c.Unique("fill"), c.Unique("few"), c.Unique("filled")
	c.one(0x4E000C00|uint32(v.Imm)<<16, 0, 2) // dup v0, w2
	c.Lsli(0, 0, bits.TrailingZeros(uint(v.Imm)))
	c.Add(4, 1, 0) // the end
	c.Cmpi(0, 16)
	c.Bcond(lo, few)
	c.Label(again)
	c.emit(0x3C810400 | 1<<5) // str q0, [x1], #16
	c.Subi(0, 0, 16)
	c.Cmpi(0, 16)
	c.Bcond(hs, again)
	c.near(storeQ, 0, 4, -16)
	c.B(done)
	c.Label(few)
	c.fmovX(3, 0)
	for _, s := range []struct {
		size int
		op   uint32
	}{{8, storeX}, {4, storeW}, {2, storeH}} {
		next := fmt.Sprintf("%s %d", few, s.size/2)
		c.Cmpi(0, s.size)
		c.Bcond(lo, next)
		c.near(s.op, 3, 1, 0)
		c.near(s.op, 3, 4, -s.size)
		c.B(done)
		c.Label(next)
	}
	c.Cbz(0, done)
	c.near(storeB, 3, 1, 0)
	c.Label(done)
}

func (c *compiler) scan(v *ir.Value) {
	l := c.prepare(v)
	// look leaves four bits for each byte in x16, set where the search ends.
	body, not := v.Lane, true
	if body.Op == ir.Xor && body.Y.Op == ir.Const && body.Y.N == 255 {
		body, not = body.X, false
	}
	look := func() {
		c.one(0x0F0C8400, 12, l.run(body, l.next)) // shrn by 4
		c.fmovX(16, 12)
		if not {
			c.rrr(0xAA2003E0, 16, 0, 16) // mvn
		}
	}
	// place turns those bits into the number of bytes before the first, times 4.
	place := func() {
		c.one(0xDAC00000, 16, 16) // rbit
		c.Clz(16, 16)
	}
	again, tail, found, end, done := c.Unique("scan"), c.Unique("tail"), c.Unique("found"), c.Unique("end"), c.Unique("done")
	if v.Shift == ir.Guarded {
		c.Load(l.at, 0)
		c.B(again)
		c.After(func() {
			c.Label(again)
			c.Cmp(l.at, 0)
			c.Bcond(ge, end)
			for _, b := range l.base {
				l.crossing(b, end)
			}
			l.full()
			look()
			c.Cbnz(16, found)
			c.Addi(l.at, l.at, 16)
			c.B(again)
			c.Label(found)
			place()
			c.addShiftRight(l.at, l.at, 16, 2)
			c.Label(end)
			c.finishScan(l.at)
			c.B(done)
		})
		c.Label(done)
		return
	}
	// Most searches end within sixteen bytes, and how far they get is easy to
	// foresee. A jump by that lets the processor go on before it knows.
	short, more, near, page := c.Unique("short"), c.Unique("more"), c.Unique("near"), c.Unique("page")
	c.Cmpi(0, 16)
	c.Bcond(lt, short)
	// Unless all are there, only the first byte at each address is for sure.
	first := func(there bool) {
		for i, b := range l.base {
			if !there {
				c.Andi(16, b, 4095)
				c.Cmpi(16, 4080)
				c.Bcond(hi, near+" start")
			}
			c.one(quad, l.loads[i], b)
		}
	}
	first(v.Shift == ir.Covered)
	look()
	c.Cbz(16, more)
	place()
	c.Adr(17, done+" table")
	c.quiet++ // the jump counts on two instructions for each
	c.AddShift(17, 17, 16, 1)
	c.emit(0xD61F0000 | 17<<5) // br x17
	c.Label(done + " table")
	for k := range 16 {
		c.Load(0, uint64(k))
		c.B(done)
	}
	c.quiet--
	c.After(func() {
		// With fewer rounds than that, their number is as if it were the place
		// of a byte that ends the search.
		c.Label(short)
		c.emit(0x8AA0FC00) // bic x0, x0, x0, asr #63, which is at least 0
		c.Cbz(0, done)
		first(false)
		look()
		c.Load(17, 1)
		c.Lsli(15, 0, 2)
		c.Lsl(17, 17, 15)
		c.Orr(16, 16, 17)
		place()
		c.Lsri(0, 16, 2)
		c.B(done)
		covered := v.Shift == ir.Covered
		c.Label(more)
		c.Load(l.at, 16)
		var others []reg
		if covered {
			l.farther(body, not, look, place, found, tail, end+" full")
		} else {
			// The first address is a multiple of sixteen in each round, so nothing that is
			// read there is on two pages.
			c.Andi(16, l.base[0], 15)
			c.Sub(l.at, l.at, 16)
			// The spare register has the round where one of the others comes to its next page.
			c.Label(page)
			c.Mov(l.spare, 0)
			others = l.base[1:]
			for _, b := range others {
				c.Add(16, b, l.at)
				c.Andi(16, 16, 4095)
				c.Sub(16, l.at, 16)
				c.Addi(16, 16, 4095)
				c.Addi(16, 16, 1)
				c.Cmp(l.spare, 16)
				c.Csel(l.spare, l.spare, 16, lt)
			}
			c.Label(again)
			c.Sub(17, l.spare, l.at)
			c.Cmpi(17, 16)
			c.Bcond(lt, tail)
			l.full()
			look()
			c.Cbnz(16, found)
			c.Addi(l.at, l.at, 16)
			c.B(again)
		}
		c.Label(tail)
		if len(others) > 0 {
			c.Cmp(l.spare, 0)
			c.Bcond(lt, near)
		}
		c.Cmpi(17, 0)
		c.Bcond(le, end)
		if covered {
			c.Subi(l.at, 0, 16)
		}
		for _, b := range others {
			l.crossing(b, near)
		}
		l.full()
		look()
		c.Cbz(16, end+" full")
		c.Label(found)
		place()
		c.addShiftRight(l.at, l.at, 16, 2)
		c.Label(end)
		c.finishScan(l.at)
		c.B(done)
		c.Label(end + " full")
		c.Mov(l.at, 0)
		c.B(end)
		// Where something would be on two pages, a step ends with the first.
		c.Label(near + " start")
		c.Load(l.at, 0)
		c.Label(near)
		c.Add(16, l.base[0], l.at)
		c.Andi(16, 16, 15)
		c.Load(17, 16)
		c.Sub(17, 17, 16)
		c.Sub(16, 0, l.at)
		c.smaller(17, 16)
		l.within()
		l.part()
		look()
		place()
		c.Lsri(16, 16, 2)
		c.Cmp(16, 17)
		c.Bcond(lo, near+" found")
		c.Add(l.at, l.at, 17)
		c.Cmp(l.at, 0)
		c.Bcond(ge, end)
		c.Add(16, l.base[0], l.at)
		c.Andi(16, 16, 15)
		c.Cbnz(16, near)
		if covered {
			c.B(near) // with less than sixteen rounds in all
		} else {
			c.B(page)
		}
		c.Label(near + " found")
		c.Add(l.at, l.at, 16)
		c.B(end)
	})
	c.Label(done)
}

// farther goes on with a search that found nothing in sixteen rounds, and knows that all
// bytes are there. It does so from where it is, and the last step reads some for the second
// time. When it gets to full, the search ends at the round in x0.
func (l *lane) farther(body *ir.Lane, not bool, look, place func(), found, tail, full string) {
	c, step, behind := l.compiler, l.Unique("step"), l.Unique("behind")
	const long = 32 * 16 // rounds, after which it is worth it to do more
	last := l.spare      // the last round that a step can begin with
	c.Subi(last, 0, 16)
	c.Load(17, long-16)
	c.smaller(last, 17)
	c.Cmp(l.at, last)
	c.Bcond(gt, behind)
	c.Loop(8+body.Nodes(), false)
	c.Label(step)
	l.full()
	look()
	c.Cbnz(16, found)
	c.Addi(l.at, l.at, 16)
	c.Cmp(l.at, last)
	c.Bcond(le, step)
	c.Label(behind)
	c.Sub(17, 0, l.at)
	c.Cmpi(17, 16)
	c.Bcond(lt, tail)
	// From here on it reads from one line of the cache at a time.
	c.Andi(16, l.base[0], 15)
	c.Sub(l.at, l.at, 16)
	if body.Far() {
		// Four steps are taken at once.
		rest := c.Unique("rest")
		blocks := c.Unique("blocks")
		c.Label(blocks)
		c.Sub(17, 0, l.at)
		c.Cmpi(17, 64)
		c.Bcond(lt, rest)
		all := l.next // of the four together
		for i := range 4 {
			l.full()
			c.Addi(l.at, l.at, 16)
			switch r := l.run(body, all+1); {
			case i == 0:
				c.rrr(orrV, all, r, r)
			case not:
				c.rrr(andV, all, all, r)
			default:
				c.rrr(orrV, all, all, r)
			}
		}
		if not {
			c.one(notV, all, all)
		}
		c.rrr(0x6EA0A400, all, all, all) // umaxp by 32 bits
		c.fmovX(16, all)
		c.Cbz(16, blocks)
		// Which of the four it is nobody can guess, so all are looked at again, and
		// the first place comes last.
		back := c.Unique("back")
		c.Subi(17, l.at, 64)
		c.Label(back)
		c.Subi(l.at, l.at, 16)
		l.full()
		look()
		c.Cmpi(16, 0)
		place()
		c.addShiftRight(16, l.at, 16, 2)
		c.Csel(0, 16, 0, ne)
		c.Cmp(l.at, 17)
		c.Bcond(ne, back)
		c.B(full)
		c.Label(rest)
	}
	c.Subi(last, 0, 16)
	c.Cmp(l.at, last)
	c.Bcond(le, step)
	c.B(behind)
}

// mask leaves in x0 one bit for each of 64 rounds, or for as many as are left.
// What is read lies on the page of the first byte at each address, or behind
// rounds of which none is true. Those that come behind others are said to be true.
func (c *compiler) mask(v *ir.Value) {
	l := c.prepare(v)
	few, again, rest, end, done := c.Unique("few"), c.Unique("again"), c.Unique("rest"), c.Unique("end"), c.Unique("done")
	c.Cmpi(0, 64)
	c.Bcond(lt, few)
	for _, b := range l.base {
		if v.Shift == ir.Covered {
			break
		}
		c.Andi(16, b, 4095)
		c.Cmpi(16, 4096-64)
		c.Bcond(hi, few)
	}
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
	c.After(func() {
		// x0 counts the rounds, and the spare register collects.
		c.Label(few)
		c.Load(17, 64)
		c.Cmp(0, 17)
		c.Csel(0, 0, 17, lt)
		c.Load(l.at, 0)
		c.Load(l.spare, 0)
		c.Label(again)
		c.subs(17, 0, l.at)
		c.Bcond(le, end)
		c.Load(16, 16)
		c.smaller(17, 16)
		l.within()
		l.part()
		c.rrr(andV, 12, l.run(v.Lane, l.next), l.tables[eight])
		for range 3 {
			c.rrr(addpB, 12, 12, 12)
		}
		c.fmovX(16, 12)
		c.Load(15, ^uint64(0))
		c.Lsl(15, 15, 17)
		c.rrr(0x8A200000, 16, 16, 15) // bic
		c.Lsl(16, 16, l.at)
		c.Orr(l.spare, l.spare, 16)
		c.Add(l.at, l.at, 17)
		c.Cbz(l.spare, again)
		for _, b := range l.base {
			c.Add(16, b, l.at)
			c.Andi(16, 16, 4095)
			c.Cbz(16, rest)
		}
		c.B(again)
		c.Label(rest)
		c.Cmp(l.at, 0)
		c.Bcond(ge, end)
		c.Load(16, ^uint64(0))
		c.Lsl(16, 16, l.at)
		c.Orr(l.spare, l.spare, 16)
		c.Label(end)
		// Nothing is left of the bits behind the last round, of which there may be 64.
		c.Load(16, 64)
		c.Cmp(0, 16)
		c.Load(16, ^uint64(0))
		c.Lsl(16, 16, 0)
		c.Csel(16, zr, 16, ge)
		c.rrr(0x8A200000, 0, l.spare, 16) // bic
		c.B(done)
	})
	c.Label(done)
}

// decimal adds up pairs of digits, pairs of those, and so on.
func (c *compiler) decimal(v *ir.Value) {
	l := c.prepare(v)
	cross, done := c.Unique("cross"), c.Unique("done")
	c.Add(17, 1, 0) // the end
	c.Subi(16, 17, 1)
	c.Andi(16, 16, 4095)
	c.Cmpi(16, 15)
	c.Bcond(lo, cross)
	c.near(loadQ, 12, 17, -16)
	c.Adr(16, c.Data(native.LastOnes))
	c.rrr(readQ, 13, 16, 0)
	c.rrr(andV, 12, 12, 13)
	c.After(func() {
		c.Label(cross)
		c.one(quad, 12, 1)
		c.Adr(16, c.Data(native.MovedUp))
		c.rrr(readQ, 13, 16, 0)
		c.rrr(tblB, 12, 12, 13)
		c.B(done)
	})
	c.Label(done)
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
	c.Load(17, 100000000)
	c.Madd(0, 16, 17, 0)
}

func must(n uint32, _ bool) uint32 { return n }

// finishScan leaves in x0 the smaller of how far it was to go, which is
// nowhere if that is below 0, and how far it got.
func (c *compiler) finishScan(at reg) {
	c.emit(0x8AA0FC00) // bic x0, x0, x0, asr #63
	c.smaller(0, at)
}

func (c *compiler) mapping(v *ir.Value) {
	l := c.prepare(v)
	again, tail, end := c.Unique("map"), c.Unique("tail"), c.Unique("end")
	c.Load(l.at, 0)
	put := func() { c.rrr(putQ, l.run(v.Lane, l.next), 1, l.at) }
	c.Subi(17, 0, 16)
	c.Cmp(l.at, 17)
	c.Bcond(gt, tail)
	c.Label(again)
	l.full()
	put()
	c.Addi(l.at, l.at, 16)
	c.Cmp(l.at, 17)
	c.Bcond(le, again)
	c.Label(tail)
	c.Sub(17, 0, l.at)
	c.Cbz(17, end)
	l.part()
	put()
	c.Label(end)
}

func (c *compiler) fold(v *ir.Value) {
	l := c.prepare(v)
	twice := v.Shift == 1
	big, again, small, end := c.Unique("big"), c.Unique("again"), c.Unique("small"), c.Unique("end")
	const plain, weighted, before, ones, weight = 16, 20, 24, 15, 28
	c.Load(l.at, 0)
	c.Lsri(l.spare, 0, 6)
	c.Cbz(l.spare, small)
	c.movi(ones, 1)
	if twice {
		c.Adr(16, c.Data(weights))
		for i := range 4 {
			c.near(loadQ, weight+reg(i), 16, 16*i)
		}
	}
	c.Label(big)
	// The sums have 32 bits, which is enough for this many blocks.
	c.Load(17, 1024)
	c.smaller(l.spare, 17)
	c.rrr(0xCB000000|6<<10, 0, 0, l.spare)
	for i := reg(plain); i < before+4; i++ {
		c.movi(i, 0)
	}
	if twice {
		c.Mul(16, l.spare, 1)
		c.AddShift(2, 2, 16, 6)
	}
	c.Label(again)
	for i := range 4 {
		for k, b := range l.base {
			c.Add(16, b, l.at)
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
	c.Addi(l.at, l.at, 64)
	c.Subi(l.spare, l.spare, 1)
	c.Cbnz(l.spare, again)
	sum := func(from reg) {
		c.rrr(addS, from, from, from+1)
		c.rrr(addS, from+2, from+2, from+3)
		c.rrr(addS, from, from, from+2)
		c.one(0x6EB03800, from, from) // uaddlv
		c.fmovX(16, from)
	}
	if twice {
		sum(weighted)
		c.Add(2, 2, 16)
		sum(before)
		c.AddShift(2, 2, 16, 6)
	}
	sum(plain)
	c.Add(1, 1, 16)
	c.Lsri(l.spare, 0, 6)
	c.Cbnz(l.spare, big)
	c.pin(func(at reg) bool { return at >= plain })
	c.Label(small)
	c.Cbz(0, end)
	c.Load(17, 16)
	c.smaller(17, 0)
	l.part()
	r := l.run(v.Lane, l.next)
	c.Adr(16, c.Data(native.FirstOnes))
	c.Addi(16, 16, 16)
	c.Sub(16, 16, 17)
	c.one(quad, 12, 16)
	c.rrr(andV, 12, 12, r)
	if twice {
		c.Adr(16, c.Data(native.MovedDown))
		c.one(quad, 14, 16)
		c.dup(13, 17)
		c.rrr(subB, 13, 13, 14)
		c.movi(14, 0)
		c.rrr(udotV, 14, 12, 13)
		c.one(0x4EB1B800, 14, 14) // addv
		c.fmovW(16, 14)
		c.Add(2, 2, 16)
		c.Madd(2, 17, 1, 2)
	}
	c.one(0x6E303800, 12, 12) // uaddlv
	c.fmovW(16, 12)
	c.Add(1, 1, 16)
	c.Add(l.at, l.at, 17)
	c.Sub(0, 0, 17)
	c.B(small)
	c.Label(end)
	c.Mov(0, 1)
	c.Mov(1, 2)
}
