package arm64

import (
	"math/bits"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/ir"
	"github.com/saru-lang/saru/pkg/native"
)

// Instructions on two elements of eight bytes. Those on four of four bytes differ in
// one bit.
const (
	add2   = 0x4EE08400
	sub2   = 0x6EE08400
	same2  = 0x6EE08C00
	over2  = 0x4EE03400 // n > m
	from2  = 0x4EE03C00 // n >= m
	above2 = 0x6EE03400 // the same without a sign
	atop2  = 0x6EE03C00
	eight4 = 1 << 22
	bitV   = 0x6EA01C00 // takes the bits of n where m has ones
)

// weaving is the code for a Map or a Weave over elements of more than one byte.
type weaving struct {
	*lane
	shift int
	all   []*ir.Lane
	to    []reg   // the address that a Lane writes to
	sums  [][]reg // the registers in which a sum comes together
	twos  reg     // two rounds more
	// kept is what a register has while the other side of an operation is worked out,
	// which often begins with the same.
	kept []kept
	used int // how many registers steps that run abreast take
}

type kept struct {
	x *ir.Lane
	r reg
}

// words runs a Map or a Weave over elements of eight or of four bytes.
func (c *compiler) words(v *ir.Value) {
	l := &weaving{lane: &lane{compiler: c, v: v}, shift: v.Shift}
	first := 1 + int(v.Imm)
	for i := first; i < len(v.Args); i++ {
		if i < first+v.Size {
			l.base = append(l.base, reg(i))
			continue
		}
		dup := uint32(0x4E080C00)
		if v.Shift == 2 {
			dup = 0x4E040C00
		}
		c.one(dup, l.next, reg(i))
		l.params = append(l.params, l.next)
		l.next++
	}
	for range l.base {
		l.loads = append(l.loads, l.next)
		l.next++
	}
	counts, depth, joined := false, 1, 0
	for x := v.Lane; x != nil; x = x.More {
		l.all = append(l.all, x)
		counts, depth = counts || x.Counts(), max(depth, x.Depth())
		if !writes(x) {
			joined++
			depth = max(depth, 2)
		}
	}
	if l.countsOnes() {
		depth++
	}
	if counts {
		l.round, l.twos = l.next, l.next+1
		l.next += 2
		c.splat(l.round, native.Ramp(0, 0, 8)+native.Ramp(1, 0, 1)+native.Ramp(0, 0, 7))
		c.splat(l.twos, strings.Repeat(native.Ramp(2, 0, 1)+native.Ramp(0, 0, 7), 2))
	}
	// Each of the four pieces of a step has a sum of its own if there is room, as one
	// sum would have to wait for the piece before.
	apart := 4
	for apart > 1 && int(l.next)+apart*joined+depth > 32 {
		apart /= 2
	}
	for i, x := range l.all {
		var own []reg
		if !writes(x) {
			n := apart
			if inOrder(x.Into) {
				n = 1
			}
			for range n {
				own = append(own, l.next)
				l.begin(x.Into, l.next, reg(1+i))
				l.next++
			}
		}
		l.sums, l.to = append(l.sums, own), append(l.to, reg(1+i))
	}
	each := 16 >> v.Shift // elements in a register
	loop, small, single, one, end := c.Unique("words"), c.Unique("small"), c.Unique("single"), c.Unique("one"), c.Unique("end")
	c.Cmpi(0, 4*each)
	c.Bcond(lt, small)
	c.Label(loop)
	if l.countsOnes() {
		l.ones()
	} else {
		abreast := l.abreast(depth)
		for i := 0; i < 4; i += abreast {
			l.steps(i, abreast, depth)
		}
	}
	l.on(4 * each)
	c.Subi(0, 0, 4*each)
	c.Cmpi(0, 4*each)
	c.Bcond(ge, loop)
	c.Label(small)
	c.Cmpi(0, each)
	c.Bcond(lt, single)
	c.Label(one)
	l.step(16, 0)
	l.on(each)
	c.Subi(0, 0, each)
	c.Cmpi(0, each)
	c.Bcond(ge, one)
	c.Label(single)
	c.Cmpi(0, 1)
	c.Bcond(lt, end)
	if each == 2 {
		l.step(8, 0)
	} else {
		c.Label(single + " again")
		l.step(4, 0)
		l.on(1)
		c.Subi(0, 0, 1)
		c.Cbnz(0, single+" again")
	}
	c.Label(end)
	at := reg(0)
	for i, own := range l.sums {
		if len(own) > 0 {
			l.settled(l.all[i].Into, own, reg(1+i), at)
			at++
		}
	}
	if used := max(l.used, int(l.next)+depth); used > firstPin {
		c.pin(func(r reg) bool { return int(r) < used })
	}
}

func writes(x *ir.Lane) bool { return x.Into == ir.Store || x.Into == ir.None }

// inOrder says that a sum takes what the rounds give one after the other.
func inOrder(op ir.Op) bool { return op == ir.FAdd || op == ir.FSub }

// begin puts in d what a sum begins with. The largest and the smallest number begin
// with the one that is given in x, and the others with what changes nothing, as the
// number given is joined to them at the end.
func (l *weaving) begin(op ir.Op, d, x reg) {
	switch op {
	case ir.Lt, ir.Ult, ir.Le, ir.Ule:
		l.one(0x4E080C00, d, x) // dup
	case ir.FAdd, ir.FSub:
		l.one(0x9E670000, d, x) // fmov
	case ir.And:
		l.rrr(sameB, d, d, d)
	default:
		l.movi(d, 0)
	}
}

// on moves all addresses on by n elements.
func (l *weaving) on(n int) {
	for i, b := range l.base {
		l.Addi(b, b, n*l.reads(i))
	}
	for i, x := range l.all {
		if writes(x) {
			l.Addi(l.to[i], l.to[i], n*l.stores(x))
		}
	}
}

// reads and stores say how many bytes an element has.
func (l *weaving) reads(base int) int {
	size := 1 << l.shift
	for _, x := range l.all {
		if n := x.Reads(base); n > 0 && l.shift == 3 {
			size = n
		}
	}
	return size
}

func (l *weaving) stores(x *ir.Lane) int {
	if x.Size == 0 {
		return 1 << l.shift
	}
	return x.Size
}

// abreast says for how many steps the registers are enough that run side by side.
func (l *weaving) abreast(depth int) int {
	n := 4
	for len(l.all) > 1 || int(l.next)+depth+(n-1)*l.apart(depth) > 32 {
		if n /= 2; n <= 1 {
			return 1
		}
	}
	l.used = int(l.next) + depth + (n-1)*l.apart(depth)
	return n
}

// apart says how many registers each step but the first needs for itself.
func (l *weaving) apart(depth int) int {
	n := len(l.base) + depth
	if l.twos != 0 {
		n++
	}
	return n
}

// steps runs so many steps from one on. An instruction of each goes ahead of the next of
// any: then slow ones overlap, and what is loaded from neighbors is loaded in pairs. They
// read all before one of them writes.
func (l *weaving) steps(from, n, depth int) {
	if n == 1 {
		l.step(16, from)
		return
	}
	x := l.all[0]
	loads, next, round := l.loads, l.next, l.round
	var codes [][]uint32
	var results, free []reg
	for k := range n {
		if k > 0 {
			at := next + reg(depth+(k-1)*l.apart(depth))
			l.loads = nil
			for range l.base {
				l.loads = append(l.loads, at)
				at++
			}
			if l.twos != 0 {
				l.rrr(add2, at, l.round, l.twos)
				l.round = at
				at++
			}
			l.next = at
		}
		start := len(l.code)
		l.labeled = start // nothing here becomes one with what is before
		l.quiet++
		l.fetch(16, from+k)
		results, free = append(results, l.word(x, l.next)), append(free, l.next)
		l.quiet--
		codes = append(codes, slices.Clone(l.code[start:]))
		l.code = l.code[:start]
	}
	for i := range codes[0] {
		for _, code := range codes {
			if !l.paired(code[i]) {
				l.emit(code[i])
			}
		}
	}
	last := l.round
	l.loads, l.next, l.round = loads, next, round
	for k, r := range results {
		l.settle(0, r, free[k], 16, from+k)
	}
	if l.twos != 0 { // what is stored may be the number of the round itself
		l.rrr(add2, round, last, l.twos)
	}
}

// step runs as many rounds as fit into size bytes, which is a whole register or one
// element. They lie so many times size behind the addresses.
func (l *weaving) step(size, behind int) {
	l.fetch(size, behind)
	for i, x := range l.all {
		l.settle(i, l.word(x, l.next), l.next, size, behind)
	}
	if l.twos != 0 {
		l.rrr(add2, l.round, l.round, l.twos)
	}
}

func (l *weaving) access(load bool, r, b reg, bytes, behind int) {
	op := map[int]uint32{16: 0x3D800000, 8: 0xFD000000, 4: 0xBD000000, 2: 0x7D000000, 1: 0x3D000000}[bytes]
	if load {
		op |= 1 << 22
	}
	l.imm12(op, r, b, behind)
}

// fetch loads what a step reads.
func (l *weaving) fetch(size, behind int) {
	n := size >> l.shift
	for i, b := range l.base {
		bytes := n * l.reads(i)
		l.access(true, l.loads[i], b, bytes, behind)
		if n > 1 && l.shift == 3 {
			for at := bits.TrailingZeros(uint(bytes / n)); at < 3; at++ {
				l.one(0x2F00A400|8<<16<<uint32(at), l.loads[i], l.loads[i]) // ushll by 0
			}
		}
	}
}

// settle does with the result r of the i-th Lane what it is for. The registers from next on
// are free, of which r may be the first.
func (l *weaving) settle(i int, r, next reg, size, behind int) {
	x, n := l.all[i], size>>l.shift
	if !writes(x) {
		l.join(x.Into, l.sums[i][behind%len(l.sums[i])], r, next, n == 1)
		return
	}
	bytes := l.stores(x)
	if n > 1 && l.shift == 3 {
		for at := 3; 1<<at > bytes; at-- {
			l.one(0x0E212800|uint32(at-1)<<22, next, r) // xtn
			r = next
		}
	}
	l.access(false, r, l.to[i], n*bytes, behind)
}

// countsOnes says that all there is to do is to add up how many bits are set.
func (l *weaving) countsOnes() bool {
	for i := range l.base {
		if l.reads(i) != 8 {
			return false
		}
	}
	return len(l.all) == 1 && l.all[0].Op == ir.Ones && l.all[0].Into == ir.Add && l.shift == 3 && l.twos == 0
}

// ones does four steps of that. The counts of the bytes come together first, as four of
// them are 32 at most.
func (l *weaving) ones() {
	sum, t := l.next, l.next+1
	for i := range 4 {
		for k, b := range l.base {
			l.imm12(0x3DC00000, l.loads[k], b, i)
		}
		r := l.word(l.all[0].X, t)
		if i == 0 {
			l.one(0x4E205800, sum, r) // cnt
			continue
		}
		l.one(0x4E205800, t, r)
		l.rrr(addB, sum, sum, t)
	}
	l.one(0x6E202800, sum, sum)          // uaddlp to 2 bytes
	l.one(0x6E602800, sum, sum)          // to 4
	l.one(0x6EA06800, l.sums[0][0], sum) // uadalp to 8
}

// join joins a register with rounds to a sum, or its first element alone. Those from t
// on are free, of which r may be the first.
func (l *weaving) join(op ir.Op, sum, r, t reg, alone bool) {
	if inOrder(op) {
		add := uint32(0x1E602800)
		if op == ir.FSub {
			add = 0x1E603800
		}
		l.rrr(add, sum, sum, r)
		if !alone {
			l.one(0x5E180400, t, r) // mov d, v.d[1]
			l.rrr(add, sum, sum, t)
		}
		return
	}
	switch op {
	case ir.And, ir.Lt, ir.Le, ir.Ult, ir.Ule:
		if alone { // the same twice changes nothing
			l.one(0x4E080400, t, r) // dup v.2d, v.d[0]
			r = t
		}
	default:
		if alone {
			l.one(0x1E604000, t, r) // fmov d, d, which leaves a 0 above
			r = t
		}
	}
	switch op {
	case ir.Add:
		l.rrr(add2, sum, sum, r)
	case ir.Sub:
		l.rrr(sub2, sum, sum, r)
	case ir.And:
		l.rrr(andV, sum, sum, r)
	case ir.Or:
		l.rrr(orrV, sum, sum, r)
	case ir.Xor:
		l.rrr(eorV, sum, sum, r)
	default:
		l.better(op, sum, r, t+1)
	}
}

// better leaves in sum the larger or the smaller of the numbers there and in r.
func (l *weaving) better(op ir.Op, sum, r, t reg) {
	n, m, over := r, sum, uint32(over2)
	if op == ir.Le || op == ir.Ule {
		n, m = m, n
	}
	if op == ir.Ult || op == ir.Ule {
		over = above2
	}
	l.rrr(over, t, n, m)
	l.rrr(bitV, sum, r, t)
}

// settled leaves in the register at what the parts of a sum give together, and with
// the number at given.
func (l *weaving) settled(op ir.Op, parts []reg, given, at reg) {
	sum, t := parts[0], l.next
	if inOrder(op) {
		l.fmovX(at, sum)
		return
	}
	put := op
	if op == ir.Sub {
		put = ir.Add // of what is to be taken away, below 0
	}
	for _, p := range parts[1:] {
		l.join(put, sum, p, t, false)
	}
	l.one(0x4E180400, t, sum) // dup v.2d, v.d[1]
	switch put {
	case ir.Lt, ir.Le, ir.Ult, ir.Ule:
		l.better(put, sum, t, t+1)
		l.fmovX(at, sum)
		return
	}
	l.join(put, sum, t, t, false)
	l.fmovX(17, sum)
	l.rrr(map[ir.Op]uint32{ir.Add: 0x8B000000, ir.And: 0x8A000000, ir.Or: 0xAA000000, ir.Xor: 0xCA000000}[put], at, given, 17)
}

// word gives the register with the result of x, which is t or one that a step only reads.
// Those from t on are free.
func (l *weaving) word(x *ir.Lane, t reg) reg {
	four := uint32(0)
	if l.shift == 2 {
		four = eight4
	}
	switch x.Op {
	case ir.Load:
		return l.loads[x.N]
	case ir.Param:
		return l.params[x.N]
	case ir.Round:
		return l.round
	}
	for _, k := range l.kept {
		if k.x.Same(x) {
			return k.r
		}
	}
	switch x.Op {
	case ir.FMA:
		if r := l.word(x.Z, t); r != t {
			l.rrr(orrV, t, r, r)
		}
		p := l.word(x.X, t+1)
		l.rrr(0x4E60CC00, t, p, l.word(x.Y, t+2)) // fmla
		return t
	case ir.Select:
		if c := l.word(x.X, t); c != t {
			l.rrr(orrV, t, c, c)
		}
		r := l.word(x.Z, t+1)
		l.rrr(pickV, t, l.word(x.Y, t+2), r) // bsl
		return t
	}
	p := l.word(x.X, t)
	size := 8 << l.shift
	switch x.Op {
	case ir.Shr:
		l.one(0x6F000400|uint32(2*size-x.N)<<16, t, p) // ushr
		return t
	case ir.Shl:
		l.one(0x4F005400|uint32(size+x.N)<<16, t, p) // shl
		return t
	case ir.Ones:
		l.one(0x4E205800, t, p) // cnt
		for i := range uint32(3) {
			l.one(0x6E202800|i<<22, t, t) // uaddlp
		}
		return t
	}
	if x.Y == nil {
		l.one(map[ir.Op]uint32{ir.FNeg: 0x6EE0F800, ir.FAbs: 0x4EE0F800, ir.FSqrt: 0x6EE1F800, ir.FFloor: 0x4E619800,
			ir.FCeil: 0x4EE18800, ir.FOf: 0x4E61D800, ir.Xor: notV}[x.Op], t, p)
		return t
	}
	next := t
	if p == t {
		next++
	}
	l.kept = append(l.kept, kept{x.X, p})
	q := l.word(x.Y, next)
	l.kept = l.kept[:len(l.kept)-1]
	switch x.Op {
	case ir.FLt:
		l.rrr(0x6EE0E400, t, q, p) // fcmgt
	case ir.FLe:
		l.rrr(0x6E60E400, t, q, p) // fcmge
	case ir.Lt, ir.Le, ir.Ult, ir.Ule:
		l.rrr(map[ir.Op]uint32{ir.Lt: over2, ir.Le: from2, ir.Ult: above2, ir.Ule: atop2}[x.Op]^four, t, q, p)
	case ir.Mul:
		if l.shift == 2 || x.N == 2 { // the upper halves are 0, and so is what they give
			l.rrr(0x4EA09C00, t, p, q)
			break
		}
		if x.N == 1 {
			l.one(0x0EA12800, t+1, q)    // xtn
			l.one(0x0EA12800, t, p)      // xtn
			l.rrr(0x2EA0C000, t, t, t+1) // umull
			break
		}
		// The products of a lower and an upper half count for the upper half of
		// the result, and that of the lower halves is added to them.
		l.one(0x4EA00800, t+2, q)      // rev64 of 4 bytes each
		l.rrr(0x4EA09C00, t+2, t+2, p) // mul
		l.one(0x6EA02800, t+2, t+2)    // uaddlp
		l.one(0x4F605400, t+2, t+2)    // shl by 32
		l.one(0x0EA12800, t+1, q)      // xtn
		l.one(0x0EA12800, t, p)        // xtn
		l.rrr(0x2EA08000, t+2, t, t+1) // umlal
		l.rrr(orrV, t, t+2, t+2)
	case ir.Add, ir.Sub, ir.Eq:
		l.rrr(map[ir.Op]uint32{ir.Add: add2, ir.Sub: sub2, ir.Eq: same2}[x.Op]^four, t, p, q)
	default:
		l.rrr(map[ir.Op]uint32{ir.FAdd: 0x4E60D400, ir.FSub: 0x4EE0D400, ir.FMul: 0x6E60DC00, ir.FDiv: 0x6E60FC00, ir.And: andV, ir.Or: orrV, ir.Xor: eorV}[x.Op], t, p, q)
	}
	return t
}
