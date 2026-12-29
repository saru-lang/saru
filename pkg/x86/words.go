package x86

import (
	"math/bits"

	"github.com/saru-lang/saru/pkg/ir"
	"github.com/saru-lang/saru/pkg/native"
)

// weaving is the code for a Map or a Weave over elements of more than one byte.
type weaving struct {
	*lane
	shift int
	all   []*ir.Lane
	to    []hw   // the address that a Lane writes to
	sums  [][]hw // the registers in which a sum comes together
	uses  map[int]int
	alone map[int]bool
	// kept is what a register has while the other side of an operation is worked out,
	// which often begins with the same.
	kept []kept
}

type kept struct {
	x *ir.Lane
	r hw
}

func writes(x *ir.Lane) bool { return x.Into == ir.Store || x.Into == ir.None }

// inOrder says that a sum takes what the rounds give one after the other.
func inOrder(op ir.Op) bool { return op == ir.FAdd || op == ir.FSub }

// words runs a Map or a Weave over elements of eight or of four bytes. They count from
// all addresses, and l.at says how many are done.
func (c *compiler) words(v *ir.Value) {
	l := &weaving{lane: c.prepare(v), shift: v.Shift, uses: map[int]int{}, alone: map[int]bool{}}
	l.at = r11 // which nothing else needs here
	depth, joined := 1, 0
	for x := v.Lane; x != nil; x = x.More {
		l.all = append(l.all, x)
		depth = max(depth, x.Depth())
		if count(x, l.uses, l.alone); !writes(x) {
			joined++
			depth = max(depth, 2)
		}
	}
	if l.uses[rounds] > 0 {
		l.round = l.next
		l.next++
	}
	// Each piece of a step has a sum of its own if there is room, as one sum would have
	// to wait for the piece before.
	apart := 4
	for apart > 1 && int(l.next)+apart*joined+depth > 13 {
		apart /= 2
	}
	for i, x := range l.all {
		var own []hw
		if !writes(x) {
			n := apart
			if inOrder(x.Into) {
				n = 1
			}
			for range n {
				own = append(own, l.next)
				l.begin(x.Into, l.next, home(reg(1+i)))
				l.next++
			}
		}
		l.sums, l.to = append(l.sums, own), append(l.to, home(reg(1+i)))
	}
	each := block >> v.Shift // elements in a register
	loop := func(from, to string, times int) {
		c.with(wide, cmp, in(rdi), each*times)
		c.Bcond(native.Lt, to)
		c.Label(from)
		if times == 4 {
			l.fours(each)
		} else {
			l.step(l.all, 0)
		}
		c.with(wide, add, in(l.at), each*times)
		c.with(wide, sub, in(rdi), each*times)
		c.with(wide, cmp, in(rdi), each*times)
		c.Bcond(native.Ge, from)
		c.Label(to)
	}
	again, small, four, one, end := c.Unique("words"), c.Unique("small"), c.Unique("four"), c.Unique("one"), c.Unique("end")
	c.load(l.at, 0)
	loop(again, small, 4)
	loop(four, one, 1)
	l.size = 0
	c.test(in(rdi))
	c.Bcond(native.Le, end)
	single := c.Unique("single")
	c.Label(single)
	l.step(l.all, 0)
	c.with(wide, add, in(l.at), 1)
	c.with(wide, sub, in(rdi), 1)
	c.Bcond(native.Ne, single)
	c.Label(end)
	l.size = v256
	given := reg(0)
	for i, own := range l.sums {
		if len(own) > 0 {
			l.settled(l.all[i].Into, own, l.to[i], home(given))
			given++
		}
	}
}

// fours computes as many registers. Where a Map has to put NaN right, it looks once
// whether there is one among all that it stored, and does it there.
func (l *weaving) fours(each int) {
	all := l.all
	late := len(all) == 1 && all[0].Op == ir.Plain && writes(all[0])
	if late {
		x := *all[0].X
		x.Into, x.Size = ir.Store, 0
		all = []*ir.Lane{&x}
	}
	for i := range 4 {
		l.step(all, each*i)
	}
	if !late {
		return
	}
	whole := *l.lane // as it is now, and not when the code for odd is written
	odd, plain := l.Unique("odd"), l.Unique("plain")
	stored := func(i int) arg { return indexed(rsi, l.at, 3, block*i) }
	for i := range 2 {
		d := hw(13 + i)
		l.vex(loadV|v256, d, nothing, stored(2*i))
		l.vex(cmpSD^packed|v256, d, d, stored(2*i+1), 3)
	}
	l.vex(orPD|v256, 13, 13, in(14))
	l.vex(testV|v256, 13, nothing, in(13))
	l.Bcond(native.Ne, odd)
	l.After(func() {
		l.Label(odd)
		for i := range 4 {
			l.vex(loadV|v256, 14, nothing, stored(i))
			whole.mend(14, 14)
			l.vex(storeV|v256, 14, nothing, stored(i))
		}
		l.B(plain)
	})
	l.Label(plain)
}

// step runs the rounds of one register, or a single one, so many elements behind those
// that are done.
func (l *weaving) step(all []*ir.Lane, behind int) {
	single := l.size == 0
	if l.uses[rounds] > 0 {
		l.vex(loadX, l.round, nothing, in(l.at))
		l.vex(every8|v256, l.round, nothing, in(l.round))
		l.vex(add8|v256, l.round, l.round, l.data(ramp(behind)))
	}
	l.near = map[int]arg{}
	for i, b := range l.base {
		bytes := 1 << l.shift
		for _, x := range l.all {
			if n := x.Reads(i); n > 0 && l.shift == 3 {
				bytes = n
			}
		}
		from := indexed(b, l.at, bits.TrailingZeros(uint(bytes)), behind*bytes)
		if !single && l.alone[i] && l.uses[i] == 1 && bytes == 1<<l.shift {
			l.near[i] = from
			continue
		}
		d := l.loads[i]
		switch {
		case single && bytes == 8:
			l.vex(loadD, d, nothing, from)
		case single && bytes == 4:
			l.vex(load4, d, nothing, from)
		case single:
			l.vex(xorV, d, d, in(d))
			l.vex(map[int]vop{1: put1, 2: put2}[bytes], d, d, from, 0)
		case bytes == 1<<l.shift:
			l.vex(loadV|v256, d, nothing, from)
		default:
			l.vex(map[int]vop{1: wide1, 2: wide2, 4: wide4}[bytes]|v256, d, nothing, from)
		}
	}
	for i, x := range all {
		r := l.word(x, l.next)
		if !writes(x) {
			l.join(x.Into, l.sums[i][behind/(block>>l.shift)%len(l.sums[i])], r, l.next)
			continue
		}
		bytes := x.Size
		if bytes == 0 {
			bytes = 1 << l.shift
		}
		to := indexed(l.to[i], l.at, bits.TrailingZeros(uint(bytes)), behind*bytes)
		switch {
		case single && bytes == 8:
			l.vex(storeD, r, nothing, to)
		case single:
			l.vex(storeX&^vW, r, nothing, to)
		case bytes == 1<<l.shift:
			l.vex(storeV|v256, r, nothing, to)
		default: // the lower halves of four numbers
			l.vex(upper, r, nothing, in(14), 1)
			l.vex(mixPS, 15, r, in(14), 0x88)
			l.vex(storeV, 15, nothing, to)
		}
	}
}

// begin puts in d what a sum begins with. The largest and the smallest number begin
// with the one that is given in x, and the others with what changes nothing, as the
// number given is joined to them at the end.
func (l *weaving) begin(op ir.Op, d, x hw) {
	switch op {
	case ir.Lt, ir.Ult, ir.Le, ir.Ule:
		l.vex(loadX, d, nothing, in(x))
		l.vex(every8|v256, d, nothing, in(d))
	case ir.FAdd, ir.FSub:
		l.vex(loadX, d, nothing, in(x))
	case ir.And:
		l.vex(sameB|v256, d, d, in(d))
	default:
		l.vex(xorV, d, d, in(d))
	}
}

// join joins a register with rounds to a sum, or its first element alone. Those from t
// on are free, of which r may be the first.
func (l *weaving) join(op ir.Op, sum, r, t hw) {
	single := l.size == 0
	if inOrder(op) {
		add := addSD
		if op == ir.FSub {
			add = subSD
		}
		l.vex(add, sum, sum, in(r))
		if single {
			return
		}
		l.vex(high8, 15, r, in(r))
		l.vex(add, sum, sum, in(15))
		l.vex(upper, r, nothing, in(14), 1)
		l.vex(add, sum, sum, in(14))
		l.vex(high8, 15, 14, in(14))
		l.vex(add, sum, sum, in(15))
		return
	}
	switch op {
	case ir.And, ir.Lt, ir.Le, ir.Ult, ir.Ule:
		if single { // the same several times changes nothing
			l.vex(every8|v256, t, nothing, in(r))
			r = t
		}
	default:
		if single {
			l.vex(loadQ, t, nothing, in(r)) // which leaves zeros above
			r = t
		}
	}
	switch op {
	case ir.Add, ir.Sub, ir.And, ir.Or, ir.Xor:
		l.vex(map[ir.Op]vop{ir.Add: add8, ir.Sub: sub8, ir.And: andV, ir.Or: orV, ir.Xor: xorV}[op]|v256, sum, sum, in(r))
	default:
		l.better(op, sum, r)
	}
}

// better leaves in sum the larger or the smaller of the numbers there and in r.
func (l *weaving) better(op ir.Op, sum, r hw) {
	n, m := r, sum // it takes r where n > m
	if op == ir.Le || op == ir.Ule {
		n, m = m, n
	}
	if op == ir.Ult || op == ir.Ule {
		l.vex(xorV|v256, 14, n, l.data(signBits))
		l.vex(xorV|v256, 15, m, l.data(signBits))
		n, m = 14, 15
	}
	l.vex(over8|v256, 13, n, in(m))
	l.vex(pickPD|v256, sum, sum, in(r), 13<<4)
}

// settled leaves in the register to what the parts of a sum give together, and with the
// number at given.
func (l *weaving) settled(op ir.Op, parts []hw, given, to hw) {
	sum, t := parts[0], l.next
	if inOrder(op) {
		l.size = 0
		l.mend(sum, sum)
		l.size = v256
		l.vex(storeX, sum, nothing, in(to))
		return
	}
	put := op
	if op == ir.Sub {
		put = ir.Add // of what is to be taken away, below 0
	}
	for _, p := range parts[1:] {
		l.join(put, sum, p, t)
	}
	l.vex(upper, sum, nothing, in(t), 1)
	l.join(put, sum, t, t)
	l.vex(high8, t, sum, in(sum))
	l.join(put, sum, t, t)
	switch put {
	case ir.Lt, ir.Le, ir.Ult, ir.Ule:
		l.vex(storeX, sum, nothing, in(to))
		return
	}
	l.vex(storeX, sum, nothing, in(r11))
	l.op(wide, map[ir.Op]uint32{ir.Add: add, ir.And: and, ir.Or: or, ir.Xor: xor}[put], r11, in(given))
	l.move(to, in(r11))
}

// rounds stands for the number of the round among what a Lane uses.
const rounds = -1

const (
	right = 2 // operations of shift8 on eight bytes each
	left  = 6
)

// ramp gives four numbers that follow each other.
func ramp(from int) string {
	var s string
	for i := range 4 {
		s += word(uint64(from + i))
	}
	return s
}

// sides gives the two operands of x, the one that may come from memory last.
func sides(x *ir.Lane) (first, last *ir.Lane) {
	switch x.Op {
	case ir.FAdd, ir.FMul, ir.And, ir.Or, ir.Xor, ir.Add:
		if x.X.Op == ir.Load && x.Y != nil {
			return x.Y, x.X
		}
	}
	return x.X, x.Y
}

// count finds how often x uses each Load, and those that stand where an
// instruction can read them from memory.
func count(x *ir.Lane, uses map[int]int, alone map[int]bool) {
	if x == nil {
		return
	}
	switch x.Op {
	case ir.Load:
		uses[x.N]++
		return
	case ir.Round:
		uses[rounds]++
		return
	}
	if _, y := sides(x); y != nil && y.Op == ir.Load && x.Z == nil && x.Op != ir.Mul {
		alone[y.N] = true
	}
	for _, y := range []*ir.Lane{x.X, x.Y, x.Z} {
		count(y, uses, alone)
	}
}

// mend gives d what is in x, with the one NaN where x has any.
func (l *lane) mend(d, x hw) {
	l.vex(cmpSD^packed|l.size, 13, x, in(x), 3)
	l.vex(pickPD|l.size, d, x, l.data(oneNaN), 13<<4)
}

// word gives the register with the result of x. Those from t on are free.
func (l *weaving) word(x *ir.Lane, t hw) hw {
	op := func(o vop, d, n hw, m arg, how ...byte) { l.vex(o|l.size, d, n, m, how...) }
	four := l.shift == 2
	shift := shift8
	if four {
		shift = shift4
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
		z := l.word(x.Z, t)
		p := l.word(x.X, t+1)
		l.fuse(onAll&^v256|l.size, t, in(p), in(l.word(x.Y, t+2)), in(z))
		return t
	case ir.Select:
		z := l.word(x.Z, t)
		is := l.word(x.X, t+1)
		pick := pickPD
		if four {
			pick = pickB
		}
		op(pick, t, z, in(l.word(x.Y, t+2)), byte(is)<<4)
		return t
	}
	first, last := sides(x)
	p := l.word(first, t)
	switch x.Op {
	case ir.Shr:
		op(shift, right, t, in(p), byte(x.N))
	case ir.Shl:
		op(shift, left, t, in(p), byte(x.N))
	case ir.Ones:
		// How many bits each half of a byte has comes from a table.
		op(andV, 14, p, l.data(same(15)))
		op(shift2, right, 15, in(p), 4)
		op(andV, 15, 15, l.data(same(15)))
		op(loadV, 13, nothing, l.data(bitsIn))
		op(lookup, 14, 13, in(14))
		op(lookup, 15, 13, in(15))
		op(addB, 14, 14, in(15))
		op(xorV, 15, 15, in(15))
		op(sumB, t, 14, in(15))
	case ir.FNeg:
		op(xorPD, t, p, l.data(signBits))
	case ir.FAbs:
		op(andPD, t, p, l.data(otherBits))
	case ir.FSqrt:
		op(rootSD^packed, t, nothing, in(p))
	case ir.FFloor, ir.FCeil:
		op(roundPD, t, nothing, in(p), toward(x.Op))
	case ir.Plain:
		l.mend(t, p)
	case ir.FOf:
		if x.N == 1 {
			// As the last bits of 2^52 the number is there already, but for that much more.
			op(orPD, t, p, l.data(twoTo52))
			op(subSD^packed, t, t, l.data(twoTo52))
			break
		}
		// Each half becomes the last bits of a float that is exact, and only
		// their sum is rounded.
		op(pick4, 14, p, l.data(lowHalf), 0xAA)
		op(shift8, 2, 15, in(p), 32)
		op(xorV, 15, 15, l.data(highHalf))
		op(subSD^packed, 15, 15, l.data(bothOf))
		op(addSD^packed, t, 15, in(14))
	}
	if x.Y == nil {
		if x.Op == ir.Xor {
			op(xorPD, t, p, l.data(same(255)))
		}
		return t
	}
	next := t
	if p == t {
		next++
	}
	var q arg
	if from, ok := l.near[last.N]; ok && last.Op == ir.Load {
		q = from
	} else {
		l.kept = append(l.kept, kept{first, p})
		q = in(l.word(last, next))
		l.kept = l.kept[:len(l.kept)-1]
	}
	switch x.Op {
	case ir.FLt:
		op(cmpSD^packed, t, p, q, 17)
	case ir.FLe:
		op(cmpSD^packed, t, p, q, 18)
	case ir.Lt, ir.Le:
		if q.reg == nothing {
			op(loadV, 15, nothing, q)
			q = in(15)
		}
		if x.Op == ir.Lt {
			op(over8, t, q.reg, in(p))
		} else {
			op(over8, t, p, q)
			op(xorV, t, t, l.data(same(255)))
		}
	case ir.Ult, ir.Ule:
		switch {
		case four && x.Op == ir.Ule:
			op(min4, 14, p, q)
			op(same4, t, 14, in(p))
		case four: // not q <= p
			op(min4, 14, p, q)
			op(same4, t, 14, q)
			op(xorV, t, t, l.data(same(255)))
		default:
			op(xorV, 14, p, l.data(signBits))
			op(loadV, 15, nothing, l.data(signBits))
			op(xorV, 15, 15, q)
			if x.Op == ir.Ult {
				op(over8, t, 15, in(14))
			} else {
				op(over8, t, 14, in(15))
				op(xorV, t, t, l.data(same(255)))
			}
		}
	case ir.Mul:
		if four {
			op(times4, t, p, q)
			break
		}
		if x.N > 0 {
			op(mul4, t, p, q)
			break
		}
		// The upper halves count for the upper half of the product alone.
		op(shift8, right, 14, in(p), 32)
		op(mul4, 14, 14, q)
		op(shift8, right, 15, q, 32)
		op(mul4, 15, 15, in(p))
		op(add8, 14, 14, in(15))
		op(shift8, left, 14, in(14), 32)
		op(mul4, t, p, q)
		op(add8, t, t, in(14))
	case ir.Add, ir.Sub, ir.Eq:
		if four {
			op(map[ir.Op]vop{ir.Add: add4, ir.Sub: sub4, ir.Eq: same4}[x.Op], t, p, q)
		} else {
			op(map[ir.Op]vop{ir.Add: add8, ir.Sub: sub8, ir.Eq: same8}[x.Op], t, p, q)
		}
	default:
		op(map[ir.Op]vop{ir.FAdd: addSD ^ packed, ir.FSub: subSD ^ packed, ir.FMul: mulSD ^ packed, ir.FDiv: divSD ^ packed, ir.And: andPD, ir.Or: orPD, ir.Xor: xorPD}[x.Op], t, p, q)
	}
	return t
}
