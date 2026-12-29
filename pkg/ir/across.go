package ir

import (
	"math/bits"
	"slices"
)

// Loops over numbers and floats run several rounds in one register. What a round
// computes does not depend on another round, but for sums and the like. Those are
// of whole numbers, whose sum modulo 2^64 is the same in every order, as are the
// largest of them and their bits joined. A sum of floats is not, so it takes what
// the rounds give one after the other. So each result is the same to the last bit.

// Shift of a Map or a Weave says how many bytes the elements have that its Lanes
// compute on, as a power of two.
const (
	halves = 2
	words  = 3
)

// across handles a loop that computes the elements of sequences, or joins what it
// computes to a sum, the largest number and the like.
func (n *induction) across() bool {
	count := n.counted()
	if count == nil || len(n.blocks) != 1 {
		return false
	}
	var stores []*Value
	place := map[*Value]int{}
	for i, v := range n.head.Values {
		place[v] = i
		if v.Op != Store {
			if v.ordered() {
				return false
			}
			continue
		}
		if len(v.Args) != 2 || v.Size != 8 && v.Size != 4 {
			return false
		}
		if d, ok := n.step(v.Args[1]); !ok || d != int64(v.Size) || slices.ContainsFunc(stores, func(s *Value) bool { return !separate(s.Args[1], v.Args[1]) }) {
			return false
		}
		stores = append(stores, v)
	}
	var state *Value
	var sums []*Value
	for _, p := range n.head.Phis {
		if p.State {
			if len(stores) == 0 || state != nil || n.next(p) != stores[len(stores)-1] {
				return false
			}
			state = p
		} else if _, ok := n.steps[p]; !ok {
			sums = append(sums, p)
		}
	}
	if len(stores)+len(sums) == 0 || len(stores)+len(sums) > 4 {
		return false
	}
	known := map[*Value]bool{}
	if state != nil {
		known[state] = true
	}
	for _, s := range stores {
		known[s] = true
	}
	for _, p := range sums {
		known[n.next(p)] = true
	}
	if !n.evenly(known) {
		return false
	}
	// lanes gives what the loop does with elements of one size at once.
	lay := func(shift int) (*lanes, []*Lane, []sum) {
		l := &lanes{induction: n, stores: stores, place: place, state: state, shift: shift}
		var all []*Lane
		var found []sum
		for _, s := range stores {
			x := l.written(s.Args[0], s.Size)
			if x == nil {
				return nil, nil, nil
			}
			all = append(all, x)
		}
		for _, p := range sums {
			s := l.sum(p)
			if s.lane == nil {
				return nil, nil, nil
			}
			all, found = append(all, s.lane), append(found, s)
		}
		for i := range all[1:] {
			all[i].More = all[i+1]
		}
		if !l.roomy(all[0]) || !l.pays(all[0]) {
			return nil, nil, nil
		}
		return l, all, found
	}
	l, all, found := lay(halves)
	if l == nil {
		l, all, found = lay(words)
	}
	if l == nil {
		return false
	}
	t := n.rounds(count)
	var more []*Value
	for _, s := range stores {
		to := n.start(s.Args[1])
		n.cur = n.before
		more = append(more, n.op(Add, to, n.num(s.Imm)))
	}
	for _, p := range sums {
		more = append(more, n.first(p))
	}
	op := Weave
	if len(all) == 1 && len(stores) == 1 {
		op = Map
	}
	v := l.launch(op, t, more, all[0])
	v.State, v.Shift = len(stores) > 0, l.shift
	results := map[*Value]*Value{}
	if state != nil {
		results[state] = v
	}
	for _, s := range stores {
		results[s] = v
	}
	for i, p := range sums {
		n.cur = n.before
		r := n.emit(Result, int64(i), v)
		if found[i].low != 0 {
			r = n.op(And, r, n.num(found[i].low))
		}
		results[n.next(p)] = r
	}
	n.leave(t, results)
	return true
}

// written gives a Lane for what goes to elements of so many bytes, or nil.
func (l *lanes) written(v *Value, size int) *Lane {
	var x *Lane
	switch {
	case l.shift == words:
		x = l.word(v)
	case size == 4:
		x, _ = l.half(v)
	}
	if x == nil {
		return nil
	}
	out := *x // the same element may go to several places
	if x.Op == Load {
		// As what a Load reads and what is stored may differ in size.
		out = Lane{Op: Or, X: x, Y: x}
		if x.size() == size && size == 1<<l.shift {
			out = *x
		}
	}
	out.Into, out.Size = Store, size
	if size == 1<<l.shift {
		out.Size = 0
	}
	return &out
}

// size is how many bytes a Load of a Lane over words reads.
func (x *Lane) size() int {
	if x.Size == 0 {
		return 8
	}
	return x.Size
}

// sum is what a loop does with one of its phis: it joins a Lane to it. If low is
// not 0, only those bits of the result are left after each round, which are the
// same if they are left at the end.
type sum struct {
	lane *Lane
	low  int64
}

func (l *lanes) sum(p *Value) (s sum) {
	if l.shift != words {
		return
	}
	v := l.next(p)
	if m := v.Args; v.Op == And && m[1].Op == Const && m[0].Op == Add && !l.outside(m[0]) {
		if _, ok := power(m[1].Imm + 1); ok && m[1].Imm > 0 {
			v, s.low = m[0], m[1].Imm
		}
	}
	into, x := l.joins(v, p)
	if x == nil || s.low != 0 && into != Add && into != Sub {
		return sum{}
	}
	out := *x
	if x.Op == Load || x.Op == Param || x.Op == Round {
		out = Lane{Op: Or, X: x, Y: x}
	}
	out.Into, out.Size = into, 0
	s.lane = &out
	return s
}

// joins reads v as something joined to p, which may be nothing in some rounds.
func (l *lanes) joins(v, p *Value) (Op, *Lane) {
	if l.outside(v) {
		return None, nil
	}
	switch v.Op {
	case Add, And, Or, Xor:
		parts, ok := l.apartFrom(v, p, v.Op, 8)
		if !ok || len(parts) == 0 {
			return None, nil
		}
		if len(parts) == 1 && v.Op == Add && isTruth(parts[0]) {
			// What is true is a word of ones, which is -1.
			if x := l.test(parts[0]); x != nil {
				return Sub, x
			}
		}
		var all *Lane
		for _, a := range parts {
			x := l.word(a)
			if x == nil {
				return None, nil
			}
			if all != nil {
				x = l.node(v.Op, all, x)
			}
			all = x
		}
		return v.Op, all
	case Sub:
		if v.Args[0] == p {
			return Sub, l.word(v.Args[1])
		}
	case FAdd, FSub:
		// The sum itself is as slow as ever.
		at := slices.Index(v.Args, p)
		if at < 0 || at == 1 && v.Op == FSub || v.Args[1-at] == p {
			return None, nil
		}
		if x := l.word(v.Args[1-at]); x != nil && x.slow() {
			return v.Op, x
		}
	case Select:
		c, x, y := v.Args[0], v.Args[1], v.Args[2]
		if x == p {
			x, y = y, x
		}
		if y != p || x == p {
			return None, nil
		}
		if a := c.Args; (c.Op == Lt || c.Op == Le || c.Op == Ult || c.Op == Ule) && (a[0] == p && a[1] == x || a[0] == x && a[1] == p) {
			// It takes the larger one if that is the right side of what is true, or
			// the left side of what is not.
			larger := (a[1] == x) == (v.Args[1] == x)
			signed := c.Op == Lt || c.Op == Le
			return map[[2]bool]Op{{true, true}: Lt, {true, false}: Ult, {false, true}: Le, {false, false}: Ule}[[2]bool{larger, signed}], l.word(x)
		}
		is := l.test(c)
		if is == nil {
			return None, nil
		}
		if v.Args[1] == p {
			is = l.not(is)
		}
		switch into, part := l.joins(x, p); into {
		case Add, Sub, Or, Xor:
			if part != nil { // nothing is a 0 for all of these
				return into, l.node(And, is, part)
			}
		}
	}
	return None, nil
}

// apartFrom gives the operands that a chain of one operation has besides p, which
// it has once.
func (l *lanes) apartFrom(v, p *Value, op Op, depth int) (parts []*Value, ok bool) {
	if v == p {
		return nil, true
	}
	if depth == 0 || v.Op != op || v.Size != 0 || l.outside(v) {
		return nil, false
	}
	for i, a := range v.Args {
		if parts, ok = l.apartFrom(a, p, op, depth-1); ok {
			return append(parts, v.Args[1-i]), true
		}
	}
	return nil, false
}

// slow says that a Lane has a step that takes much longer than a sum.
func (x *Lane) slow() (is bool) {
	x.visit(func(x *Lane) { is = is || x.Op == FDiv || x.Op == FSqrt })
	return is
}

// reads gives the Lane for a load, or nil. All rounds that run at once read before
// one of them writes, and those before them are done. So what a round reads must
// be what was there before the loop, but for an element that it writes itself.
func (l *lanes) reads(v *Value) *Lane {
	if len(v.Args) != 1 {
		return nil
	}
	if len(l.stores) == 0 && !l.outside(v.Mem) && !l.apart(v) {
		return nil
	}
	for _, s := range l.stores {
		if v.Args[0] == s.Args[1] && v.Imm == s.Imm && v.Size == s.Size {
			if l.place[s] < l.place[v] { // it is what was just written
				if l.shift == words && v.Size == 8 {
					return l.word(s.Args[0])
				}
				return nil
			}
		} else if !l.outside(v.Mem) && !separate(s.Args[1], v.Args[0]) {
			return nil
		}
	}
	d, ok := l.step(v.Args[0])
	switch {
	case ok && d == int64(v.Size):
	case ok && d == 0 && len(l.stores) > 0:
		// The loop writes elsewhere, so this is the same in each round.
		mem := v.Mem
		if !l.outside(mem) {
			if l.state == nil {
				return nil
			}
			mem = l.first(l.state)
		}
		from := l.start(v.Args[0])
		l.cur = l.before
		return l.param(l.load(v.Size, from, v.Imm, mem))
	default:
		return nil
	}
	at := slices.Index(l.bases, v)
	if at < 0 {
		at = len(l.bases)
		l.bases = append(l.bases, v)
	}
	out := &Lane{Op: Load, N: at}
	if v.Size < 8 {
		out.Size = v.Size
	}
	return out
}

func (l *lanes) param(v *Value) *Lane {
	at := slices.Index(l.params, v)
	if at < 0 {
		at = len(l.params)
		l.params = append(l.params, v)
	}
	return &Lane{Op: Param, N: at}
}

// not turns a Lane of truths around.
func (l *lanes) not(x *Lane) *Lane {
	if x.Op == Xor && x.Y == nil {
		return x.X
	}
	return l.node(Xor, x, nil)
}

// word turns a computation of eight bytes into a Lane, or gives nil.
func (l *lanes) word(v *Value) *Lane {
	if l.outside(v) {
		return l.param(v)
	}
	switch v.Op {
	case Load:
		return l.reads(v)
	case FAdd, FSub, FMul, FDiv, FNeg, FAbs, FSqrt, FFloor, FCeil, FMA:
		return l.lane(v, l.word)
	case FOf:
		x := l.lane(v, l.word)
		if s := l.span(v.Args[0], 8); x != nil && s.low >= 0 && s.high < 1<<52 {
			x.N = 1
		}
		return x
	case Phi:
		// It counts the rounds.
		if d, ok := l.step(v); !ok || d != 1 {
			return nil
		}
		round := l.node(Round, nil, nil)
		if from := l.start(v); !isConst(from, 0) {
			return l.node(Add, l.word(from), round)
		}
		return round
	case Add, Sub, And, Or, Xor:
		if v.Size == 0 {
			return l.lane(v, l.word)
		}
	case Mul:
		if v.Size == 0 {
			x := l.lane(v, l.word)
			if x != nil && l.isHalf(v.Args[0]) && l.isHalf(v.Args[1]) {
				if x.N = 1; l.isHalf(v) {
					x.N = 2
				}
			}
			return x
		}
	case Ones:
		return l.lane(v, l.word)
	case Shl, Shr:
		return l.shifted(v, l.word, 64)
	case AddShl:
		if x, y := l.word(v.Args[0]), l.word(v.Args[1]); v.Size == 0 && x != nil && y != nil {
			by := l.node(Shl, y, nil)
			by.N = int(v.Imm)
			return l.node(Add, x, by)
		}
	case Select:
		c := l.test(v.Args[0])
		x, y := l.word(v.Args[1]), l.word(v.Args[2])
		if c == nil || x == nil || y == nil {
			return nil
		}
		out := l.node(Select, c, x)
		out.Z = y
		return out
	}
	if v.Tests() {
		if x := l.test(v); x != nil {
			out := l.node(Shr, x, nil)
			out.N = 63
			return out
		}
	}
	return nil
}

func (l *lanes) shifted(v *Value, part func(*Value) *Lane, size int64) *Lane {
	if by := v.Args[1]; v.Size == 0 && by.Op == Const && by.Imm > 0 && by.Imm < size {
		if x := part(v.Args[0]); x != nil {
			out := l.node(v.Op, x, nil)
			out.N = int(by.Imm)
			return out
		}
	}
	return nil
}

// isHalf says that v itself shows to be from 0 to 2^32 - 1.
func isHalf(v *Value, depth int) bool {
	if depth == 0 {
		return false
	}
	is := func(i int) bool { return isHalf(v.Args[i], depth-1) }
	switch v.Op {
	case Const:
		return bits.Len64(uint64(v.Imm)) <= 32
	case Load:
		return v.Size <= 4 || v.Half
	case Param, Result:
		return v.Half
	case And:
		return is(0) || is(1)
	case Or, Xor:
		return is(0) && is(1)
	case Select:
		return is(1) && is(2)
	case Shr:
		return v.Size == 0 && (is(0) || v.Args[1].Op == Const && v.Args[1].Imm >= 32)
	}
	return isTruth(v)
}

// half gives the lower half of v, for elements of four bytes. It is all of v when
// exact.
func (l *lanes) half(v *Value) (lane *Lane, exact bool) {
	exact = l.isHalf(v)
	low := func(v *Value) *Lane { x, _ := l.half(v); return x }
	if l.outside(v) {
		return l.param(v), exact
	}
	switch v.Op {
	case Load:
		if v.Size == 4 {
			lane = l.reads(v)
		}
	case And:
		for i, a := range v.Args {
			if isConst(a, lowHalf) {
				return low(v.Args[1-i]), true
			}
		}
		lane = l.lane(v, low)
	case Add, Sub, Mul, Or, Xor:
		if v.Size == 0 {
			lane = l.lane(v, low)
		}
	case Shl:
		lane = l.shifted(v, low, 32)
	case Shr:
		if x, whole := l.half(v.Args[0]); x != nil && whole {
			lane = l.shifted(v, low, 32)
		}
	case Select:
		c, x, y := l.halfTest(v.Args[0]), low(v.Args[1]), low(v.Args[2])
		if c != nil && x != nil && y != nil {
			lane = l.node(Select, c, x)
			lane.Z = y
		}
	default:
		if v.Tests() {
			if x := l.halfTest(v); x != nil {
				lane = l.node(Shr, x, nil)
				lane.N = 31
			}
		}
	}
	return lane, exact
}

// halfTest is test for numbers of four bytes. None of them is negative.
func (l *lanes) halfTest(v *Value) *Lane {
	whole := func(v *Value) *Lane {
		if x, exact := l.half(v); exact {
			return x
		}
		return nil
	}
	return l.tests(v, whole, func(op Op) Op { return map[Op]Op{Lt: Ult, Le: Ule}[op] })
}

// test turns a comparison into a Lane whose words are all ones or zero.
func (l *lanes) test(v *Value) *Lane {
	if v.Op == FLt || v.Op == FLe {
		if l.outside(v) {
			return nil
		}
		return l.lane(v, l.word)
	}
	return l.tests(v, l.word, func(op Op) Op { return op })
}

func (l *lanes) tests(v *Value, part func(*Value) *Lane, as func(Op) Op) *Lane {
	if l.outside(v) {
		return nil
	}
	again := func(v *Value) *Lane {
		if l.shift == words {
			return l.test(v)
		}
		return l.halfTest(v)
	}
	switch v.Op {
	case Eq, Ne, Ult, Ule, Lt, Le:
		x := l.lane(v, part)
		switch {
		case x == nil:
		case v.Op == Ne:
			x.Op = Eq
			return l.not(x)
		case v.Op == Lt || v.Op == Le:
			x.Op = as(v.Op)
		}
		return x
	case And, Or:
		return l.lane(v, again)
	case Xor:
		if isConst(v.Args[1], 1) {
			if x := again(v.Args[0]); x != nil {
				return l.not(x)
			}
		}
	}
	return nil
}

func (l *lanes) lane(v *Value, part func(*Value) *Lane) *Lane {
	var parts [3]*Lane
	for i, a := range v.Args {
		if parts[i] = part(a); parts[i] == nil {
			return nil
		}
	}
	out := l.node(v.Op, parts[0], parts[1])
	out.Z = parts[2]
	return out
}

// pays says that the Lanes take less time than as many rounds one by one. That is so
// but for products of 64 bits, which processors have no instruction for.
func (l *lanes) pays(all *Lane) bool {
	steps, extra := len(l.bases)+2, 0
	for x := all; x != nil; x = x.More {
		steps++
		x.visit(func(x *Lane) {
			if x.X != nil {
				steps++
			}
			if x.Op == Mul && x.N == 0 && l.shift == words {
				extra += 7
			}
		})
	}
	return steps+extra <= steps*(l.limits.Reach>>l.shift)
}

func (l *lanes) roomy(all *Lane) bool {
	depth, counts, outs := 0, 0, 0
	joined := 0
	for x := all; x != nil; x = x.More {
		depth, counts = max(depth, x.Depth()), max(counts, x.counts())
		if outs++; x.Into != Store && x.Into != None {
			joined++
		}
	}
	return l.size <= 40 && max(depth, 1)+counts+joined+len(l.bases)+len(l.params) <= l.limits.Words && len(l.bases)+len(l.params) <= 8 && 1+outs+len(l.bases) <= l.limits.General
}

// counts is how many registers it takes to know the number of the round.
func (x *Lane) counts() int {
	if x.Counts() {
		return 2
	}
	return 0
}

// Counts says that a Lane needs the number of the round.
func (x *Lane) Counts() (is bool) {
	x.visit(func(x *Lane) { is = is || x.Op == Round })
	return is
}

// Reads is how many bytes a Lane over words reads at one of the addresses, or 0.
func (x *Lane) Reads(base int) (n int) {
	x.visit(func(y *Lane) {
		if y.Op == Load && y.N == base {
			if n = y.size(); y == x && x.Into != None {
				n = 8 // Size says how it is stored
			}
		}
	})
	return n
}

// Depth is how many registers a Lane over words needs on the way. Its second
// operand is computed after the first, and the third first.
func (x *Lane) Depth() int {
	leaf := func(x *Lane) bool { return x.Op == Load || x.Op == Param || x.Op == Round }
	switch {
	case leaf(x):
		return 0
	case x.Y == nil:
		return max(1, x.X.Depth())
	case x.Z != nil:
		return max(3, 1+x.Z.Depth(), 1+x.X.Depth(), 2+x.Y.Depth())
	}
	least := 1
	if x.Op == Mul {
		least = 3 // it is put together from products of halves
	}
	first := 1
	if leaf(x.X) {
		first = 0
	}
	return max(least, x.X.Depth(), first+x.Y.Depth())
}
