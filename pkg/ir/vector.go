package ir

import (
	"maps"
	"math"
	"slices"
)

// Loops over bytes run sixteen rounds at a time. Three kinds are known: those
// that look for a byte, those that write one byte for each they read, and
// those that add bytes up.
//
// This goes further than a compiler for C can, because of what proofs and the
// rules for views give. Sequences never overlap unless they are one, and what
// lies after the last element of a sequence is never of interest, so it may be
// overwritten as long as the memory is there.
//
// Reading is another matter, since a proof only says that an element exists where
// the loop comes to it. So what is read is memory that the rounds of the loop read
// for sure, or lies in one page with a byte that they read for sure, and the bytes
// read too much are not used. The end of a loop is no end of a list: a proof may
// know that the loop stops ahead of it. A list that another byte guards may be
// empty, so nothing of it is read before that byte has been looked at.

// Lane is a computation on sixteen bytes at once.
type Lane struct {
	Op   Op // Load, Param, Const, or an operation on X and Y
	X, Y *Lane
	Z    *Lane
	// Table says for In which bytes are meant. Its n-th byte has bit k set if
	// n + 16k is one of them.
	Table string
	// N is the constant, or which argument a Load reads from or a Param is. For a Mul
	// of words it is 1 if both fit into half a word, and 2 if the product does too, and for
	// an FOf 1 if the number is from 0 to 2^52 - 1.
	N int
	// Size is how many bytes the elements have that a Load reads, or that the
	// result of a whole Lane is stored as. 0 is as many as the Lane computes on.
	Size int
	// Into and More are for a Lane that is one of several in a Weave. Store puts
	// each result at the address that is its argument, which goes on by one
	// element in each round. Any other operation joins the result to what its
	// argument begins with, which gives a Result: Lt and Ult keep the larger of
	// two numbers, Le and Ule the smaller, and FAdd and FSub go by the order of
	// the rounds.
	Into Op
	More *Lane
}

// induction describes a loop whose rounds can be counted.
type induction struct {
	*builder
	*loop
	before *Block
	latch  *Block
	plain  bool // it is small and has no loops in it
	// steps says by how much each phi grows in a round.
	steps  map[*Value]int64
	copies map[*Value]*Value
	facts  map[*Value][]linear // what holds when the loop begins, by the values it is about
}

func (b *builder) vectorize() {
	if b.skips("vectorize") {
		return
	}
	for _, l := range b.nests() {
		b.rejoin(l)
	}
	done := map[*Block]bool{}
	for changed := true; changed; {
		changed = false
		for _, l := range b.nests() {
			if done[l.head] {
				continue
			}
			done[l.head] = true
			if n := b.induct(l); n != nil && (n.plain && (n.scan() || n.fill() || n.fold() || n.decimal() || n.across()) || n.sift()) {
				b.clean()
				changed = true
				break
			}
		}
	}
	b.renumber()
	b.clean()
	b.nests()
	b.flatten()
	b.hoist()
	b.renumber()
	b.clean()
	b.jam()
	b.renumber()
	b.clean()
	b.here = nil
}

// purpose is the statement that a loop is there for, which code that replaces
// the loop belongs to: one that writes to memory if there is any, and otherwise
// one other than the head of the loop.
func (b *builder) purpose(l *loop) *Place {
	var best *Place
	rank := 0
	for _, x := range b.Blocks {
		if !l.blocks[x] || x.Cold {
			continue
		}
		for _, v := range x.Values {
			r := 1
			switch {
			case v.Place == nil:
				continue
			case v.Op == Store || v.Op == Map || v.Op == Fold || v.Op == Weave:
				r = 3
			case x != l.head:
				r = 2
			}
			if r > rank {
				best, rank = v.Place, r
			}
		}
	}
	return best
}

// rejoin gives a loop one block where all its rounds end.
func (b *builder) rejoin(l *loop) {
	var ends, others []int
	for i, p := range l.head.Preds {
		// An empty block on the way back is of no use.
		for l.blocks[p] && p != l.head && len(p.Values)+len(p.Phis) == 0 && len(p.Preds) == 1 && len(p.Succs) == 1 {
			q := p.Preds[0]
			q.Succs[slices.Index(q.Succs, p)] = l.head
			l.head.Preds[i] = q
			p.Preds, p.Succs = nil, nil
			delete(l.blocks, p)
			p = q
		}
		if l.blocks[p] {
			ends = append(ends, i)
		} else {
			others = append(others, i)
		}
	}
	if len(ends) < 2 {
		return
	}
	x := b.block()
	x.sealed = true
	for _, i := range ends {
		p := l.head.Preds[i]
		x.Preds = append(x.Preds, p)
		p.Succs[slices.Index(p.Succs, l.head)] = x
	}
	x.Succs = []*Block{l.head}
	preds := []*Block{}
	for _, i := range others {
		preds = append(preds, l.head.Preds[i])
	}
	for _, p := range l.head.Phis {
		v := &Value{ID: b.id(), Op: Phi, State: p.State, Block: x}
		var args []*Value
		for _, i := range others {
			args = append(args, p.Args[i])
		}
		same := true
		for _, i := range ends {
			v.Args = append(v.Args, p.Args[i])
			same = same && p.Args[i] == p.Args[ends[0]]
		}
		if same {
			v = p.Args[ends[0]]
		} else {
			x.Phis = append(x.Phis, v)
		}
		p.Args = append(args, v)
	}
	l.head.Preds = append(preds, x)
}

// induct describes a loop that ends each round in one place.
func (b *builder) induct(l *loop) *induction {
	n := &induction{builder: b, loop: l, steps: map[*Value]int64{}, copies: map[*Value]*Value{}}
	if len(l.head.Preds) != 2 {
		return nil
	}
	n.plain = len(l.blocks) <= 24
	for x := range l.blocks {
		n.plain = n.plain && x.Depth == l.head.Depth
	}
	for _, p := range l.head.Preds {
		if l.blocks[p] {
			n.latch = p
		} else {
			n.before = p
		}
	}
	b.here = b.purpose(l)
	if n.latch == nil || n.before == nil || len(n.before.Succs) != 1 {
		return nil
	}
	n.lift()
	for _, p := range l.head.Phis {
		next := n.next(p)
		if d := n.distance(next, p, 0); d != nil {
			n.steps[p] = *d
		}
	}
	return n
}

// lift moves the constants of the loop ahead of it. What takes the place of the
// loop, or goes by it, uses them too, and they must have been made on every way
// there. hoist would do the same, but it can be left out.
func (n *induction) lift() {
	for _, x := range n.Blocks {
		if !n.blocks[x] {
			continue
		}
		x.Values = slices.DeleteFunc(x.Values, func(v *Value) bool {
			if v.Op != Const {
				return false
			}
			v.Block = n.before
			n.before.Values = append(n.before.Values, v)
			return true
		})
	}
}

func (n *induction) first(p *Value) *Value {
	return p.Args[slices.Index(n.head.Preds, n.before)]
}

func (n *induction) next(p *Value) *Value { return p.Args[slices.Index(n.head.Preds, n.latch)] }

// distance gives v - p when that is a constant.
func (n *induction) distance(v, p *Value, sum int64) *int64 {
	for v != p {
		if v.Op != Add || v.Args[1].Op != Const {
			return nil
		}
		sum += v.Args[1].Imm
		v = v.Args[0]
	}
	return &sum
}

func (n *induction) outside(v *Value) bool { return !n.blocks[v.Block] }

// step says by how much v grows in each round, if it does so evenly.
func (n *induction) step(v *Value) (int64, bool) {
	if n.outside(v) {
		return 0, true
	}
	if v.Op == Phi {
		d, ok := n.steps[v]
		return d, ok && v.Block == n.head
	}
	if v.Op != Add && v.Op != Sub && v.Op != Shl {
		return 0, false
	}
	x, ok := n.step(v.Args[0])
	y, ok2 := n.step(v.Args[1])
	switch {
	case !ok || !ok2:
		return 0, false
	case v.Op == Add:
		return x + y, true
	case v.Op == Sub:
		return x - y, true
	}
	return x << uint(v.Args[1].Imm), v.Args[1].Op == Const
}

// start gives ahead of the loop what v is in the first round.
func (n *induction) start(v *Value) *Value {
	if n.outside(v) {
		return v
	}
	if c := n.copies[v]; c != nil {
		return c
	}
	n.cur = n.before
	var c *Value
	if v.Op == Phi {
		c = n.first(v)
	} else {
		x, y := n.start(v.Args[0]), n.start(v.Args[1])
		n.cur = n.before
		c = n.op(v.Op, x, y)
	}
	n.copies[v] = c
	return c
}

// after gives what v is in the round that follows t others.
func (n *induction) after(v, t *Value) *Value {
	d, _ := n.step(v)
	return n.op(Add, n.start(v), n.op(Mul, t, n.num(d)))
}

// lanes turns what a round does with bytes into a Lane.
type lanes struct {
	*induction
	bases  []*Value // by address in the first round
	params []*Value
	checks []*Value // params that must turn out to be bytes
	size   int
	stored *Value // the root of what the loop writes

	// For elements of more than one byte: what the loop writes, where each value of a
	// round stands, the memory at the start of a round, and the size as Shift says it.
	stores []*Value
	place  map[*Value]int
	state  *Value
	shift  int
}

func (l *lanes) node(op Op, x, y *Lane) *Lane {
	l.size++
	return &Lane{Op: op, X: x, Y: y}
}

func constant(n int64) *Lane { return &Lane{Op: Const, N: int(n & 255)} }

// Limits say how far a processor goes with loops that work on several elements
// at once, and what else the code has to know of it.
type Limits struct {
	Reach   int  // the bytes that it computes at once
	Bytes   int  // how many registers a Lane over bytes may take
	Words   int  // the same for elements of eight bytes
	General int  // how many words a loop may keep apart from that, such as addresses
	Loose   bool // operations on floats give a NaN other bits than was promised
	// Without names the Passes to leave out.
	Without []string
	// Wrong has each function run after every pass, for tests, and gets what one of them changes.
	Wrong func(error)
}

// fits says that there are enough registers for all that body needs at once:
// its constants, its arguments, and what is computed on the way. The loop has
// so many words besides the addresses that it reads from, and counts in one more.
func (l *lanes) fits(body *Lane, words int) bool {
	constants := map[int]bool{}
	tables := 0
	var depth func(x *Lane) int
	depth = func(x *Lane) int {
		if x == nil || x.Op == Load || x.Op == Param {
			return 0
		}
		if x.Op == Const {
			constants[x.N] = true
			return 0
		}
		if x.Op == In {
			// It takes a table, and three more registers for all of them.
			constants[-1], constants[-2], constants[-3] = true, true, true
			tables++
		}
		return max(2, depth(x.X), 1+depth(x.Y), 2+depth(x.Z))
	}
	n := depth(body)
	return l.size <= 40 && n+tables+len(constants)+len(l.bases)+len(l.params) <= l.limits.Bytes && len(l.bases)+len(l.params) <= 8 && 1+words+len(l.bases) <= l.limits.General
}

func (v *Value) complete() bool {
	return v.Block.sealed && len(v.Args) > 0 && len(v.Args) == len(v.Block.Preds)
}

// isByte says that v is known to be from 0 to 255.
func isByte(v *Value) bool {
	switch v.Op {
	case Const:
		return v.Imm >= 0 && v.Imm < 256
	case Load:
		return v.Size == 1
	case Select:
		return isByte(v.Args[1]) && isByte(v.Args[2])
	case Phi:
		// While the code is being built, a phi may not have all of its values.
		return v.complete() && !slices.ContainsFunc(v.Args, func(a *Value) bool { return a.Op != Load && a.Op != Const || !isByte(a) })
	}
	return isTruth(v)
}

// byte gives the lowest 8 bits of v. It is all of v when exact.
func (l *lanes) byte(v *Value) (lane *Lane, exact bool) {
	if v.Op == Const {
		return constant(v.Imm), isByte(v)
	}
	if l.outside(v) {
		at := slices.Index(l.params, v)
		if at < 0 {
			at = len(l.params)
			l.params = append(l.params, v)
		}
		return &Lane{Op: Param, N: at}, isByte(v)
	}
	switch v.Op {
	case Load:
		if v.Size != 1 || len(v.Args) != 1 || !l.outside(v.Mem) && !l.apart(v) {
			return nil, false
		}
		if d, ok := l.step(v.Args[0]); !ok || d != 1 {
			return nil, false
		}
		at := len(l.bases)
		for i, b := range l.bases {
			if b == v {
				at = i
			}
		}
		if at == len(l.bases) {
			l.bases = append(l.bases, v)
		}
		l.size++
		return &Lane{Op: Load, N: at}, true
	case Add, Sub, And, Or, Xor:
		x, xe := l.byte(v.Args[0])
		y, ye := l.byte(v.Args[1])
		if x == nil || y == nil {
			return nil, false
		}
		return l.node(v.Op, x, y), xe && ye && (v.Op == And || v.Op == Or || v.Op == Xor)
	case Select:
		c := l.truth(v.Args[0])
		x, xe := l.byte(v.Args[1])
		y, ye := l.byte(v.Args[2])
		if c == nil || x == nil || y == nil {
			return nil, false
		}
		out := l.node(Select, c, x)
		out.Z = y
		return out, xe && ye
	}
	return nil, false
}

// exact gives a byte whose value matters as a whole. That a param is one is
// checked before the loop.
func (l *lanes) exact(v *Value) *Lane {
	x, ok := l.byte(v)
	if x == nil || ok {
		return x
	}
	if x.Op == Param {
		if !slices.Contains(l.checks, v) {
			l.checks = append(l.checks, v)
		}
		return x
	}
	return nil
}

// truth gives 255 where v is true and 0 where it is not.
func (l *lanes) truth(v *Value) *Lane {
	if l.outside(v) {
		return nil
	}
	switch v.Op {
	case In:
		x, s, _ := members(v)
		if x == nil {
			return nil
		}
		z := l.exact(x)
		if z == nil {
			return nil
		}
		table := make([]byte, 16)
		for i, in := range s[1:] {
			if in && i >= 128 {
				return nil
			} else if in {
				table[i&15] |= 1 << uint(i>>4)
			}
		}
		out := l.node(In, z, nil)
		out.Table = string(table)
		return out
	case And, Or:
		x, y := l.truth(v.Args[0]), l.truth(v.Args[1])
		if x == nil || y == nil {
			return nil
		}
		return l.node(v.Op, x, y)
	case Xor:
		if x := l.truth(v.Args[0]); x != nil && isConst(v.Args[1], 1) {
			return l.node(Xor, x, constant(255))
		}
	case Eq, Ne:
		x, y := l.exact(v.Args[0]), l.exact(v.Args[1])
		if x == nil || y == nil {
			return nil
		}
		if x = l.node(Eq, x, y); v.Op == Ne {
			return l.node(Xor, x, constant(255))
		}
		return x
	case Lt, Le, Ult, Ule:
		x, y := v.Args[0], v.Args[1]
		op := Ule
		if v.Op == Lt || v.Op == Ult {
			op = Ult
		}
		// low <= x and x <= low + width, as one comparison, or its opposite.
		if v.Op == Ule || v.Op == Ult {
			if v.Op == Ult {
				x, y = y, x
			}
			if x.Op == Add && x.Args[1].Op == Const && y.Op == Const {
				if low := -x.Args[1].Imm; low > 0 && y.Imm >= 0 && low+y.Imm < 256 {
					if z := l.exact(x.Args[0]); z != nil {
						in := l.node(Ule, l.node(Sub, z, constant(low)), constant(y.Imm))
						if v.Op == Ult {
							return l.node(Xor, in, constant(255))
						}
						return in
					}
				}
				return nil
			}
			x, y = v.Args[0], v.Args[1]
		}
		// A constant outside the bytes would lose its meaning.
		if (v.Op == Ult || v.Op == Ule) && (!isByte(x) || !isByte(y)) {
			return nil
		}
		p, q := l.exact(x), l.exact(y)
		if p == nil || q == nil {
			return nil
		}
		return l.node(op, p, q)
	}
	return nil
}

// bounds splits a condition into limits and what is left, if that is anything.
func (n *induction) bounds(v *Value) (limits []*Value, rest *Value) {
	if v.Op == And && !n.outside(v) {
		x, p := n.bounds(v.Args[0])
		y, q := n.bounds(v.Args[1])
		switch {
		case p == nil:
			return append(x, y...), q
		case q == nil:
			return append(x, y...), p
		}
		return nil, v
	}
	if (v.Op == Lt || v.Op == Le) && !n.outside(v) {
		x, ok := n.step(v.Args[0])
		y, ok2 := n.step(v.Args[1])
		if ok && ok2 && x-y == 1 {
			return []*Value{v}, nil
		}
	}
	return nil, v
}

// limit gives how many rounds v stays true, if it compares numbers that draw
// nearer to each other by one in each round.
func (n *induction) limit(v *Value) *Value {
	if v.Op != Lt && v.Op != Le || n.outside(v) {
		return nil
	}
	x, ok := n.step(v.Args[0])
	y, ok2 := n.step(v.Args[1])
	if !ok || !ok2 || x-y != 1 {
		return nil
	}
	p, q := n.start(v.Args[0]), n.start(v.Args[1])
	n.cur = n.before
	more := truth(v.Op == Le)
	large, small := n.differs(p, q, more)
	if end := n.span(q, 4); large && end.low >= 0 && end.high <= 1<<60 {
		// From so far below 0 the loop does not come to the limit anyway.
		p, large, small = n.emit(Select, 0, n.op(Lt, p, n.num(-farthest)), n.num(-farthest), p), false, false
	}
	t := n.op(Add, n.op(Sub, q, p), n.num(more))
	if !large && !small {
		return t
	}
	// A distance that does not fit is far, or none if q is the smaller one.
	begins := n.op(v.Op, p, q)
	if large {
		t = n.emit(Select, 0, n.op(And, begins, n.op(Le, t, n.num(0))), n.num(farthest), t)
	}
	if small {
		t = n.emit(Select, 0, begins, t, n.num(0))
	}
	return t
}

// farthest is more rounds than any loop comes to, and can be counted on from.
const farthest = 1 << 62

// differs says whether q - p, and so many more, may be too large for a word, or too small.
func (n *induction) differs(p, q *Value, more int64) (large, small bool) {
	x, y := n.span(p, 4), n.span(q, 4)
	large = y.high >= x.low && uint64(y.high)-uint64(x.low) > uint64(math.MaxInt64-more)
	if y.low < x.high && uint64(x.high)-uint64(y.low) > 1<<63 {
		// The loop often runs only because p is no larger than q, or than what comes behind it.
		c := linear{off: -1}
		c.add(p, 1)
		c.add(q, -1)
		small = !n.atMost0(c)
	}
	return large, small
}

func (n *induction) smaller(x, y *Value) *Value {
	if x == nil {
		return y
	}
	n.cur = n.before
	return n.emit(Select, 0, n.op(Lt, x, y), x, y)
}

// What a Scan knows of the bytes that it may read, as its Shift says. Without either, a
// byte is there if the rounds before it pass.
const (
	Guarded = 1 // one at some address may be missing where those at others end the search
	Covered = 2 // those of all rounds are there
)

// covered says that the bytes that b reads are there for as many rounds as one of the
// limits allows, and so many more, since it compares with the length of the same list.
func (n *induction) covered(b *Value, limits []*Value, more int64) bool {
	for _, v := range limits {
		for _, s := range n.lists {
			// The limit says x < y, or x <= y. If the place in the list is x + c, the byte
			// is in the list as long as c + y is its length at most.
			c := linear{off: b.Imm + truth(v.Op == Le) + more}
			c.add(b.Args[0], 1)
			c.add(s[0], -1)
			c.add(v.Args[0], -1)
			c.add(s[1], -1)
			if !slices.ContainsFunc(slices.Collect(maps.Keys(c.of)), func(v *Value) bool { return !n.outside(v) }) && n.below(c, find(v.Args[1])) {
				return true
			}
		}
	}
	return false
}

// below says that c and y are 0 at most together. The smaller of two numbers is it if one
// of them is.
func (n *induction) below(c linear, y *Value) bool {
	if y.Op == Select && y.Args[0].Op == Lt {
		if a, p, q := y.Args[0].Args, find(y.Args[1]), find(y.Args[2]); find(a[0]) == p && find(a[1]) == q {
			return n.below(c, p) || n.below(c, q)
		}
	}
	c.of = maps.Clone(c.of)
	c.add(y, 1)
	return n.atMost0(c)
}

// linear is a sum of values, each so many times, and a number. It is right modulo 2^64.
type linear struct {
	of    map[*Value]int64
	off   int64
	steps int // that it took, since a sum of sums can have any number of terms
	// Of two sums that are the same modulo 2^64, one can be 0 at most where the other is
	// not. That happens only with numbers so large that this says so.
	far bool
}

func (l *linear) add(v *Value, times int64) {
	v = find(v)
	l.steps++
	switch {
	case v.Op == Const:
		l.far = l.far || width(times)+width(v.Imm) > 52
		l.off += times * v.Imm
	case l.steps > 100:
		l.note(v, times)
	case v.Op == Add && v.Size == 0:
		l.add(v.Args[0], times)
		l.add(v.Args[1], times)
	case v.Op == Sub && v.Size == 0:
		l.add(v.Args[0], times)
		l.add(v.Args[1], -times)
	case v.Op == Shl && v.Size == 0 && find(v.Args[1]).Op == Const:
		l.shifted(v.Args[0], times, find(v.Args[1]).Imm)
	case v.Op == AddShl && v.Size == 0:
		l.add(v.Args[0], times)
		l.shifted(v.Args[1], times, v.Imm)
	default:
		l.note(v, times)
	}
}

func (l *linear) shifted(v *Value, times, by int64) {
	l.far = l.far || int64(width(times))+by > 52
	l.add(v, times<<uint(by))
}

func (l *linear) note(v *Value, times int64) {
	if l.of == nil {
		l.of = map[*Value]int64{}
	}
	if l.of[v] += times; l.of[v] == 0 {
		delete(l.of, v)
	}
}

// scan skips the rounds of a search that find nothing. The loop itself then
// starts at its last round, which leaves it in the right way.
func (n *induction) scan() bool {
	for x := range n.blocks {
		for _, v := range x.Values {
			if v.ordered() {
				return false
			}
		}
		if x != n.head && len(x.Phis) > 0 {
			return false
		}
	}
	for _, p := range n.head.Phis {
		if _, ok := n.steps[p]; !ok || p.State {
			return false
		}
	}
	l := &lanes{induction: n}
	var limits []*Value
	bad := false
	seen := 0
	// goes gives where a round that comes to x goes on to the next.
	always, never := constant(255), constant(0)
	// sure holds the blocks that a round comes to whatever the bytes are.
	sure := map[*Block]bool{}
	var asking []*Block // for the limits
	var goes func(x *Block, certain bool) *Lane
	goes = func(x *Block, certain bool) *Lane {
		if seen++; seen > 64 {
			bad = true
		}
		if bad || !n.blocks[x] {
			return never
		}
		sure[x] = sure[x] || certain
		if certain && len(x.Succs) == 2 {
			_, rest := n.bounds(x.If)
			certain = rest == nil
		}
		to := func(i int) *Lane {
			if x.Succs[i] == n.head {
				return always
			}
			return goes(x.Succs[i], certain)
		}
		if len(x.Succs) == 1 {
			return to(0)
		}
		if len(x.Succs) == 0 {
			return never
		}
		yes, no := to(0), to(1)
		if yes == no {
			return yes
		}
		given := x.If
		if no == never {
			var more []*Value
			if more, given = n.bounds(x.If); len(more) > 0 {
				limits, asking = append(limits, more...), append(asking, x)
			}
			if given == nil {
				return yes
			}
		}
		c := l.truth(given)
		if c == nil {
			bad = true
			return never
		}
		switch {
		case yes == always && no == never:
			return c
		case no == never:
			return l.node(And, c, yes)
		case yes == never:
			c = l.node(Xor, c, constant(255))
			if no == always {
				return c
			}
			return l.node(And, c, no)
		case yes == always:
			return l.node(Or, c, no)
		}
		out := l.node(Select, c, yes)
		out.Z = no
		return out
	}
	body := goes(n.head, true)
	if bad || len(l.bases) == 0 || len(limits) == 0 || !l.fits(body, 2) || body == always || body == never {
		return false
	}
	guarded := false
	for _, b := range l.bases {
		if sure[b.Block] {
			continue
		}
		// The bytes before may say that there is nothing to read.
		if guarded = true; !slices.ContainsFunc(l.bases, func(a *Value) bool { return sure[a.Block] && beside(a, b) }) {
			return false
		}
	}
	var t *Value
	for _, v := range limits {
		t = n.smaller(t, n.limit(v))
	}
	t = l.checked(t)
	skip := l.launch(Scan, t, nil, body)
	if guarded {
		skip.Shift = Guarded
	} else if !slices.ContainsFunc(l.bases, func(b *Value) bool { return !n.covered(b, limits, 0) }) {
		skip.Shift = Covered
	}
	for _, p := range n.head.Phis {
		p.Args[slices.Index(n.head.Preds, n.before)] = n.after(p, skip)
	}
	// A limit that a round can go on without asking for ends the search, but not the loop.
	ends := !slices.ContainsFunc(asking, n.around)
	if ends && skip.Shift != Guarded && len(l.checks) == 0 {
		n.once()
	}
	return true
}

// around says that a round can go on to the next without coming to x.
func (n *induction) around(x *Block) bool {
	seen := map[*Block]bool{x: true}
	var goes func(y *Block) bool
	goes = func(y *Block) bool {
		if seen[y] || !n.blocks[y] {
			return false
		}
		seen[y] = true
		return slices.ContainsFunc(y.Succs, func(z *Block) bool { return z == n.head || goes(z) })
	}
	return goes(n.head)
}

// beside says that two loads read bytes so near to each other that the sixteen
// from each on have one in common. If both of these pieces are in one page each,
// it is the same one.
func beside(a, b *Value) bool {
	p, m := address(a, 0)
	q, n := address(b, 0)
	return slices.Equal(p, q) && m-n < 16 && n-m < 16
}

// once takes away the way back from a loop that is left in its first round.
func (n *induction) once() {
	dead := map[*Block]bool{n.head: true}
	all := func(x *Block) bool {
		return !slices.ContainsFunc(x.Succs, func(s *Block) bool { return !dead[s] })
	}
	for changed := true; changed; {
		changed = false
		for x := range n.blocks {
			if !dead[x] && len(x.Succs) > 0 && all(x) {
				dead[x], changed = true, true
			}
		}
	}
	for x := range n.blocks {
		if x.If == nil || x != n.head && dead[x] || all(x) {
			continue
		}
		for i, s := range x.Succs {
			if dead[s] {
				x.If, x.Succs = nil, []*Block{x.Succs[1-i]}
				s.cut(x, 0)
				break
			}
		}
	}
}

// checked gives no rounds at all when a param is no byte.
func (l *lanes) checked(t *Value) *Value {
	l.cur = l.before
	for _, v := range l.checks {
		t = l.emit(Select, 0, l.op(Ule, v, l.num(255)), t, l.num(0))
	}
	return t
}

func (l *lanes) launch(op Op, t *Value, more []*Value, body *Lane) *Value {
	args := append([]*Value{t}, more...)
	for _, b := range l.bases {
		a := l.start(b.Args[0])
		l.cur = l.before
		args = append(args, l.op(Add, a, l.num(b.Imm)))
	}
	args = append(args, l.params...)
	l.cur = l.before
	v := l.emit(op, int64(len(more)), args...)
	v.Lane, v.Size = body, len(l.bases)
	return v
}

// root gives where the memory that an address points into comes from.
func root(v *Value, seen map[*Value]bool) {
	if v = find(v); seen[v] {
		return
	}
	seen[v] = true
	switch v.Op {
	case Add, AddShl:
		root(v.Args[0], seen)
	case Phi:
		for _, a := range v.Args {
			root(a, seen)
		}
	case Result:
		if v.Args[0].Op == Grow && v.Imm == 0 {
			root(v.Args[0].Args[0], seen)
		}
	}
}

// apart says that a load reads other memory than the loop writes. Views of a
// sequence end when it changes, so what the load reads is the same memory only
// if its address was made from that of the sequence.
func (l *lanes) apart(v *Value) bool {
	if l.stored == nil {
		return false
	}
	return separate(l.stored, v.Args[0])
}

func separate(p, q *Value) bool {
	ps, qs := map[*Value]bool{}, map[*Value]bool{}
	root(p, ps)
	root(q, qs)
	for x := range ps {
		for y := range qs {
			if x == y && x.Op != Const {
				return false
			}
			// Two sequences that are elements of others may be the same one,
			// unless they are different parts of one element.
			if x.Op == Load && y.Op == Load && (find(x.Args[0]) != find(y.Args[0]) || x.Imm == y.Imm) && !separate(x.Args[0], y.Args[0]) {
				return false
			}
		}
	}
	return true
}

// rounds gives how often a loop runs that goes on while v is true.
func (n *induction) rounds(v *Value) *Value {
	t := n.limit(v)
	return n.op(Add, n.emit(Select, 0, n.op(Lt, t, n.num(0)), n.num(0), t), n.num(1))
}

// counted gives the condition at the end of a loop with no other way out.
func (n *induction) counted() *Value {
	for x := range n.blocks {
		for _, s := range x.Succs {
			if !n.blocks[s] && x != n.latch {
				return nil
			}
		}
	}
	v := n.latch.If
	if v == nil || n.latch.Succs[0] != n.head || v.Op != Lt && v.Op != Le || n.outside(v) {
		return nil
	}
	x, ok := n.step(v.Args[0])
	y, ok2 := n.step(v.Args[1])
	if !ok || !ok2 || x-y != 1 {
		return nil
	}
	return v
}

// leave replaces a loop by what comes after it, for t rounds. Everything that
// is used later must grow evenly, or be in known.
func (n *induction) leave(t *Value, known map[*Value]*Value) {
	exit := n.latch.Succs[1]
	n.cur = n.before
	last := n.op(Sub, t, n.num(1))
	swap := func(v *Value) *Value {
		if n.outside(v) {
			return v
		}
		if w := known[v]; w != nil {
			return w
		}
		w := n.after(v, last)
		known[v] = w
		return w
	}
	n.usedLater(func(v *Value, set func(*Value)) { set(swap(v)) })
	for _, x := range n.Blocks {
		for _, f := range x.facts {
			for i, t := range f.of {
				v := find(t.v)
				if _, even := n.step(v); !n.blocks[x] && !v.State && (even || known[v] != nil) {
					f.of[i].v = swap(v)
				}
			}
		}
	}
	at := slices.Index(exit.Preds, n.latch)
	exit.Preds[at] = n.before
	n.before.Succs = []*Block{exit}
	n.latch.Succs, n.latch.If = []*Block{n.head}, nil
}

// usedLater visits the uses of what the loop computes outside of it.
func (n *induction) usedLater(visit func(v *Value, set func(*Value))) {
	for _, x := range n.Blocks {
		if n.blocks[x] {
			continue
		}
		use := func(at []*Value) {
			for i, a := range at {
				if a = find(a); !n.outside(a) {
					visit(a, func(w *Value) { at[i] = w })
				}
			}
		}
		for _, v := range x.Phis {
			use(v.Args)
		}
		for _, v := range x.Values {
			use(v.Args)
			if v.Mem != nil && !n.outside(find(v.Mem)) {
				visit(find(v.Mem), func(w *Value) { v.Mem = w })
			}
		}
		use(x.Out)
		if x.If != nil && !n.outside(find(x.If)) {
			visit(find(x.If), func(w *Value) { x.If = w })
		}
	}
}

// evenly says that all that is used later grows evenly or is in known.
func (n *induction) evenly(known map[*Value]bool) bool {
	ok := true
	n.usedLater(func(v *Value, _ func(*Value)) {
		if _, even := n.step(v); !even && !known[v] || v.State && !known[v] {
			ok = false
		}
	})
	return ok
}

// fill handles a loop that appends one element for each round.
func (n *induction) fill() bool {
	count := n.counted()
	if count == nil {
		return false
	}
	var grow, store *Value
	for x := range n.blocks {
		for _, v := range x.Values {
			switch {
			case v.Op == Grow && grow == nil:
				grow = v
			case v.Op == Store && store == nil:
				store = v
			case v.Op == Result && v.Args[0].Op == Grow:
			case v.ordered():
				return false
			}
		}
	}
	if grow == nil || store == nil || len(store.Args) != 2 || !store.Block.dominates(n.latch) {
		return false
	}
	// The memory and its room change only by growing, and the length by one.
	test := grow.Block.Preds[0]
	if len(grow.Block.Preds) != 1 || len(grow.Block.Succs) != 1 || test.If == nil || len(test.Succs) != 2 {
		return false
	}
	join := grow.Block.Succs[0]
	if test.Succs[0] != join && !(len(test.Succs[0].Values) == 0 && len(test.Succs[0].Succs) == 1 && test.Succs[0].Succs[0] == join) {
		return false
	}
	ptr, length, room, need := grow.Args[0], grow.Args[1], grow.Args[2], grow.Args[3]
	if ptr.Op != Phi || room.Op != Phi || ptr.Block != n.head || room.Block != n.head || test.If.Op != Le || test.If.Args[0] != need || test.If.Args[1] != room {
		return false
	}
	if d, ok := n.step(length); !ok || d != 1 {
		return false
	}
	if d := n.distance(need, length, 0); d == nil || *d != 1 {
		return false
	}
	merged := func(p *Value, result int64) *Value {
		v := n.next(p)
		if v.Op != Phi || v.Block != join || len(v.Args) != 2 || !slices.Contains(v.Args, p) {
			return nil
		}
		for _, a := range v.Args {
			if a != p && !(a.Op == Result && a.Args[0] == grow && a.Imm == result) {
				return nil
			}
		}
		return v
	}
	now, wide := merged(ptr, 0), merged(room, 1)
	if now == nil || wide == nil {
		return false
	}
	// The element goes to the end of the sequence.
	stride := grow.Imm
	if store.Imm != 0 || int64(store.Size) != stride {
		return false
	}
	at := store.Args[1]
	if at.Op != Add || at.Args[0] != now {
		return false
	}
	offset := at.Args[1]
	if stride > 1 {
		if s, ok := power(stride); !ok || offset.Op != Shl || !isConst(offset.Args[1], s) {
			return false
		}
		offset = offset.Args[0]
	}
	if offset != length {
		return false
	}
	l := &lanes{induction: n, stored: ptr, shift: words}
	var body *Lane
	same := n.outside(store.Args[0])
	switch {
	case same:
		body = constant(0)
	case stride == 1:
		body, _ = l.byte(store.Args[0])
	case stride == 4:
		l.shift = halves
		if body = l.written(store.Args[0], 4); body == nil || !l.roomy(body) {
			l = &lanes{induction: n, stored: ptr, shift: words}
			body = l.written(store.Args[0], 4)
		}
	case stride == 8:
		body = l.written(store.Args[0], 8)
	}
	many := stride == 4 || stride == 8
	state := map[*Value]bool{store: true, now: true, wide: true}
	var phi *Value
	for _, p := range n.head.Phis {
		if p.State && n.next(p) == store {
			phi = p
			state[p] = true
		} else if _, ok := n.steps[p]; !ok && p != ptr && p != room {
			return false
		}
	}
	if body == nil || len(l.checks) > 0 || !many && !l.fits(body, 2) || !same && many && !(l.roomy(body) && l.pays(body)) || !n.evenly(state) {
		return false
	}
	if grow.Held != nil && slices.ContainsFunc(grow.Args[grow.Held.From:], func(v *Value) bool {
		_, even := n.step(v)
		return !even && v != ptr && v != room
	}) {
		return false
	}
	t := n.rounds(count)
	// Make room for all rounds at once, and for a map writing a little too
	// much. A fill writes no more than its rounds.
	first := n.start(length)
	n.cur = n.before
	all := n.op(Add, first, t)
	if !same {
		all = n.op(Add, all, n.num(int64(n.limits.Reach)/min(stride, 8)))
	}
	p0, r0 := n.first(ptr), n.first(room)
	given := []*Value{p0, first, r0, all}
	if grow.Held != nil {
		// What the function held in the loop is as it was ahead of the first round.
		for _, v := range grow.Args[grow.Held.From:] {
			switch {
			case v == ptr:
				v = p0
			case v == room:
				v = r0
			case !n.outside(v):
				v = n.start(v)
			}
			given = append(given, v)
		}
		n.cur = n.before
	}
	x, more, y := n.before, n.block(), n.block()
	more.sealed, y.sealed, more.Cold = true, true, true
	x.Succs = nil
	n.branch(n.op(Le, all, r0), y, more)
	n.cur = more
	g := n.emit(Grow, stride, given...)
	g.Held = grow.Held
	p1, r1 := n.emit(Result, 0, g), n.emit(Result, 1, g)
	n.jump(y)
	n.cur = y
	p, r := &Value{ID: n.id(), Op: Phi, Block: y}, &Value{ID: n.id(), Op: Phi, Block: y}
	for _, z := range y.Preds {
		if z == more {
			p.Args, r.Args = append(p.Args, p1), append(r.Args, r1)
		} else {
			p.Args, r.Args = append(p.Args, p0), append(r.Args, r0)
		}
	}
	y.Phis = []*Value{p, r}
	link(y, n.head)
	n.head.Preds[slices.Index(n.head.Preds[:len(n.head.Preds)-1], x)] = y
	n.head.Preds = n.head.Preds[:len(n.head.Preds)-1]
	n.before = y
	n.cur = y
	scale, _ := power(stride)
	to := n.op(Add, p, n.op(Shl, first, n.num(scale)))
	var v *Value
	if !same {
		v = l.launch(Map, t, []*Value{to}, body)
		if many {
			v.Shift = l.shift
		}
	} else {
		v = n.emit(Fill, stride, t, to, store.Args[0])
	}
	v.State = true
	n.leave(t, map[*Value]*Value{store: v, now: p, wide: r, ptr: p, room: r, phi: v})
	return true
}

// fold handles a loop that adds up bytes, and perhaps the sums themselves.
func (n *induction) fold() bool {
	count := n.counted()
	if count == nil || len(n.blocks) != 1 {
		return false
	}
	for _, v := range n.head.Values {
		if v.ordered() {
			return false
		}
	}
	var one, two *Value
	var part *Value
	for _, p := range n.head.Phis {
		if _, ok := n.steps[p]; ok {
			continue
		}
		v := n.next(p)
		if v.Op != Add {
			return false
		}
		x, y := v.Args[0], v.Args[1]
		if y == p {
			x, y = y, x
		}
		switch {
		case x != p:
			return false
		case y.Op == Add && n.blocks[y.Block]:
			if two != nil {
				return false
			}
			two = p
		default:
			if one != nil {
				return false
			}
			one, part = p, y
		}
	}
	if one == nil {
		return false
	}
	zero := (*Value)(nil)
	if two != nil {
		if v := n.next(two); v.Args[0] != n.next(one) && v.Args[1] != n.next(one) {
			return false
		}
		zero = n.first(two)
	}
	l := &lanes{induction: n}
	var body *Lane
	if part.Op == Load || part.Op == Select {
		var ok bool
		if body, ok = l.byte(part); !ok {
			return false
		}
	} else if body = l.truth(part); body != nil {
		body = l.node(And, body, constant(1))
	}
	known := map[*Value]bool{n.next(one): true}
	if two != nil {
		known[n.next(two)] = true
	}
	if body == nil || len(l.bases) == 0 || len(l.checks) > 0 || !l.fits(body, 3) || !n.evenly(known) {
		return false
	}
	t := n.rounds(count)
	if zero == nil {
		n.cur = n.before
		zero = n.num(0)
	}
	v := l.launch(Fold, t, []*Value{n.first(one), zero}, body)
	n.cur = n.before
	results := map[*Value]*Value{n.next(one): n.emit(Result, 0, v)}
	if two != nil {
		results[n.next(two)] = n.emit(Result, 1, v)
		v.Shift = 1
	}
	n.leave(t, results)
	return true
}
