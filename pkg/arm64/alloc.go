package arm64

import (
	"math"
	"slices"

	"github.com/saru-lang/saru/pkg/ir"
)

// Registers x0 to x14 are free to use, and what a function does to them is
// known to its callers. A function keeps x19 to x27 and x29 as it found them.
// x15 to x17 hold values that have no register while they are used, x28
// points at the state of the heap, and x18 belongs to the system.
var (
	quick = []reg{8, 9, 10, 11, 12, 13, 14, 7, 6, 5, 4, 3, 2, 1, 0}
	kept  = []reg{19, 20, 21, 22, 23, 24, 25, 26, 27, 29}
)

// Floats live in vector registers. As the place of a value, v0 is number 32,
// and so on. No function keeps them for its caller. v13 to v15 hold floats that
// have no register while they are used, and those from firstPin on may be taken
// by constants.
const (
	vector  reg = 32
	scratch reg = vector + 13
)

// floats lists the registers for floats, given how many constants have one.
func floats(pinned int) (out []reg) {
	for r := range reg(32) {
		if r < 13 || int(r) >= firstPin+pinned {
			out = append(out, vector+r)
		}
	}
	return out
}

type regs uint64

func (s regs) has(r reg) bool { return s>>r&1 != 0 }
func set(rs ...reg) (s regs) {
	for _, r := range rs {
		s |= 1 << r
	}
	return s
}

var (
	allVectors = regs(1<<32-1) << vector
	anything   = set(quick...) | allVectors
)

func first(n int) regs { return regs(1)<<n - 1 }

// span is a half-open range of positions in the code.
type span struct{ from, to int }

// life is where a value, or several that share a place, must be kept.
type life struct {
	spans  []span
	cost   float64
	hints  []reg
	float  bool
	reg    reg // none when it has a slot
	slot   int
	parent *life
	value  *ir.Value
}

const none reg = 255

func (l *life) root() *life {
	for l.parent != nil {
		l = l.parent
	}
	return l
}

func overlap(a, b []span) bool {
	for i, j := 0, 0; i < len(a) && j < len(b); {
		switch {
		case a[i].to <= b[j].from:
			i++
		case b[j].to <= a[i].from:
			j++
		default:
			return true
		}
	}
	return false
}

func merge(a, b []span) []span {
	out := append(slices.Clone(a), b...)
	slices.SortFunc(out, func(x, y span) int { return x.from - y.from })
	n := 0
	if len(out) == 0 {
		return nil
	}
	for _, s := range out[1:] {
		if s.from <= out[n].to {
			out[n].to = max(out[n].to, s.to)
		} else {
			n++
			out[n] = s
		}
	}
	return out[:n+1]
}

// allocation says where the values of a function are.
type allocation struct {
	f       *ir.Func
	lives   map[*ir.Value]*life
	fused   map[*ir.Value]bool
	results map[*ir.Value][]*ir.Value
	slots   int
	used    regs
	leaf    bool
	floats  map[*ir.Value]bool
	quickly []reg // the registers for floats
}

// constant says that an operand is part of the instruction.
func constant(v *ir.Value, at int) bool {
	a := v.Args[at]
	if a.Op != ir.Const {
		return false
	}
	n := a.Imm
	small := n > -4096 && n < 4096
	switch v.Op {
	case ir.Add, ir.Eq, ir.Ne, ir.Lt, ir.Le, ir.Ult, ir.Ule:
		return at == 1 && (small || v.Op == ir.Add && n > 0 && n&4095 == 0 && n>>12 < 4096) ||
			at == 0 && n == 0
	case ir.Shl, ir.Shr:
		return at == 1
	case ir.And, ir.Or, ir.Xor:
		_, ok := bitmask(uint64(n))
		return at == 1 && ok
	case ir.Store:
		return at == 0 && n == 0
	case ir.Select:
		return at > 0 && n == 0
	case ir.Sub, ir.Neg:
		return n == 0
	case ir.Call, ir.Alloc, ir.Free, ir.Grow, ir.Same, ir.Digest, ir.Copy, ir.Phi, ir.Scan, ir.Map, ir.Fill, ir.Fold, ir.Decimal, ir.Mask, ir.Machine:
		return true
	}
	return false
}

func (a *allocation) placed(v *ir.Value) bool { return !v.State && v.Op != ir.Start && !a.fused[v] }

// reads lists the values that must be in place for v to run.
func (a *allocation) reads(v *ir.Value, visit func(*ir.Value)) {
	for i, x := range v.Args {
		if v.Op == ir.Result || constant(v, i) {
			continue
		}
		if a.fused[x] {
			a.reads(x, visit)
		} else if a.placed(x) {
			visit(x)
		}
	}
}

// ends lists what the end of a block uses: the condition or the words that go
// to the caller or to the phis that follow.
func (a *allocation) ends(b *ir.Block, visit func(*ir.Value)) {
	if b.If != nil {
		if a.fused[b.If] {
			a.reads(b.If, visit)
		} else {
			visit(b.If)
		}
	}
	for _, v := range b.Out {
		if v.Op != ir.Const && a.placed(v) {
			visit(v)
		}
	}
	for _, s := range b.Succs {
		at := slices.Index(s.Preds, b)
		for _, p := range s.Phis {
			if v := p.Args[at]; a.placed(p) && v.Op != ir.Const && a.placed(v) {
				visit(v)
			}
		}
	}
}

// harm gives the registers that an instruction may change on its way.
func harm(v *ir.Value, known func(string) regs) regs {
	switch v.Op {
	case ir.Call:
		return known(v.Sym) | first(len(v.Args))
	case ir.Alloc, ir.Free:
		return first(4)
	case ir.Copy:
		if small(v) {
			return 0
		}
		return first(4) | allVectors
	case ir.Same, ir.Grow:
		if v.Op == ir.Same && small(v) {
			return set(vector + 12)
		}
		return first(5) | allVectors
	case ir.Digest:
		return first(6) | allVectors
	case ir.Scan, ir.Map, ir.Fill, ir.Fold, ir.Decimal, ir.Mask:
		return first(len(v.Args)+2) | allVectors
	case ir.Machine:
		if atomic(v) {
			return first(6)
		}
	}
	return 0
}

// small says that a copy or comparison is done in place.
func small(v *ir.Value) bool {
	n := v.Args[2]
	return n.Op == ir.Const && n.Imm <= 16
}

func allocate(f *ir.Func, known func(string) regs, floats []reg) *allocation {
	a := &allocation{f: f, lives: map[*ir.Value]*life{}, fused: map[*ir.Value]bool{}, results: map[*ir.Value][]*ir.Value{}, leaf: true, quickly: floats}
	a.classify()
	a.fuse()
	// The code is walked backwards to find where each value is still needed.
	starts := make([]int, len(f.Blocks)+1)
	for i, b := range f.Blocks {
		starts[i+1] = starts[i] + 2*len(b.Values) + 4
		for _, v := range b.Values {
			if v.Op == ir.Result {
				a.results[v.Args[0]] = append(a.results[v.Args[0]], v)
			}
		}
	}
	entering := make([]map[*ir.Value]bool, len(f.Blocks))
	for i := range entering {
		entering[i] = map[*ir.Value]bool{}
	}
	need := func(v *ir.Value) *life {
		l := a.lives[v]
		if l == nil {
			l = &life{value: v, reg: none, float: a.floats[v]}
			a.lives[v] = l
		}
		return l
	}
	leaving := func(i int) map[*ir.Value]bool {
		live := map[*ir.Value]bool{}
		for _, s := range f.Blocks[i].Succs {
			for v := range entering[s.Order()] {
				live[v] = true
			}
		}
		return live
	}
	for changed := true; changed; {
		changed = false
		for i := len(f.Blocks) - 1; i >= 0; i-- {
			b := f.Blocks[i]
			live := leaving(i)
			a.ends(b, func(v *ir.Value) { live[v] = true })
			for k := len(b.Values) - 1; k >= 0; k-- {
				delete(live, b.Values[k])
				a.reads(b.Values[k], func(v *ir.Value) { live[v] = true })
			}
			for _, p := range b.Phis {
				delete(live, p)
			}
			if len(live) != len(entering[i]) {
				entering[i], changed = live, true
			}
		}
	}
	fixed := map[reg][]span{}
	for i, b := range f.Blocks {
		weight := math.Pow(10, float64(min(b.Depth, 6)))
		if b.Cold {
			weight = 0.01
		}
		end := map[*ir.Value]int{}
		for v := range leaving(i) {
			end[v] = starts[i+1]
		}
		use := func(v *ir.Value, at int) {
			if _, ok := end[v]; !ok {
				end[v] = at
			}
			need(v).cost += weight
		}
		close := func(v *ir.Value, at int) {
			if !a.placed(v) {
				return
			}
			if to, ok := end[v]; ok {
				l := need(v)
				l.spans = append(l.spans, span{at, max(to, at+1)})
				l.cost += weight
				delete(end, v)
			}
		}
		// A value that goes to a phi is needed until the block is left.
		a.ends(b, func(v *ir.Value) { use(v, starts[i+1]) })
		for k := len(b.Values) - 1; k >= 0; k-- {
			v := b.Values[k]
			at := starts[i] + 2*k + 2
			switch v.Op {
			case ir.Result:
				continue
			case ir.Param:
				close(v, 0)
				continue
			case ir.Call, ir.Alloc, ir.Free, ir.Grow, ir.Copy, ir.Same, ir.Digest, ir.Scan, ir.Map, ir.Fill, ir.Fold, ir.Decimal, ir.Mask, ir.Machine:
				for _, r := range a.results[v] {
					close(r, at+1)
				}
				bad := harm(v, known)
				a.leaf = a.leaf && ((v.Op == ir.Copy || v.Op == ir.Same) && small(v) || v.Op >= ir.Scan && v.Op <= ir.Mask || v.Op == ir.Machine)
				for r := range reg(64) {
					if bad.has(r) {
						fixed[r] = append(fixed[r], span{at, at + 1})
					}
				}
			}
			close(v, at+1)
			a.reads(v, func(x *ir.Value) { use(x, at) })
		}
		for _, p := range b.Phis {
			close(p, starts[i])
		}
		for v, to := range end {
			l := need(v)
			l.spans = append(l.spans, span{starts[i], to})
		}
	}
	for r := range fixed {
		slices.SortFunc(fixed[r], func(x, y span) int { return x.from - y.from })
	}
	a.share()
	a.hint()
	a.color(fixed)
	return a
}

// classify finds the values that are best kept in the registers of floats:
// results of float instructions, and what only those need.
func (a *allocation) classify() {
	a.floats = map[*ir.Value]bool{}
	for changed := true; changed; {
		changed = false
		wanted, elsewhere := map[*ir.Value]bool{}, map[*ir.Value]bool{}
		for _, b := range a.f.Blocks {
			for _, v := range b.Phis {
				for _, x := range v.Args {
					if a.floats[v] {
						wanted[x] = true
					}
				}
			}
			for _, v := range b.Values {
				for i, x := range v.Args {
					switch {
					case v.TakesFloats() || v.Op == ir.Select && i > 0 && a.floats[v]:
						wanted[x] = true
					case v.Op == ir.Select && i > 0 || v.Op == ir.Store && i == 0:
					default:
						elsewhere[x] = true
					}
				}
			}
		}
		is := func(v *ir.Value) bool {
			switch v.Op {
			case ir.Phi, ir.Select:
				from := 0
				if v.Op == ir.Select {
					from = 1
				}
				return wanted[v] || slices.ContainsFunc(v.Args[from:], func(x *ir.Value) bool { return a.floats[x] })
			case ir.Load:
				return wanted[v] && !elsewhere[v] && v.Size == 8
			case ir.Const, ir.Param, ir.Result:
				return wanted[v] && !elsewhere[v]
			}
			return v.Float()
		}
		for _, b := range a.f.Blocks {
			for _, vs := range [][]*ir.Value{b.Phis, b.Values} {
				for _, v := range vs {
					if !v.State && !a.floats[v] && is(v) {
						a.floats[v], changed = true, true
					}
				}
			}
		}
	}
}

// fuse finds comparisons that only decide what the next instruction does, so
// that their result never needs a register.
func (a *allocation) fuse() {
	uses := map[*ir.Value]int{}
	for _, b := range a.f.Blocks {
		if b.If != nil {
			uses[b.If]++
		}
		for _, v := range b.Values {
			if v.Op == ir.Select {
				uses[v.Args[0]]++
			}
		}
	}
	for v, n := range uses {
		if v.Tests() && v.Uses() == n {
			a.fused[v] = true
		}
	}
}

func (a *allocation) sorted() []*life {
	var out []*life
	for _, b := range a.f.Blocks {
		for _, vs := range [][]*ir.Value{b.Phis, b.Values} {
			for _, v := range vs {
				if l := a.lives[v]; l != nil && len(l.spans) > 0 {
					slices.SortFunc(l.spans, func(x, y span) int { return x.from - y.from })
					l.spans = merge(l.spans, nil)
					out = append(out, l)
				}
			}
		}
	}
	return out
}

// share gives a phi and the values it is made of one place, where they are
// never needed at once.
func (a *allocation) share() {
	a.sorted()
	blocks := slices.Clone(a.f.Blocks)
	slices.SortStableFunc(blocks, func(x, y *ir.Block) int { return y.Depth - x.Depth })
	for _, b := range blocks {
		for _, p := range b.Phis {
			for _, v := range p.Args {
				x, y := a.lives[p], a.lives[v]
				if v.Op == ir.Const {
					continue // it is made anew where it is needed
				}
				if x == nil || y == nil || len(x.spans) == 0 || len(y.spans) == 0 {
					continue
				}
				if x, y = x.root(), y.root(); x == y || x.float != y.float || overlap(x.spans, y.spans) {
					continue
				}
				x.spans = merge(x.spans, y.spans)
				x.cost += y.cost
				y.parent = x
			}
		}
	}
}

// hint notes the registers that would save a move.
func (a *allocation) hint() {
	near := func(v *ir.Value, r int) {
		if l := a.lives[v]; l != nil && r < len(quick) && !l.float {
			l = l.root()
			l.hints = append(l.hints, reg(r))
		}
	}
	for _, b := range a.f.Blocks {
		for _, v := range b.Values {
			switch v.Op {
			case ir.Param, ir.Result:
				near(v, int(v.Imm))
			case ir.Alloc, ir.Same, ir.Digest, ir.Scan, ir.Decimal, ir.Mask:
				near(v, 0)
			}
			switch v.Op {
			case ir.Call, ir.Alloc, ir.Free, ir.Same, ir.Digest, ir.Grow, ir.Copy, ir.Scan, ir.Map, ir.Fill, ir.Fold, ir.Decimal, ir.Mask:
				for i, x := range v.Args {
					near(x, i)
				}
			}
		}
		for i, v := range b.Out {
			near(v, i)
		}
	}
}

// color gives registers to the values that are used most for the room they
// take, and slots in the frame to those that are left over.
func (a *allocation) color(fixed map[reg][]span) {
	var all []*life
	for _, l := range a.sorted() {
		if l.parent == nil {
			all = append(all, l)
		}
	}
	density := func(l *life) float64 {
		n := 0
		for _, s := range l.spans {
			n += s.to - s.from
		}
		return l.cost / float64(n+16)
	}
	slices.SortStableFunc(all, func(x, y *life) int {
		switch dx, dy := density(x), density(y); {
		case dx > dy:
			return -1
		case dx < dy:
			return 1
		}
		return 0
	})
	taken := map[reg][]span{}
	free := func(l *life, r reg) bool { return !overlap(l.spans, fixed[r]) && !overlap(l.spans, taken[r]) }
	var slots [][]span
	for _, l := range all {
		choices := [][]reg{l.hints, quick, kept}
		if l.float {
			choices = [][]reg{a.quickly}
		}
		for _, rs := range choices {
			for _, r := range rs {
				if free(l, r) {
					l.reg = r
					break
				}
			}
			if l.reg != none {
				break
			}
		}
		if l.reg != none {
			taken[l.reg] = merge(taken[l.reg], l.spans)
			a.used |= set(l.reg)
			continue
		}
		if op := l.value.Op; (op == ir.Const || op == ir.Data || op == ir.Slot || op == ir.Code) && !a.shared(l) {
			l.slot = -1 // it is computed again for each use
			continue
		}
		at := 0
		for at < len(slots) && overlap(slots[at], l.spans) {
			at++
		}
		if at == len(slots) {
			slots = append(slots, nil)
		}
		slots[at] = merge(slots[at], l.spans)
		l.slot = at
	}
	a.slots = len(slots)
}

func (a *allocation) shared(l *life) bool {
	for _, m := range a.lives {
		if m.parent != nil && m.root() == l {
			return true
		}
	}
	return false
}
