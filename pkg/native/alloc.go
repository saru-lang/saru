package native

import (
	"math"
	"math/bits"
	"slices"

	"github.com/saru-lang/saru/pkg/ir"
)

// span is a half-open range of positions in the code.
type span struct{ from, to int }

// life is where a value, or several that share a place, must be kept.
type life struct {
	spans  []span
	cost   float64
	hints  []Reg
	near   []*life // which would like the same register
	float  bool
	reg    Reg // none when it has a slot
	slot   int
	parent *life
	value  *ir.Value
}

func (l *life) root() *life {
	for l.parent != nil {
		l = l.parent
	}
	return l
}

// beside gives the registers of the lives near l that have one.
func (l *life) beside() (out []Reg) {
	for _, m := range l.near {
		if m.reg != none {
			out = append(out, m.reg)
		}
	}
	return out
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
	used    Regs
	leaf    bool
	floats  map[*ir.Value]bool
	proc    Processor
	traits  *Traits
}

// constant says that an operand is a number that needs no register.
func (a *allocation) constant(v *ir.Value, at int) bool {
	return v.Args[at].Op == ir.Const && (passes(v) || v.Op == ir.Phi) || a.proc.Constant(v, at)
}

func (a *allocation) placed(v *ir.Value) bool { return !v.State && v.Op != ir.Start && !a.fused[v] }

// reads lists the values that must be in place for v to run.
func (a *allocation) reads(v *ir.Value, visit func(*ir.Value)) { a.some(v, 0, len(v.Args), visit) }

// lasting says that a value can be made again from what is in the code or where
// the stack is, so what is held of it needs no register.
func lasting(v *ir.Value) bool {
	return v.Op == ir.Const || v.Op == ir.Slot || v.Op == ir.Data || v.Op == ir.Code
}

// some is reads for the operands from one up to another.
func (a *allocation) some(v *ir.Value, from, to int, visit func(*ir.Value)) {
	for i := from; i < to; i++ {
		x := v.Args[i]
		if v.Op == ir.Result || a.constant(v, i) || v.Held != nil && i >= v.Held.From && lasting(x) {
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
func (a *allocation) harm(v *ir.Value, known func(string) Regs) Regs {
	if v.Op == ir.Call {
		return known(v.Sym) | First(len(v.Given()))
	}
	return a.proc.Harm(v)
}

// passes says that an instruction takes its arguments from the first registers
// and leaves its results there, or may do so.
func passes(v *ir.Value) bool {
	switch v.Op {
	case ir.Call, ir.Alloc, ir.Free, ir.Grow, ir.Copy, ir.Same, ir.Digest, ir.Scan, ir.Map, ir.Fill, ir.Fold, ir.Decimal, ir.Mask, ir.Machine:
		return true
	}
	return false
}

// Small says that a copy or comparison is done in place.
func Small(v *ir.Value) bool {
	n := v.Args[2]
	return n.Op == ir.Const && n.Imm <= 16
}

func allocate(f *ir.Func, known func(string) Regs, proc Processor, traits *Traits) *allocation {
	a := &allocation{f: f, lives: map[*ir.Value]*life{}, fused: map[*ir.Value]bool{}, results: map[*ir.Value][]*ir.Value{}, leaf: true, proc: proc, traits: traits}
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
	need := func(v *ir.Value) *life {
		l := a.lives[v]
		if l == nil {
			l = &life{value: v, reg: none, float: a.floats[v]}
			a.lives[v] = l
		}
		return l
	}
	far, slot := a.far()
	words := (len(far) + 63) / 64
	sets := make([]uint64, words*(len(f.Blocks)+1))
	entering := make([][]uint64, len(f.Blocks))
	for i := range entering {
		entering[i] = sets[i*words : (i+1)*words]
	}
	live := sets[len(f.Blocks)*words:]
	add := func(v *ir.Value) {
		if s := slot[v.ID] - 1; s >= 0 {
			live[s/64] |= 1 << (s % 64)
		}
	}
	drop := func(v *ir.Value) {
		if s := slot[v.ID] - 1; s >= 0 {
			live[s/64] &^= 1 << (s % 64)
		}
	}
	leaving := func(i int) {
		clear(live)
		for _, s := range f.Blocks[i].Succs {
			for k, w := range entering[s.Order()] {
				live[k] |= w
			}
		}
	}
	for changed := true; changed; {
		changed = false
		for i := len(f.Blocks) - 1; i >= 0; i-- {
			b := f.Blocks[i]
			leaving(i)
			a.ends(b, add)
			for k := len(b.Values) - 1; k >= 0; k-- {
				drop(b.Values[k])
				a.reads(b.Values[k], add)
			}
			for _, p := range b.Phis {
				drop(p)
			}
			if !slices.Equal(live, entering[i]) {
				copy(entering[i], live)
				changed = true
			}
		}
	}
	fixed := map[Reg][]span{}
	end, until := make([]int, len(slot)), make([]int32, len(slot))
	var open []*ir.Value
	for i, b := range f.Blocks {
		weight := math.Pow(10, float64(min(b.Depth, 6)))
		if b.Cold {
			weight = 0.01
		}
		// end holds where each value is needed last in the block, for those
		// in open, while the block is i+1 in until.
		open = open[:0]
		set := func(v *ir.Value, at int) {
			end[v.ID], until[v.ID] = at, int32(i+1)
			open = append(open, v)
		}
		leaving(i)
		for k, w := range live {
			for ; w != 0; w &= w - 1 {
				set(far[64*k+bits.TrailingZeros64(w)], starts[i+1])
			}
		}
		use := func(v *ir.Value, at int) {
			if until[v.ID] != int32(i+1) {
				set(v, at)
			}
			need(v).cost += weight
		}
		close := func(v *ir.Value, at int) {
			if !a.placed(v) {
				return
			}
			if until[v.ID] == int32(i+1) {
				l := need(v)
				l.spans = append(l.spans, span{at, max(end[v.ID], at+1)})
				l.cost += weight
				until[v.ID] = 0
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
			}
			if passes(v) {
				for _, r := range a.results[v] {
					close(r, at+1)
				}
				a.leaf = a.leaf && ((v.Op == ir.Copy || v.Op == ir.Same) && Small(v) || v.Op >= ir.Scan && v.Op <= ir.Mask || v.Op == ir.Machine)
			}
			for r, bad := Reg(0), a.harm(v, known); bad != 0; r, bad = r+1, bad>>1 {
				if bad&1 != 0 {
					fixed[r] = append(fixed[r], span{at, at + 1})
				}
			}
			close(v, at+1)
			// What is held is needed until the call is over, and nothing reads it
			// before that.
			given := len(v.Given())
			a.some(v, given, len(v.Args), func(x *ir.Value) {
				if until[x.ID] != int32(i+1) {
					set(x, at+1)
				}
				need(x)
			})
			a.some(v, 0, given, func(x *ir.Value) { use(x, at) })
		}
		for _, p := range b.Phis {
			close(p, starts[i])
		}
		for _, v := range open {
			if until[v.ID] == int32(i+1) {
				l := need(v)
				l.spans = append(l.spans, span{starts[i], end[v.ID]})
				until[v.ID] = 0
			}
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

// far lists the values that a block uses but another one makes, and gives
// each of them its place in that list, from 1, by number.
func (a *allocation) far() ([]*ir.Value, []int32) {
	home := make([]int32, a.f.IDs()+1)
	for i, b := range a.f.Blocks {
		for _, vs := range [2][]*ir.Value{b.Phis, b.Values} {
			for _, v := range vs {
				home[v.ID] = int32(i + 1)
			}
		}
	}
	var far []*ir.Value
	slot := make([]int32, len(home))
	for i, b := range a.f.Blocks {
		note := func(v *ir.Value) {
			if home[v.ID] != int32(i+1) && slot[v.ID] == 0 {
				far = append(far, v)
				slot[v.ID] = int32(len(far))
			}
		}
		a.ends(b, note)
		for _, v := range b.Values {
			a.reads(v, note)
		}
	}
	return far, slot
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
				for i, x := range v.Given() {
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
	// A carry that only the next instruction takes stays in the flags.
	for _, b := range a.f.Blocks {
		for i, v := range b.Values {
			if v.Op == ir.Over && v.Uses() == 1 && i+1 < len(b.Values) {
				if w := b.Values[i+1]; w.GoesOn(v) {
					a.fused[v] = true
				}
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
		if l := a.lives[v]; l != nil && r < len(a.traits.Quick) && !l.float {
			l = l.root()
			l.hints = append(l.hints, Reg(r))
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
				for i, x := range v.Given() {
					near(x, i)
				}
			}
		}
		for i, v := range b.Out {
			near(v, i)
		}
		for _, v := range b.Values {
			for _, x := range a.proc.Beside(v) {
				if l, m := a.lives[v], a.lives[x]; l != nil && m != nil && l.float == m.float {
					l, m = l.root(), m.root()
					l.near, m.near = append(l.near, m), append(m.near, l)
				}
			}
		}
	}
}

// color gives registers to the values that are used most for the room they
// take, and slots in the frame to those that are left over.
func (a *allocation) color(fixed map[Reg][]span) {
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
	taken := map[Reg][]span{}
	free := func(l *life, r Reg) bool { return !overlap(l.spans, fixed[r]) && !overlap(l.spans, taken[r]) }
	floats := a.proc.Floats()
	var slots [][]span
	for _, l := range all {
		choices := [][]Reg{l.hints, l.beside(), a.traits.Quick, a.traits.Kept}
		if l.float {
			choices = [][]Reg{l.beside(), floats}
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
			a.used |= Set(l.reg)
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
