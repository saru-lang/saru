package ir

import (
	"maps"
	"math"
	"math/bits"
	"slices"

	"github.com/saru-lang/saru/pkg/core"
)

// What a function requires is proved wherever it is called, and that a part of a list lies
// in it is proved where it is taken. So both hold of the values that the code has there,
// however little their types say. The code of a loop is shorter where numbers are known to
// fit into half a word, or bytes to be there.

// fact is a sum that is 0 at most wherever the block that has it runs to its end. All of
// it are numbers of the program, for which no operation overflows.
type fact struct {
	of  []times
	off int64
}

type times struct {
	v *Value
	n int64
}

type span struct{ low, high int64 }

var anything = span{math.MinInt64, math.MaxInt64}

// learn notes for the block at hand what a function requires of its numbers and of how
// long its lists are. The parameters have their values already.
func (l *lowering) learn(f *core.Fn) {
	l.require(f.Requires, f.Params, f.Params)
	if s := f.Implements; s != nil && len(s.Params) == len(f.Params) {
		l.require(s.Requires, s.Params, f.Params)
	}
}

// require reads promises that call the parameters by the names of called.
func (l *lowering) require(es []*core.Expr, called, params []core.Param) {
	for _, e := range es {
		switch e.Kind {
		case core.And:
			l.require(e.Args, called, params)
		case core.Le, core.Lt:
			f := fact{off: truth(e.Kind == core.Lt)}
			if l.total(e.Args[0], 1, &f, called, params) && l.total(e.Args[1], -1, &f, called, params) {
				l.cur.facts = append(l.cur.facts, f)
			}
		}
	}
}

// total adds to a fact a number so many times, if it is made of nothing but parameters,
// their lengths and constants.
func (l *lowering) total(e *core.Expr, n int64, f *fact, called, params []core.Param) bool {
	// What the promise says of a type is not how the code keeps it: a number may have all 64
	// bits of a word, and a list be where an address says.
	given := func(e *core.Expr, fits func(*core.Type) bool) []*Value {
		at := slices.IndexFunc(called, func(p core.Param) bool { return e.Kind == core.Var && p.Name == e.Name })
		if at < 0 || !fits(params[at].Type) {
			return nil
		}
		return l.reads(l.frame.vars[params[at].Name])
	}
	total := func(e *core.Expr, n int64) bool { return l.total(e, n, f, called, params) }
	var v *Value
	switch e.Kind {
	case core.Num:
		if !e.Num.IsInt64() || width(e.Num.Int64()) > 52 {
			return false
		}
		f.off += n * e.Num.Int64()
		return true
	case core.Add:
		return total(e.Args[0], n) && total(e.Args[1], n)
	case core.Sub:
		return total(e.Args[0], n) && total(e.Args[1], -n)
	case core.Len:
		if vs := given(e.Args[0], (*core.Type).IsSeq); vs != nil {
			v = vs[1]
		}
	case core.Var:
		if vs := given(e, func(t *core.Type) bool { return t.IsInt() && t.Kind != core.U64 }); vs != nil {
			v = vs[0]
		}
	}
	if v == nil {
		return false
	}
	f.of = append(f.of, times{v, n})
	return true
}

// part notes that from and to are places in a list, and none is ahead of the other.
func (l *lowering) part(from, to, size *Value) {
	l.cur.facts = append(l.cur.facts, fact{of: []times{{from, -1}}}, fact{of: []times{{from, 1}, {to, -1}}}, fact{of: []times{{to, 1}, {size, -1}}})
}

// long says of a length that no list is shorter than nothing, nor longer than memory.
func long(n *Value) []fact {
	return []fact{{of: []times{{n, -1}}}, {of: []times{{n, 1}}, off: -1 << 60}}
}

// only notes that the words of a value are those of a case, whose block is the one at
// hand.
func (l *lowering) only(vs []*Value) {
	if l.cased == nil {
		l.cased = map[*Value]*Block{}
	}
	for _, v := range vs {
		l.cased[v] = l.cur
	}
}

// sum gives a fact as what the values are made of now.
func (f fact) sum() linear {
	out := linear{off: f.off}
	for _, t := range f.of {
		out.add(t.v, t.n)
	}
	return out
}

// atMost0 says that what holds when the loop begins makes a sum 0 at most: it is less than
// one or two facts together.
func (n *induction) atMost0(c linear) bool { return !c.far && n.less(c, 2) }

func (n *induction) less(c linear, more int) bool {
	if len(c.of) == 0 {
		return c.off <= 0
	}
	if more == 0 {
		return false
	}
	// Each term has to go in any case, so it is enough to begin with one of them.
	v := slices.MinFunc(slices.Collect(maps.Keys(c.of)), func(v, w *Value) int { return v.ID - w.ID })
	return slices.ContainsFunc(n.about()[v], func(f linear) bool {
		if (f.of[v] < 0) != (c.of[v] < 0) {
			return false
		}
		rest := linear{off: c.off - f.off, of: maps.Clone(c.of)}
		for w, m := range f.of {
			rest.note(w, -m)
		}
		return n.less(rest, more-1)
	})
}

// about lists the facts that speak of a value.
func (n *induction) about() map[*Value][]linear {
	if n.facts != nil {
		return n.facts
	}
	n.facts = map[*Value][]linear{}
	note := func(f linear) {
		if f.far {
			return
		}
		for v := range f.of {
			n.facts[v] = append(n.facts[v], f)
		}
	}
	cased := map[*Value]bool{}
	for v := range n.cased {
		cased[find(v)] = true
	}
	for _, s := range n.lists {
		if !cased[find(s[1])] {
			for _, f := range long(s[1]) {
				note(f.sum())
			}
		}
	}
	// The blocks that lead to the loop have run to their end when it begins.
	for y, x := n.head, n.head.idom; x != nil && x != y; y, x = x, x.idom {
		for _, f := range x.facts {
			note(f.sum())
		}
		if len(x.Succs) == 2 && x.Succs[0] != x.Succs[1] && len(y.Preds) == 1 && y.Preds[0] == x {
			for _, f := range told(find(x.If), x.Succs[0] == y, nil) {
				note(f.sum())
			}
		}
	}
	return n.facts
}

// told gives what the result of a test says of the numbers that it compares.
func told(v *Value, holds bool, out []fact) []fact {
	switch {
	case v.Op == And && holds, v.Op == Or && !holds:
		return told(find(v.Args[1]), holds, told(find(v.Args[0]), holds, out))
	case v.Op == Xor && isConst(v.Args[1], 1):
		return told(find(v.Args[0]), !holds, out)
	case v.Op != Lt && v.Op != Le || v.Size != 0:
		return out
	}
	x, y, off := v.Args[0], v.Args[1], truth(v.Op == Lt)
	if !holds {
		x, y, off = y, x, 1-off
	}
	return append(out, fact{[]times{{x, 1}, {y, -1}}, off})
}

// within gives what the facts say about one value alone.
func (n *induction) within(v *Value) span {
	out := anything
	for _, f := range n.about()[v] {
		if by := f.of[v]; len(f.of) == 1 && by == 1 {
			out.high = min(out.high, -f.off)
		} else if len(f.of) == 1 && by == -1 {
			out.low = max(out.low, f.off)
		}
	}
	return out
}

func (s span) and(t span) span { return span{max(s.low, t.low), min(s.high, t.high)} }

func (s span) halves() bool { return s.low >= 0 && s.high <= math.MaxUint32 }

// isHalf says that v is known to be from 0 to 2^32 - 1.
func (n *induction) isHalf(v *Value) bool { return isHalf(v, 8) || n.span(v, 8).halves() }

// span says between which numbers v is in each round of the loop.
func (n *induction) span(v *Value, depth int) span {
	if depth == 0 {
		return anything
	}
	v = find(v)
	out := n.within(v)
	is := func(i int) span { return n.span(v.Args[i], depth-1) }
	switch v.Op {
	case Const:
		return span{v.Imm, v.Imm}
	case Load:
		if v.Size < 8 {
			return span{0, 1<<(8*v.Size) - 1}
		}
	case Phi:
		return out.and(n.counter(v, depth-1))
	case Select:
		x, y := is(1), is(2)
		return out.and(span{min(x.low, y.low), max(x.high, y.high)})
	case And:
		x, y := is(0), is(1)
		if x.low >= 0 && y.low >= 0 {
			return out.and(span{0, min(x.high, y.high)})
		}
	case Shr:
		if x := is(0); v.Size == 0 && x.low >= 0 && v.Args[1].Op == Const {
			by := uint(v.Args[1].Imm) & 63
			return out.and(span{x.low >> by, x.high >> by})
		}
	case Add, Sub, Mul, AddShl:
		if v.Size != 0 {
			return out
		}
		x, y := is(0), is(1)
		op := v.Op
		if op == AddShl {
			op, y = Add, y.times(span{1 << uint(v.Imm), 1 << uint(v.Imm)})
		}
		switch op {
		case Add:
			return out.and(x.plus(y))
		case Sub:
			return out.and(x.plus(y.times(span{-1, -1})))
		}
		return out.and(x.times(y))
	}
	if isTruth(v) {
		return span{0, 1}
	}
	return out
}

// counter gives the numbers that a phi of the loop takes which goes up by one in each round.
// The first round has what it begins with, and each other one is there because the condition
// held at the end of the one before.
func (n *induction) counter(p *Value, depth int) span {
	if p.Block != n.head || n.steps[p] != 1 {
		return anything
	}
	c := n.counted()
	if c == nil || !n.outside(c.Args[1]) {
		return anything
	}
	// It says p + off < end, or that they may be equal.
	of := linear{}
	of.add(c.Args[0], 1)
	of.add(p, -1)
	end := n.span(c.Args[1], depth)
	first := n.span(n.first(p), depth)
	if len(of.of) > 0 || of.far || !first.small() || !end.small() || max(of.off, -of.off) > 1<<60 {
		return anything
	}
	last := end.plus(span{truth(c.Op == Le) - of.off, truth(c.Op == Le) - of.off})
	return span{first.low, max(first.high, last.high)}
}

// small says that a number can be counted on from without coming to the end of a word.
func (s span) small() bool { return s.low > -1<<60 && s.high < 1<<60 }

// plus and times give anything where a result might not fit.
func (s span) plus(t span) span {
	low, high := s.low+t.low, s.high+t.high
	if (s.low < 0) == (t.low < 0) && (low < 0) != (s.low < 0) || (s.high < 0) == (t.high < 0) && (high < 0) != (s.high < 0) {
		return anything
	}
	return span{low, high}
}

func (s span) times(t span) span {
	out := span{math.MaxInt64, math.MinInt64}
	for _, x := range []int64{s.low, s.high} {
		for _, y := range []int64{t.low, t.high} {
			if width(x)+width(y) > 62 {
				return anything
			}
			out = span{min(out.low, x*y), max(out.high, x*y)}
		}
	}
	return out
}

// width is how many bits a number has without its sign.
func width(x int64) int { return bits.Len64(uint64(x^x>>63)) + 1 }
