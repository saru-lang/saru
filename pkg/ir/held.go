package ir

import (
	"slices"

	"github.com/saru-lang/saru/pkg/core"
)

// A coroutine that runs out of memory or stack ends alone. Everything that its
// functions own at that moment is then given up, by a coroutine that looks at
// the stack it leaves. For this each call that may not come back says what the
// function holds meanwhile. That is written into a table, which nobody reads
// until something fails, so the code of the program is the same with it.

// Held is what a function holds during a call. The words that Acts speak of
// follow the first From arguments of the Value.
type Held struct {
	From int
	Acts []Act
}

// ActKind is what is done when the call fails.
type ActKind uint8

const (
	// Release calls the function Sym with Words, or with their address if there
	// are too many.
	Release ActKind = iota
	// Discard frees the memory at Words[0], which has room for Words[1] elements
	// of N bytes.
	Discard
	// Put stores Words[1], of Size bytes, at N bytes from Words[0].
	Put
	// Give has Words[0] take the place of what the function would have given as
	// its word N.
	Give
	// Mark stores Words[1] at N bytes from Words[0], with what was missing.
	Mark
)

// Act is one step. All ends of channels are given up before any coroutine is
// waited for, and all coroutines have ended before what they may read is freed.
// So there are three phases, and Phase is that of a Release or a Discard. The
// other two are done in each.
type Act struct {
	Kind  ActKind
	Phase uint8
	Size  int
	N     int64
	Sym   string
	Words []Word
}

const (
	Closing = 1 + iota
	Waiting
	Freeing
)

// Word is one that an Act needs.
type Word struct {
	From Source
	N    int64
	// Of is the operand, counted from the first one behind the arguments.
	Of int
}

type Source uint8

const (
	Literal Source = iota // N
	Operand
	Behind // the word at N bytes from an operand, which is an address in the frame
	Given  // what the called function gave for word N
)

// Given lists the operands of an instruction without those that only Held
// speaks of.
func (v *Value) Given() []*Value {
	if v.Held != nil {
		return v.Args[:v.Held.From]
	}
	return v.Args
}

// hold is something that a function has to give up, or to give back.
type hold struct {
	id   int
	what string // the kind of the helper that gives it up, "" for all that t owns, or lends
	t    *core.Type
	vars []int // where it is, or
	vals []*Value
	how  how

	// Of what is lent to a call that may change it: where it belongs, the
	// variables of a call in place that has it, or else the number of the
	// parameter, and the variable that it is a part of.
	to    place
	param int
	root  int
}

const (
	lends  = "lends"  // a parameter that a call changes
	gives  = "gives"  // what this function was lent itself
	memory = "memory" // of a sequence whose elements are not there: the address and the room
	marks  = "marks"  // the word to store if the coroutine fails, behind its address
	ends   = "ends"   // those that a value has or looks at, with nothing else of it
	all    = "all"    // the elements of a sequence: the address and their number
	rest   = "rest"   // those behind one that has a number, which comes last
	orphan = "orphan" // a value that nobody shares any more: its address
	left   = "left"   // what is still in a channel that nobody receives from

	allEnds  = "all ends" // the ends in the elements
	restEnds = "rest ends"
)

// how says in which state a value is given up.
type how struct {
	// given says that the ends of channels in it were given up before.
	given bool
	// broken says that a method was at work on it. What its invariants say may
	// not be true, so a drop that relies on them does not run.
	broken bool
	// bare says that its own drop has run.
	bare bool
	// lent says that the ends are those that a coroutine borrows.
	lent bool
}

func (h how) of(kind string) string {
	if h.lent {
		return "return"
	}
	if h.bare {
		kind += " the parts of"
	}
	if h.broken {
		kind += " broken"
	}
	if h.given {
		kind += " but ends"
	}
	return kind
}

// hold notes that the function has something, until let is called with the
// result.
func (l *lowering) hold(h hold) int {
	if !l.guards {
		return 0
	}
	l.holds++
	h.id = l.holds
	l.held = append(slices.Clip(l.held), h)
	return h.id
}

// keep holds a value on its way from one place to another.
func (l *lowering) keep(t *core.Type, vs []*Value) int {
	if !l.guards || !l.prog.Owns(t) {
		return 0
	}
	return l.hold(hold{t: t, vals: slices.Clone(vs)})
}

func (l *lowering) let(ids ...int) {
	if !l.guards || len(ids) == 0 {
		return
	}
	l.held = slices.DeleteFunc(slices.Clone(l.held), func(h hold) bool { return slices.Contains(ids, h.id) })
}

// owns says that a variable now has a value, and moved that it no longer has.
func (l *lowering) owns(t *core.Type, vars []int, broken bool) {
	if l.guards && l.prog.Owns(t) {
		l.moved(vars)
		l.hold(hold{t: t, vars: vars, how: how{broken: broken}})
	}
}

func (l *lowering) moved(vars []int) {
	if !l.guards || len(vars) == 0 {
		return
	}
	l.held = slices.DeleteFunc(slices.Clone(l.held), func(h hold) bool {
		return h.what == "" && len(h.vars) > 0 && h.vars[0] == vars[0]
	})
}

// owner gives the type of a variable or of a part of one, and the variables that
// have it. A part in memory of its own is seen as a list of one.
func (l *lowering) owner(name string) (*core.Type, []int) {
	root, fields, _ := l.prog.Part(l.fn, name)
	t, vars := l.fn.Locals[root].Type, l.frame.vars[root]
	for _, i := range fields {
		t, vars = l.pieceOf(t, i, vars)
	}
	return t, vars
}

func (l *lowering) pieceOf(t *core.Type, i int, vars []int) (*core.Type, []int) {
	f := l.prog.Type(t.Name).Machine[0].Fields[i]
	vars = pick(vars, l.shape(t).fields[0][i])
	if f.Boxed {
		return &core.Type{Kind: core.Vec, Elem: f.Type}, append(vars, always1, always1)
	}
	return f.Type, vars
}

// movedPart says that the field e, which was at p, is no longer part of the
// variable that had it. What the records on the way to it still have is held by
// itself from now on.
func (l *lowering) movedPart(e *core.Expr, p place) {
	in := e.Args[0]
	if f := l.prog.Type(in.Type.Name).Machine[e.Variant].Fields[e.Index]; f.Boxed {
		l.emit(Free, 0, p.base, l.num(l.spread(f.Type).stride))
	}
	if !l.guards {
		return
	}
	way := []int{e.Index}
	if !l.prog.Type(in.Type.Name).Struct { // it is all that the value has, which goes with it
		if in.Kind == core.Var {
			l.moved(l.frame.vars[in.Name])
			return
		}
		way, in = []int{in.Index}, in.Args[0]
	}
	for ; in.Kind == core.Field; in = in.Args[0] {
		way = append(way, in.Index)
	}
	slices.Reverse(way)
	t, vars := l.apartOn(in.Type, l.frame.vars[in.Name], way)
	l.held = slices.DeleteFunc(slices.Clone(l.held), func(h hold) bool { return h.of(t, vars) })
}

// split has each part of a variable held by itself that lies beside the one with this name.
func (l *lowering) split(name string) {
	if root, way, _ := l.prog.Part(l.fn, name); l.guards && len(way) > 0 {
		l.apartOn(l.fn.Locals[root].Type, l.frame.vars[root], way)
	}
}

// apartOn has the fields held by themselves of each record on the way to a part of a value, and
// gives that part.
func (l *lowering) apartOn(t *core.Type, vars []int, way []int) (*core.Type, []int) {
	for _, step := range way {
		if at := slices.IndexFunc(l.held, func(h hold) bool { return h.of(t, vars) }); at >= 0 {
			h := l.held[at]
			l.held = slices.Delete(slices.Clone(l.held), at, at+1)
			for i, f := range l.prog.Type(t.Name).Machine[0].Fields {
				if of, part := l.pieceOf(t, i, vars); f.Mode != core.Ref && l.prog.Owns(of) {
					l.hold(hold{t: of, vars: part, how: h.how})
				}
			}
		}
		t, vars = l.pieceOf(t, step, vars)
	}
	return t, vars
}

// of says that h is what a variable of type t has.
func (h hold) of(t *core.Type, vars []int) bool {
	return h.what == "" && len(h.vars) > 0 && len(vars) > 0 && h.vars[0] == vars[0] && core.Same(h.t, t)
}

// lends notes that a call may change the value at a place, which is a part of
// the variable that e begins with. The type is that of the parameter.
func (l *lowering) lends(e *core.Expr, t *core.Type, to place, param int, inner []int) {
	if !l.guards {
		return
	}
	root := 0
	if r := core.Root(e); r != nil {
		if vars := l.frame.vars[r.Name]; len(vars) > 0 {
			root = vars[0]
			for _, h := range l.held { // it may be a part of what is left of a variable
				if word := l.wordOf(e); word != 0 && h.what == "" && slices.Contains(h.vars, word) {
					root = h.vars[0]
				}
			}
		}
	}
	l.hold(hold{what: lends, t: t, to: to, param: param, vars: inner, root: root})
}

// wordOf gives a variable that the place e takes, or the part that leads to it, or
// 0 if a variable has none.
func (l *lowering) wordOf(e *core.Expr) int {
	var way []*core.Expr
	for ; e.Kind == core.Field || e.Kind == core.Index || e.Kind == core.Shown; e = e.Args[0] {
		way = append(way, e)
	}
	t, vars := e.Type, l.frame.vars[e.Name]
	for _, step := range slices.Backward(way) {
		if step.Kind != core.Field || t.Kind != core.Named || !l.prog.Type(t.Name).Struct || l.isShared(t) {
			break
		}
		f := l.prog.Type(t.Name).Machine[0].Fields[step.Index]
		if t, vars = f.Type, pick(vars, l.shape(t).fields[0][step.Index]); f.Boxed {
			break
		}
	}
	if len(vars) == 0 {
		return 0
	}
	return vars[0]
}

// gives notes that the caller gets back what became of the parameters that a
// function changes, of which some are at an address.
func (l *lowering) gives(f *core.Fn, home []*Value, out bool) {
	if !l.guards {
		return
	}
	at := 0
	if !out {
		at = l.words(f.Result)
	}
	for i, p := range f.Params {
		if p.Mode != core.MutRef || isView(p) {
			continue
		}
		h := hold{what: gives, t: p.Type, vars: l.frame.vars[p.Name], param: at}
		if home[i] != nil {
			h.vals = []*Value{home[i]}
		} else {
			at += l.words(p.Type)
		}
		l.hold(h)
	}
}

// record turns what the function holds now into acts, and lists the operands
// that they need.
func (l *lowering) record() (acts []Act, operands []*Value) {
	// now has the variables whose value a call in progress has.
	now, broken := l.now, l.broken
	if l.now, l.broken = nil, nil; now == nil {
		now, broken = map[int]Word{}, map[int]bool{}
	}
	defer func() {
		clear(now)
		clear(broken)
		l.now, l.broken = now, broken
	}()
	word := func(v *Value) Word {
		if v = find(v); v.Op == Const {
			return Word{From: Literal, N: v.Imm}
		}
		at := slices.Index(operands, v)
		if at < 0 {
			at = len(operands)
			operands = append(operands, v)
		}
		return Word{From: Operand, Of: at}
	}
	read := func(vars []int) []Word {
		out := make([]Word, len(vars))
		for i, n := range vars {
			w, ok := now[n]
			if n == always1 {
				w = Word{From: Literal, N: 1}
			} else if !ok {
				w = word(l.read(n))
			}
			out[i] = w
		}
		return out
	}
	for _, h := range slices.Backward(l.held) {
		var words []Word
		switch {
		case h.what == lends && h.vars == nil:
			words = l.answers(h.param, word)
		case h.vars != nil:
			words = read(h.vars)
		default:
			for _, v := range h.vals {
				words = append(words, word(v))
			}
		}
		switch h.what {
		case lends:
			broken[h.root] = true
			if isSlice(h.t) || words == nil {
				continue
			}
			if h.to.base == nil {
				for i, n := range h.to.vars {
					now[n] = words[i]
				}
			} else if l.prog.Owns(h.to.elem) {
				base := word(h.to.base)
				for i, k := range h.to.at {
					acts = append(acts, Act{Kind: Put, Size: l.shape(h.to.elem).sizes[k], N: l.spread(h.to.elem).at[k], Words: []Word{base, words[i]}})
				}
			}
		case gives:
			for i, w := range words {
				if h.vals == nil {
					acts = append(acts, Act{Kind: Give, N: int64(h.param + i), Words: []Word{w}})
				} else {
					acts = append(acts, Act{Kind: Put, Size: 8, N: int64(8 * i), Words: []Word{word(h.vals[0]), w}})
				}
			}
		case marks:
			acts = append(acts, Act{Kind: Mark, N: int64(h.param), Words: words})
		case memory:
			acts = append(acts, Act{Kind: Discard, Phase: Freeing, N: l.spread(h.t).stride, Words: words})
		case "":
			h.how.broken = h.how.broken || len(h.vars) > 0 && broken[h.vars[0]]
			acts = l.parting(acts, h.t, words, h.how)
		case ends:
			acts = append(acts, Act{Kind: Release, Phase: Closing, Sym: l.closer(h.t, h.how), Words: words})
		case orphan:
			acts = append(acts, Act{Kind: Release, Phase: l.phase(h.t), Sym: l.freer(h.t, h.how), Words: words})
		case left:
			acts = append(acts, Act{Kind: Release, Phase: Closing, Sym: l.drainer(h.t), Words: words})
		case allEnds:
			acts = append(acts, Act{Kind: Release, Phase: Closing, Sym: l.closerOf(all, h.t, h.how), Words: words})
		case restEnds:
			acts = append(acts, Act{Kind: Release, Phase: Closing, Sym: l.closerOf(rest, h.t, h.how), Words: words})
		case all, rest:
			acts = l.partingAll(acts, h.what, h.t, words, h.how)
		}
	}
	return acts, operands
}

func isSlice(t *core.Type) bool { return t.Kind == core.Slice }

// parting gives up a value of type t.
func (l *lowering) parting(acts []Act, t *core.Type, words []Word, h how) []Act {
	h.broken = h.broken && l.breaks(t)
	if t.Kind == core.Vec && !l.prog.Owns(t.Elem) {
		return append(acts, Act{Kind: Discard, Phase: Freeing, N: l.spread(t.Elem).stride, Words: []Word{words[0], words[2]}})
	}
	if t.IsEnd() {
		if !h.given {
			acts = append(acts, Act{Kind: Release, Phase: Closing, Sym: l.dropper(t, how{}), Words: words})
		}
		return acts
	}
	if l.separate(t, h) {
		acts = append(acts, Act{Kind: Release, Phase: Closing, Sym: l.closer(t, h), Words: words})
		h.given = true
	}
	return append(acts, Act{Kind: Release, Phase: l.phase(t), Sym: l.dropper(t, h), Words: words})
}

// partingAll does so for elements of type t.
func (l *lowering) partingAll(acts []Act, which string, t *core.Type, words []Word, h how) []Act {
	h.broken = h.broken && l.breaks(t)
	if l.separate(t, h) {
		acts = append(acts, Act{Kind: Release, Phase: Closing, Sym: l.closerOf(which, t, h), Words: words})
		if h.given = true; t.IsEnd() {
			return acts
		}
	}
	return append(acts, Act{Kind: Release, Phase: l.phase(t), Sym: l.dropperOf(which, t, h), Words: words})
}

func (l *lowering) phase(t *core.Type) uint8 {
	if t.Coroutines() {
		return Waiting
	}
	return Freeing
}

// separate says that a value has ends to give up ahead of the rest.
func (l *lowering) separate(t *core.Type, h how) bool {
	return l.prog.Ends(t) && !h.given && !l.closes(t, h) && t.Kind != core.Coroutine
}

// closes says that t is a struct whose own method runs at its end, which may
// still use all that is in it.
func (l *lowering) closes(t *core.Type, h how) bool {
	return t.Kind == core.Named && l.prog.Type(t.Name).Drop != "" && !h.bare && !(h.broken && l.fragile[t.Name])
}

// breaks says that a value of type t holds one whose drop relies on invariants.
func (l *lowering) breaks(t *core.Type) bool { return l.breaksIn(t, map[string]bool{}) }

func (l *lowering) breaksIn(t *core.Type, seen map[string]bool) bool {
	if t.Elem != nil {
		return l.breaksIn(t.Elem, seen)
	}
	if t.Kind != core.Named || seen[t.Name] {
		return false
	}
	seen[t.Name] = true
	if l.fragile[t.Name] {
		return true
	}
	for _, v := range l.prog.Type(t.Name).Machine {
		if slices.ContainsFunc(v.Fields, func(f core.Param) bool { return l.breaksIn(f.Type, seen) }) {
			return true
		}
	}
	return false
}

// The functions that give something up.

func (l *lowering) dropper(t *core.Type, h how) string {
	return l.define(h.of("drop")+" "+t.String(), l.words(t), 0, l.graph.ending(t), func(in []*Value) hold { return hold{t: t, vals: in, how: h} }, func(l *lowering, in []*Value) []*Value {
		switch {
		case t.Kind == core.Receiver:
			l.leaves(t, in[0])
		case t.Kind == core.Atomic:
			l.closed(t, in[0])
		case t.Kind == core.Vec:
			l.dropVec(t, in, h)
		case l.isEnum(t):
			l.variants(t, in[0], func(k int) { l.dropFields(t, k, in, h) })
		default:
			l.dropped(t, in, h)
		}
		return nil
	})
}

func (l *lowering) dropVec(t *core.Type, in []*Value, h how) {
	elem := t.Elem
	bytes := l.op(Mul, in[2], l.num(l.spread(elem).stride))
	if !l.prog.Owns(elem) {
		l.emit(Free, 0, in[0], bytes)
		return
	}
	has, empty, end := l.block(), l.block(), l.block()
	l.branch(l.op(Lt, l.num(0), in[1]), has, empty)
	l.begin(empty)
	l.emit(Free, 0, in[0], bytes)
	l.jump(end)
	l.begin(has)
	last := l.op(Sub, in[1], l.num(1))
	memID := l.hold(hold{what: memory, t: elem, vals: []*Value{in[0], in[2]}})
	l.each(in[0], last, elem, func(at, i *Value) {
		id := l.hold(hold{what: rest, t: elem, vals: []*Value{in[0], in[1], i}, how: h})
		l.dropped(elem, l.at(at, elem), h)
		l.let(id)
	})
	tail := l.at(l.element(in[0], last, elem), elem)
	l.let(memID)
	l.emit(Free, 0, in[0], bytes)
	l.dropTail(elem, tail, h)
	l.jump(end)
	l.begin(end)
}

func (l *lowering) dropperOf(which string, t *core.Type, h how) string {
	if which == rest {
		return l.rest(h.of("drop"), rest, t, h, func(l *lowering, v []*Value) { l.dropAll(t, v, h) })
	}
	return l.define(h.of("drop all")+" "+t.String(), 2, 0, l.graph.ending(t), func(in []*Value) hold { return hold{what: all, t: t, vals: in, how: h} }, func(l *lowering, in []*Value) []*Value {
		if !l.nests(t) {
			l.each(in[0], in[1], t, func(at, i *Value) {
				id := l.hold(hold{what: rest, t: t, vals: []*Value{in[0], in[1], i}, how: h})
				l.dropped(t, l.at(at, t), h)
				l.let(id)
			})
			return nil
		}
		l.when(l.op(Lt, l.num(0), in[1]), func() {
			last := l.op(Sub, in[1], l.num(1))
			l.each(in[0], last, t, func(at, i *Value) {
				id := l.hold(hold{what: rest, t: t, vals: []*Value{in[0], in[1], i}, how: h})
				l.dropped(t, l.at(at, t), h)
				l.let(id)
			})
			l.dropTail(t, l.at(l.element(in[0], last, t), t), h)
		})
		return nil
	})
}

func (l *lowering) closer(t *core.Type, h how) string {
	return l.define(h.of("give up in")+" "+t.String(), l.words(t), 0, l.graph.ending(t), func(in []*Value) hold { return hold{what: ends, t: t, vals: in, how: h} }, func(l *lowering, in []*Value) []*Value {
		if l.isEnum(t) {
			l.variants(t, in[0], func(k int) { l.giveUpInFields(t, k, in, h) })
		} else {
			l.giveUpIn(t, in, h)
		}
		return nil
	})
}

func (l *lowering) isEnum(t *core.Type) bool {
	return t.Kind == core.Named && !l.prog.Type(t.Name).Struct
}

func (l *lowering) drainer(t *core.Type) string {
	return l.define("drain "+t.String(), 1, 0, l.graph.ending(t), func(in []*Value) hold { return hold{what: left, t: t, vals: in} }, func(l *lowering, in []*Value) []*Value {
		l.remains(t, in[0])
		return nil
	})
}

func (l *lowering) closerOf(which string, t *core.Type, h how) string {
	if which == rest {
		return l.rest(h.of("give up in"), restEnds, t, h, func(l *lowering, v []*Value) { l.giveUpInAll(t, v, h) })
	}
	return l.define(h.of("give up in all")+" "+t.String(), 2, 0, l.graph.ending(t), func(in []*Value) hold { return hold{what: allEnds, t: t, vals: in, how: h} }, func(l *lowering, in []*Value) []*Value {
		l.when(l.op(Lt, l.num(0), in[1]), func() {
			last := l.op(Sub, in[1], l.num(1))
			l.each(in[0], last, t, func(at, i *Value) {
				id := l.hold(hold{what: restEnds, t: t, vals: []*Value{in[0], in[1], i}, how: h})
				l.giveUpIn(t, l.at(at, t), h)
				l.let(id)
			})
			l.giveUpIn(t, l.at(l.element(in[0], last, t), t), h)
		})
		return nil
	})
}

// rest does something with the elements behind one of a sequence.
func (l *lowering) rest(kind, what string, t *core.Type, h how, do func(l *lowering, v []*Value)) string {
	owned := func(in []*Value) hold { return hold{what: what, t: t, vals: in, how: h} }
	return l.define(kind+" the rest of "+t.String(), 3, 0, l.graph.ending(t), owned, func(l *lowering, in []*Value) []*Value {
		next := l.op(Add, in[2], l.num(1))
		do(l, []*Value{l.element(in[0], next, t), l.op(Sub, in[1], next)})
		return nil
	})
}

// deep watches the stack, where the function begins. What it was given is held
// by then.
func (l *lowering) deep() {
	if l.guards && l.Deep {
		l.risky(0, ".deep")
	}
}

// risky calls something that may fail, and says what is held meanwhile.
func (l *lowering) risky(area int64, sym string, args ...*Value) *Value {
	v := l.emit(Call, area, args...)
	v.Sym = sym
	return v
}

// emit adds an instruction. One that may fail says what the function holds.
func (l *lowering) emit(op Op, imm int64, args ...*Value) *Value {
	if !l.guards || op != Call && op != Alloc && op != Grow {
		return l.builder.emit(op, imm, args...)
	}
	acts, operands := l.record()
	v := l.builder.emit(op, imm, append(slices.Clip(args), operands...)...)
	if len(acts) > 0 {
		v.Held = &Held{len(args), acts}
	}
	return v
}

// calls adds a call that never fails.
func (l *lowering) calls(area int64, sym string, args ...*Value) *Value {
	v := l.builder.emit(Call, area, args...)
	v.Sym = sym
	return v
}

// fragile lists the structs whose drop reads what an invariant speaks of. When a
// method stops halfway, that may not hold.
func fragile(prog *core.Program) map[string]bool {
	out := map[string]bool{}
	for _, d := range prog.Types {
		if d.Drop == "" || d.Machine == nil {
			continue
		}
		read := map[string]bool{}
		fields(prog.Fn(d.Drop).Body, read)
		said := map[string]bool{}
		for _, e := range d.Always {
			fieldsOf(e, said)
		}
		for _, f := range d.Machine[0].Fields {
			if (read[f.Name] || read[""]) && (said[f.Name] || said[""] || lawful(prog, f.Type, map[string]bool{})) {
				out[d.Name] = true
			}
		}
	}
	return out
}

// fields lists the fields of self that code mentions, and "" if it mentions self
// as a whole.
func fields(b []*core.Stmt, found map[string]bool) {
	for _, s := range b {
		if s.Ghost {
			continue
		}
		fieldsOf(s.Expr, found)
		fieldsOf(s.Place, found)
		fields(s.Then, found)
		fields(s.Else, found)
		for _, a := range s.Arms {
			fields(a.Body, found)
		}
	}
}

func fieldsOf(e *core.Expr, found map[string]bool) {
	if e == nil {
		return
	}
	if e.Kind == core.Field && e.Args[0].Kind == core.Var && e.Args[0].Name == "self" {
		found[e.Name] = true
		return
	}
	if e.Kind == core.Var && e.Name == "self" {
		found[""] = true
	}
	for _, a := range e.Args {
		fieldsOf(a, found)
	}
	for _, a := range e.Arms {
		fieldsOf(a.Result, found)
	}
}

// lawful says that a value of type t holds one that has invariants.
func lawful(prog *core.Program, t *core.Type, seen map[string]bool) bool {
	if t.IsEnd() || t.Kind == core.Coroutine || t.Kind == core.Atomic {
		return false // what is in there is whole
	}
	if t.Elem != nil {
		return lawful(prog, t.Elem, seen)
	}
	if t.Kind != core.Named || seen[t.Name] {
		return false
	}
	seen[t.Name] = true
	d := prog.Type(t.Name)
	if len(d.Always) > 0 {
		return true
	}
	for _, v := range d.Machine {
		if slices.ContainsFunc(v.Fields, func(f core.Param) bool { return lawful(prog, f.Type, seen) }) {
			return true
		}
	}
	return false
}
