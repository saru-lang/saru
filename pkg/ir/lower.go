package ir

import (
	"encoding/binary"
	"fmt"
	"maps"
	"math"
	"math/big"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// Unsupported is the panic of a program that no code can be made for.
type Unsupported string

func (u Unsupported) Error() string { return string(u) }

func unsupported(format string, args ...any) { panic(Unsupported(fmt.Sprintf(format, args...))) }

// Registers is how many words a call can pass each way, and wide how many of
// one value go in registers. A value of more words is passed in the frame of
// the caller, by its address.
const (
	Registers = 14
	wide      = 8
)

type compiler struct {
	*layouts
	graph   *callGraph
	funcs   []*Func
	queued  map[string]bool
	queue   []func()
	classes map[string]int
	sites   int // of parallel calls
	tidy    bool
	target  string
	signs   map[*core.Fn]*signs
	// guards says that a coroutine may fail alone, and fragile whose drop needs
	// what its invariants say.
	guards  bool
	fragile map[string]bool
	copies  *Copies
	// said has, for each piece of code that define or code made, what it changes.
	said map[string]stores
	// more has what was not said of such a piece when the program was made before, and lacks says
	// that something was missing this time.
	more  map[string]stores
	lacks bool
	trial Trial
	// written is the program before spare, and names has what the functions were called of which
	// that made others.
	written *core.Program
	names   map[string]string
}

// stores is of which types the elements are that some code may change, in memory that was there
// before it. A load behind a call has to know that. So whoever makes code or a call says it, and
// admits compares what was said with what the code does.
type stores map[string]*core.Type

var nothing = stores{}

// lowering turns one function into code, and those it calls in place.
type lowering struct {
	*compiler
	*builder
	vars int
	*frame
	depth int
	// held is what the function has to give up if it fails now, holds how often
	// something was added to it, and answers where a call leaves the new words
	// of a parameter.
	held    []hold
	holds   int
	now     map[int]Word // room for record
	broken  map[int]bool
	answers func(param int, word func(*Value) Word) []Word
	// comparing has the types whose values are being compared in place.
	comparing []string
	// changed is what the code made so far changes.
	changed stores
	// home is the caller's memory for the words of a helper that takes more than
	// fit in registers, with how many words it has.
	home      *Value
	homeWords int
}

// frame is one activation of a function that is being lowered.
type frame struct {
	fn      *core.Fn
	vars    map[string][]int
	frozen  map[string]*Block
	loops   []*round
	leading map[string]*lead // where each Lead goes, by its name
	// A function lowered in place leaves its result in the variables out and
	// goes to done, or it goes to yes or no by its result.
	out           []int
	done, yes, no *Block
	// leave ends a function that has code of its own.
	leave func(result []*Value)
}

// Compile lowers entry and all it needs. Its command line is that of
// ~main, which reads the arguments and prints the result. With tidy, the
// program frees all memory before it ends. Each function goes to made as soon as
// all of its code is there. It may be made more than once, and what is returned has the
// functions of the program. The places that may copy what a share has go to copies.
func Compile(prog *core.Program, entry *core.Fn, tidy bool, target string, trial Trial, copies *Copies, made func(*Func)) (funcs []*Func, err error) {
	defer func() {
		if r := recover(); r != nil {
			u, ok := r.(Unsupported)
			if !ok {
				panic(r)
			}
			err = u
		}
	}()
	guarded, breaks := leads(prog, entry, guards), fragile(prog)
	forget(prog)
	prog = decided(prog, entry, target)
	text, main := *prog, prog.Main != nil && prog.Main.Name == entry.Name
	text.Index() // a constant is worked out by the functions as they are written
	var names map[string]string
	if !trial.Copies {
		prog, names = spare(prog, prog.Fn(entry.Name))
	}
	if entry = prog.Fn(entry.Name); main {
		prog.Main = entry
	}
	c := &compiler{
		layouts: &layouts{prog, map[string]*shape{}, map[string]*spread{}},
		graph:   graph(prog, entry, target, trial.Forgets), target: target, signs: map[*core.Fn]*signs{}, tidy: tidy, guards: guarded, fragile: breaks, copies: copies,
		more: map[string]stores{}, trial: trial, written: &text, names: names,
	}
	for c.lacks = true; c.lacks; {
		c.lowered(entry, made)
	}
	return c.funcs, nil
}

// Trial is what tests want otherwise. Bare does all by the code of the library, as a processor
// without the instructions in Skilled does. Forgets is a function, or the kind of a piece of code,
// of which nothing is said that it changes, and Repairs has that found and added also with
// Careful. Copies has each value copied and given up as the program text says, and Clones counts
// each clone() among the copies of what a Shared has.
type Trial struct {
	Bare    bool
	Copies  bool
	Clones  bool
	Forgets string
	Repairs bool
}

// lowered makes the code of all functions. If one changes more than was said of it, lacks is true
// afterwards, and the code is of no use, since what calls that function counts on what was said.
// So it is all made again, with what is known by then. That comes to an end: what is said only
// grows, and a program has so many functions and types.
func (c *compiler) lowered(entry *core.Fn, made func(*Func)) {
	c.graph.spread()
	c.lacks, c.funcs, c.queue, c.sites, c.copies.Places = false, nil, nil, 0, nil
	c.said, c.queued, c.classes = map[string]stores{}, map[string]bool{}, map[string]int{}
	told := 0
	tell := func() {
		for _, f := range c.funcs[told:] {
			if !c.lacks {
				f.lead()
				made(f)
			}
		}
		told = len(c.funcs)
	}
	c.main(entry)
	tell()
	if c.graph.coroutines {
		c.function(c.prog.Fn(c.prog.Coroutines + "begin"))
		c.function(c.prog.Fn(c.prog.Coroutines + "thread"))
		if c.guards {
			c.function(c.prog.Fn(c.prog.Coroutines + "mourn"))
		}
	}
	for len(c.queue) > 0 {
		next := c.queue[0]
		c.queue = c.queue[1:]
		next()
		tell()
	}
}

// forget drops the parameters, fields and arguments that exist only in proofs.
func forget(prog *core.Program) {
	forgetFields(prog)
	ghost := map[string][]bool{}
	for _, f := range prog.Fns {
		if !slices.ContainsFunc(f.Params, func(p core.Param) bool { return p.Ghost }) {
			continue
		}
		var keep []core.Param
		for _, p := range f.Params {
			ghost[f.Name] = append(ghost[f.Name], p.Ghost)
			if !p.Ghost {
				keep = append(keep, p)
			}
		}
		f.Params = keep
	}
	if len(ghost) == 0 {
		return
	}
	for _, f := range prog.Fns {
		statements(f.Body, func(*core.Stmt) {}, func(e *core.Expr) {
			if g := ghost[e.Name]; e.Kind == core.Call && len(e.Args) == len(g) {
				var args []*core.Expr
				for i, a := range e.Args {
					if !g[i] {
						args = append(args, a)
					}
				}
				e.Args = args
			}
		})
	}
}

// forgetFields does so for the fields of types, and gives each that stays its place among
// those: where it is read, where a value is made, and where a match takes one apart.
func forgetFields(prog *core.Program) {
	type field struct {
		at    int // where it is among those that stay
		ghost bool
	}
	changed := map[string][][]field{}
	for _, d := range prog.Types {
		if !slices.ContainsFunc(d.Machine, func(v core.Variant) bool {
			return slices.ContainsFunc(v.Fields, func(f core.Param) bool { return f.Ghost })
		}) {
			continue
		}
		cases, places := slices.Clone(d.Machine), make([][]field, len(d.Machine))
		for i := range cases {
			all := cases[i].Fields
			cases[i].Fields = nil
			for _, f := range all {
				places[i] = append(places[i], field{len(cases[i].Fields), f.Ghost})
				if !f.Ghost {
					cases[i].Fields = append(cases[i].Fields, f)
				}
			}
		}
		d.Machine, changed[d.Name] = cases, places
	}
	if len(changed) == 0 {
		return
	}
	done, apart := map[*core.Expr]bool{}, map[*core.Arm]bool{}
	for _, f := range prog.Fns {
		statements(f.Body, func(s *core.Stmt) {
			if s.Kind != core.Match {
				return
			}
			places := changed[s.Expr.Type.Name]
			for _, a := range s.Arms {
				if places == nil || apart[a] {
					continue
				}
				apart[a] = true
				var binds []string
				for i, n := range a.Binds {
					if !places[a.Variant][i].ghost {
						binds = append(binds, n)
					}
				}
				a.Binds = binds
			}
		}, func(e *core.Expr) {
			if done[e] {
				return
			}
			done[e] = true
			switch e.Kind {
			case core.Field:
				if places := changed[e.Args[0].Type.Name]; places != nil {
					e.Index = places[e.Variant][e.Index].at
				}
			case core.Make:
				if places := changed[e.Type.Name]; places != nil {
					var args []*core.Expr
					for i, a := range e.Args {
						if !places[e.Variant][i].ghost {
							args = append(args, a)
						}
					}
					e.Args = args
				}
			}
		})
	}
}

func (c *compiler) start(name string, words int) (*lowering, []*Value) {
	f := &Func{Name: name, Params: words}
	c.funcs = append(c.funcs, f)
	l := &lowering{compiler: c, builder: &builder{Func: f}, vars: 1, changed: stores{}}
	l.begin(l.block())
	in := make([]*Value, words)
	for i := range in {
		in[i] = l.emit(Param, int64(i))
	}
	return l, in
}

// jump and branch leave out a block that nothing leads to, as after a return.
// Otherwise each variable would join the ones after it with a value that it
// never has, and a loop there would go round without a way in.
func (l *lowering) jump(x *Block) {
	if l.dead() {
		l.cur = nil
		return
	}
	l.builder.jump(x)
}

func (l *lowering) branch(c *Value, yes, no *Block) {
	if l.dead() {
		l.cur = nil
		return
	}
	l.builder.branch(c, yes, no)
}

// dead says that nothing leads to the current block. A block is only lowered
// after the way into it is there.
func (l *lowering) dead() bool { return len(l.cur.Preds) == 0 && l.cur != l.Blocks[0] }

// next continues in a block of its own, and returns the one before it, whose
// variables keep their values.
func (l *lowering) next() *Block {
	x, y := l.cur, l.block()
	l.jump(y)
	l.begin(y)
	return x
}

func (l *lowering) fresh(n int) []int {
	out := make([]int, n)
	for i := range out {
		out[i] = l.vars
		l.vars++
	}
	return out
}

func (l *lowering) writes(vars []int, vs []*Value) {
	for i, n := range vars {
		l.write(n, vs[i])
	}
}

func (l *lowering) reads(vars []int) []*Value {
	out := make([]*Value, len(vars))
	for i, n := range vars {
		if n == always1 {
			out[i] = l.num(1)
			continue
		}
		out[i] = l.read(n)
	}
	return out
}

// always1 stands among the variables of a value for the number 1.
const always1 = 0

func pick[T any](xs []T, at []int) []T {
	out := make([]T, len(at))
	for i, n := range at {
		out[i] = xs[n]
	}
	return out
}

// class numbers the memory that holds word k of the elements of sequences of
// type t. Nothing else can be found there.
func (l *lowering) class(t *core.Type, k int) int {
	key := fmt.Sprintf("%s %d", t, k)
	n, ok := l.classes[key]
	if !ok {
		n = -1 - len(l.classes)
		l.classes[key] = n
	}
	return n
}

// place is a location: words in variables, or words of an element.
type place struct {
	t    *core.Type
	vars []int

	base *Value
	elem *core.Type
	at   []int
	// frozen is where the memory was last changed, for what a function has
	// from its caller only to read.
	frozen *Block
}

func (l *lowering) get(p place) []*Value {
	if p.base == nil {
		return l.reads(p.vars)
	}
	out := make([]*Value, len(p.at))
	for i := range out {
		out[i] = l.getWord(p, i)
	}
	return out
}

func (l *lowering) getWord(p place, i int) *Value {
	if p.base == nil {
		return l.read(p.vars[i])
	}
	k := p.at[i]
	var state *Value
	if p.frozen != nil {
		state = l.readIn(l.class(p.elem, k), p.frozen)
	} else {
		state = l.read(l.class(p.elem, k))
	}
	return l.load(l.shape(p.elem).sizes[k], p.base, l.spread(p.elem).at[k], state)
}

func (l *lowering) set(p place, vs []*Value) {
	if p.base == nil {
		l.writes(p.vars, vs)
		return
	}
	for i, k := range p.at {
		v := l.store(l.shape(p.elem).sizes[k], vs[i], p.base, l.spread(p.elem).at[k])
		l.alters(p.elem, k, v)
	}
}

// alters says that v changed word k of elements of type t.
func (l *lowering) alters(t *core.Type, k int, v *Value) {
	l.write(l.class(t, k), v)
	l.changed[t.String()] = t
}

// altered says that a call may have changed all elements in such memory.
func (l *lowering) altered(what stores, call *Value) {
	for _, n := range slices.Sorted(maps.Keys(what)) {
		for k := range l.words(what[n]) {
			l.alters(what[n], k, call)
		}
	}
}

// admits compares what the code of a function changes with what was said of it. Whoever calls it
// goes on with what it read before, unless that was said. What is missing is given back, and then
// the program is made again. The tests want a failure instead, since a word that somebody forgot
// would only make the compiler slow, and nobody would see it.
func (l *lowering) admits(name string, said stores) (missing stores) {
	for n, t := range l.changed {
		if said[n] != nil {
			continue
		}
		if Careful && !l.trial.Repairs {
			panic(fmt.Sprintf("%s changes elements of type %s and does not say so", name, n))
		}
		if missing == nil {
			missing = stores{}
		}
		missing[n], l.lacks = t, true
	}
	return missing
}

// says notes what a piece of code changes, with what was found when the program was made before.
func (c *compiler) says(name string, changes stores) stores {
	if more := c.more[name]; c.trial.Forgets != "" && strings.HasPrefix(name, c.trial.Forgets+" ") {
		changes = more
	} else if more != nil {
		changes = maps.Clone(changes)
		maps.Copy(changes, more)
	}
	c.said[name] = changes
	return changes
}

// keeps is admits for a piece of code, of which more has what is missing.
func (l *lowering) keeps(name string, said stores) {
	if missing := l.admits(name, said); missing != nil {
		maps.Copy(missing, l.more[name])
		l.more[name] = missing
	}
}

// fill stores an element in memory that nothing has read yet.
func (l *lowering) fill(base *Value, t *core.Type, vs []*Value) {
	for k, v := range vs {
		l.store(l.shape(t).sizes[k], v, base, l.spread(t).at[k])
	}
}

func (l *lowering) element(ptr, i *Value, t *core.Type) *Value {
	return l.op(Add, ptr, l.op(Mul, i, l.num(l.spread(t).stride)))
}

func upTo(n int) []int {
	out := make([]int, n)
	for i := range out {
		out[i] = i
	}
	return out
}

func (l *lowering) place(e *core.Expr) place {
	switch e.Kind {
	case core.Var:
		return place{t: e.Type, vars: l.frame.vars[e.Name], frozen: l.frozen[e.Name]}
	case core.Shown:
		p := l.place(e.Args[0])
		p.t = e.Type
		return p
	case core.Field:
		p := l.place(e.Args[0])
		if e.Apart {
			l.alone(p, e.Args[0].Type)
		}
		return l.field(p, e.Args[0].Type, e.Variant, e.Index)
	case core.Index:
		var p place
		var i *Value
		if parts(e) { // the number may come from what takes another Shared
			i = l.value(e.Args[1])[0]
			p = l.place(e.Args[0])
		} else {
			p = l.place(e.Args[0])
			i = l.value(e.Args[1])[0]
		}
		t := e.Args[0].Type.Elem
		ptr := l.getWord(p, 0)
		if t.Kind == core.U8 {
			n := l.getWord(p, 1)
			for of := e.Args[0]; of.Kind == core.Field; of = of.Args[0] {
				if !l.prog.Type(of.Args[0].Type.Name).Struct {
					l.only([]*Value{n})
				}
			}
			l.lists = append(l.lists, [2]*Value{ptr, n})
			if x := l.cased[n]; x != nil {
				x.facts = append(x.facts, long(n)...)
			}
		}
		return l.behind(p, l.element(ptr, i, t), t)
	}
	vars := l.fresh(l.words(e.Type))
	l.writes(vars, l.value(e))
	return place{t: e.Type, vars: vars}
}

// behind gives the place of an element, or of a part in memory of its own, that
// is reached through p.
func (l *lowering) behind(p place, base *Value, t *core.Type) place {
	return place{t: t, base: base, elem: t, at: upTo(l.words(t)), frozen: p.frozen}
}

// field gives the place of a field of the value of type t at p.
func (l *lowering) field(p place, t *core.Type, variant, i int) place {
	f := l.prog.Type(t.Name).Machine[variant].Fields[i]
	p = l.inside(p, l.shape(t).fields[variant][i], f.Type)
	if f.Boxed {
		return l.behind(p, l.getWord(p, 0), f.Type)
	}
	return p
}

// piece gives the words of a field, and its type. What lies in memory of its own
// is seen as a list of one.
func (l *lowering) piece(t *core.Type, variant, i int, v []*Value) (*core.Type, []*Value) {
	f := l.prog.Type(t.Name).Machine[variant].Fields[i]
	words := pick(v, l.shape(t).fields[variant][i])
	if f.Boxed {
		return &core.Type{Kind: core.Vec, Elem: f.Type}, append(words, l.num(1), l.num(1))
	}
	return f.Type, words
}

func (l *lowering) inside(p place, words []int, t *core.Type) place {
	p.t = t
	if p.base == nil {
		p.vars = pick(p.vars, words)
	} else {
		p.at = pick(p.at, words)
	}
	return p
}

func (l *lowering) value(e *core.Expr) []*Value {
	one := func(v *Value) []*Value { return []*Value{v} }
	switch e.Kind {
	case core.Num:
		return one(l.num(word(e.Num)))
	case core.Truth:
		return one(l.num(truth(e.Name == "True")))
	case core.Text:
		data := l.num(0)
		if e.Name != "" {
			data = l.emit(Data, 0)
			data.Sym = e.Name
		}
		out := []*Value{data, l.num(int64(len(e.Name)))}
		if e.Type.Kind == core.Vec {
			return l.clone(&core.Type{Kind: core.Slice, Elem: &core.Type{Kind: core.U8}}, out, true)
		}
		return out
	case core.Var, core.Field, core.Index, core.Shown:
		p := l.place(e)
		out := l.get(p)
		switch {
		case e.Move && e.Kind == core.Field:
			l.movedPart(e, p)
		case e.Move:
			l.moved(l.frame.vars[core.Root(e).Name])
		}
		return out
	case core.Borrow:
		vs := l.value(e.Args[0])
		if e.Type != nil && e.Type.Kind == core.Slice {
			vs = vs[:2]
		} else if e.Type != nil && e.Type.Kind == core.Vec && len(vs) == 2 {
			vs = append(slices.Clone(vs), vs[1]) // a list that is only read has no more room
		}
		return vs
	case core.SliceOf:
		s := l.value(e.Args[0])
		from, to := l.value(e.Args[1])[0], l.value(e.Args[2])[0]
		l.part(from, to, s[1])
		return []*Value{l.element(s[0], from, e.Type.Elem), l.op(Sub, to, from)}
	case core.Fit:
		return l.value(e.Args[0])
	case core.Real:
		return one(l.num(int64(e.Num.Uint64())))
	case core.Math:
		return one(l.math(e))
	case core.Neg:
		if e.Type.Kind == core.Float {
			return one(l.emit(FNeg, 0, l.value(e.Args[0])[0]))
		}
		return one(l.op(Sub, l.num(0), l.value(e.Args[0])[0]))
	case core.Add, core.Sub, core.Mul, core.Div, core.Mod:
		if e.Wraps && e.Kind == core.Mod {
			return l.value(e.Args[0]) // the machine drops what is above
		}
		if e.Wraps && e.Kind == core.Div {
			by := e.Args[0].Args
			return one(l.emit(High, 0, l.value(by[0])[0], l.value(by[1])[0]))
		}
		x, y := l.value(e.Args[0])[0], l.value(e.Args[1])[0]
		if e.Type.Kind == core.U64 && (e.Kind == core.Div || e.Kind == core.Mod) {
			ops := map[core.Kind]Op{core.Div: Udiv, core.Mod: Umod}
			if y = find(y); y.Op == Const && y.Imm > 0 && l.signsOf(l.fn).halved(e.Args[0]) {
				ops = map[core.Kind]Op{core.Div: Div, core.Mod: Mod}
			}
			return one(l.op(ops[e.Kind], x, y))
		}
		if e.Type.Kind == core.Float {
			return one(l.emit(map[core.Kind]Op{core.Add: FAdd, core.Sub: FSub, core.Mul: FMul, core.Div: FDiv}[e.Kind], 0, x, y))
		}
		if e.Kind == core.Div || e.Kind == core.Mod {
			return one(l.divided(map[core.Kind]Op{core.Div: Div, core.Mod: Mod}[e.Kind], e, x, y))
		}
		return one(l.op(map[core.Kind]Op{core.Add: Add, core.Sub: Sub, core.Mul: Mul}[e.Kind], x, y))
	case core.BitAnd, core.BitOr, core.BitXor, core.Shl, core.Shr:
		x, y := l.value(e.Args[0])[0], l.value(e.Args[1])[0]
		if e.Kind == core.Shr && !l.signsOf(l.fn).natural(e.Args[0]) {
			return one(l.op(Asr, x, y))
		}
		return one(l.op(map[core.Kind]Op{core.BitAnd: And, core.BitOr: Or, core.BitXor: Xor, core.Shl: Shl, core.Shr: Shr}[e.Kind], x, y))
	case core.Len:
		return l.value(e.Args[0])[1:2]
	case core.Hash:
		t := e.Args[0].Type
		seed := l.emit(Seed, 0)
		return one(l.op(Shr, l.digest(t, l.value(e.Args[0]), seed), l.num(1)))
	case core.Lt, core.Le, core.Eq, core.Ne, core.And, core.Or, core.Not, core.Is:
		if v := l.simple(e); v != nil {
			return one(v)
		}
		return one(l.choice(func(yes, no *Block) { l.cond(e, yes, no) }))
	case core.Cond:
		return l.eitherOf(l.words(e.Type), func(yes, no *Block) { l.cond(e.Args[0], yes, no) }, func(yes bool) []*Value {
			if yes {
				return l.value(e.Args[1])
			}
			return l.value(e.Args[2])
		})
	case core.Make:
		s := l.shape(e.Type)
		out := make([]*Value, len(s.sizes))
		var held []int
		if !l.prog.Type(e.Type.Name).Struct {
			out[0] = l.num(int64(e.Variant))
		}
		for i, a := range e.Args {
			vs := l.value(a)
			f := l.prog.Type(e.Type.Name).Machine[e.Variant].Fields[i]
			if l.isShared(e.Type) {
				vs = []*Value{l.shared(f.Type, vs)}
			} else if f.Boxed {
				id := l.keep(f.Type, vs)
				box := l.emit(Alloc, 0, l.num(l.spread(f.Type).stride))
				l.let(id)
				l.fill(box, f.Type, vs)
				vs = []*Value{box}
				held = append(held, l.keep(&core.Type{Kind: core.Vec, Elem: f.Type}, []*Value{box, l.num(1), l.num(1)}))
			} else if f.Mode != core.Ref {
				held = append(held, l.keep(f.Type, vs))
			}
			for k, w := range s.fields[e.Variant][i] {
				out[w] = vs[k]
			}
		}
		l.let(held...)
		for i := range out {
			if out[i] == nil {
				out[i] = l.num(0)
			}
		}
		return out
	case core.ListOf:
		if e.Table() {
			return l.table(e)
		}
		t := e.Type.Elem
		parts, held := l.values(e.Args, t)
		n := l.num(int64(len(parts)))
		if len(parts) == 0 {
			return []*Value{n, n, n}
		}
		ptr := l.emit(Alloc, 0, l.num(int64(len(parts))*l.spread(t).stride))
		l.let(held...)
		for i, vs := range parts {
			l.fill(l.op(Add, ptr, l.num(int64(i)*l.spread(t).stride)), t, vs)
		}
		return []*Value{ptr, n, n}
	case core.Call:
		return l.call(e, nil, nil)
	case core.Builtin:
		return l.builtin(e)
	case core.All, core.Any:
		return one(l.choice(func(yes, no *Block) { l.finds(e, yes, no) }))
	case core.Each:
		return l.makes(e)
	case core.Start:
		return one(l.coroutine(e))
	case core.Channel:
		return l.opened(e)
	case core.Publish:
		return one(l.published(e))
	}
	panic("value has no machine code at " + e.Pos.String())
}

// values gives those of several expressions of type t, and holds them.
func (l *lowering) values(es []*core.Expr, t *core.Type) (out [][]*Value, held []int) {
	for _, e := range es {
		vs := l.value(e)
		out, held = append(out, vs), append(held, l.keep(t, vs))
	}
	return out, held
}

// word gives the bits of a number.
func word(n *big.Int) int64 {
	if n.Sign() < 0 {
		return n.Int64()
	}
	return int64(new(big.Int).And(n, new(big.Int).SetUint64(math.MaxUint64)).Uint64())
}

// table gives a list of fixed numbers, which lies in the program.
func (l *lowering) table(e *core.Expr) []*Value {
	size := l.spread(e.Type.Elem).stride
	var data []byte
	for _, a := range e.Args {
		n := a.Fixed()
		data = append(data, binary.LittleEndian.AppendUint64(nil, uint64(word(n)))[:size]...)
	}
	at := l.emit(Data, 0)
	at.Sym = string(data)
	out := []*Value{at, l.num(int64(len(e.Args)))}
	if e.Type.Kind == core.Vec {
		return l.clone(&core.Type{Kind: core.Slice, Elem: e.Type.Elem}, out, true)
	}
	return out
}

// less gives the truth of a comparison of two numbers.
func (l *lowering) less(e *core.Expr) *Value {
	op := map[core.Kind]Op{core.Lt: Lt, core.Le: Le}[e.Kind]
	x, y := l.value(e.Args[0])[0], l.value(e.Args[1])[0]
	if e.Args[0].Type.Kind == core.Float {
		return l.emit(map[Op]Op{Lt: FLt, Le: FLe}[op], 0, x, y)
	}
	// The other side may be of a smaller type, such as u8. It is never negative either.
	if e.Args[0].Type.Kind == core.U64 || e.Args[1].Type.Kind == core.U64 {
		op = map[Op]Op{Lt: Ult, Le: Ule}[op]
	}
	return l.op(op, x, y)
}

// math applies a function of floats. A float and its bits are one word.
func (l *lowering) math(e *core.Expr) *Value {
	var args []*Value
	for _, a := range e.Args {
		args = append(args, l.value(a)[0])
	}
	if e.Name == "bits" || e.Name == "ofBits" {
		return args[0]
	}
	return l.emit(map[string]Op{"": FOf, "abs": FAbs, "sqrt": FSqrt, "floor": FFloor, "ceil": FCeil, "fma": FMA, "trunc": Trunc, "isNan": FNaN}[e.Name], 0, args...)
}

// choice gives 1 or 0, depending on where decide goes.
func (l *lowering) choice(decide func(yes, no *Block)) *Value {
	return l.either(decide, func(yes bool) *Value {
		if yes {
			return l.num(1)
		}
		return l.num(0)
	})
}

// either gives one of two values, depending on where decide goes.
func (l *lowering) either(decide func(yes, no *Block), give func(yes bool) *Value) *Value {
	return l.eitherOf(1, decide, func(yes bool) []*Value { return []*Value{give(yes)} })[0]
}

// eitherOf is either for a value of n words.
func (l *lowering) eitherOf(n int, decide func(yes, no *Block), give func(yes bool) []*Value) []*Value {
	yes, no, end := l.block(), l.block(), l.block()
	out := l.fresh(n)
	set := func(vs []*Value) {
		for i, x := range out {
			l.write(x, vs[i])
		}
		l.jump(end)
	}
	decide(yes, no)
	l.begin(yes)
	set(give(true))
	l.begin(no)
	set(give(false))
	l.begin(end)
	vs := make([]*Value, n)
	for i, x := range out {
		vs[i] = l.read(x)
	}
	return vs
}

// simple gives the truth of a condition that needs no jump, or nil. Both sides
// of an and or an or are then computed.
func (l *lowering) simple(e *core.Expr) *Value {
	if !l.cheap(e, 5) {
		return nil
	}
	switch e.Kind {
	case core.Not:
		return l.not(l.simple(e.Args[0]))
	case core.And, core.Or:
		x, y := l.simple(e.Args[0]), l.simple(e.Args[1])
		if e.Kind == core.And {
			// A length is never negative, so one comparison of numbers without
			// a sign tells whether an index is in range.
			if x.Op == Le && isConst(x.Args[0], 0) && y.Op == Lt && y.Args[0] == x.Args[1] && e.Args[1].Kind == core.Lt && e.Args[1].Args[1].Kind == core.Len {
				in := l.op(Ult, y.Args[0], y.Args[1])
				in.Ranged = in.Op == Ult
				return in
			}
			return l.op(And, x, y)
		}
		// Written with and, so that x < 'a' or x > 'z' is one comparison too.
		if v := l.within(l.not(x), l.not(y)); v != nil {
			return l.not(v)
		}
		return l.op(Or, x, y)
	case core.Is:
		if l.prog.Type(e.Args[0].Type.Name).Struct {
			return l.num(1)
		}
		return l.op(Eq, l.getWord(l.place(e.Args[0]), 0), l.num(int64(e.Variant)))
	case core.Lt, core.Le, core.Eq, core.Ne:
		if e.Kind == core.Lt || e.Kind == core.Le {
			return l.less(e)
		}
		x, y := l.value(e.Args[0])[0], l.value(e.Args[1])[0]
		return l.op(map[core.Kind]Op{core.Eq: Eq, core.Ne: Ne}[e.Kind], x, y)
	}
	return l.value(e)[0]
}

// cheap says whether a condition takes at most a few steps, none of which can
// go wrong when it is not needed.
func (l *lowering) cheap(e *core.Expr, budget int) bool {
	var steps func(e *core.Expr, inside bool) int
	steps = func(e *core.Expr, inside bool) int {
		n := 0
		switch e.Kind {
		case core.Num, core.Truth, core.Var, core.Fit, core.Real:
		case core.Not, core.Neg, core.Add, core.Sub, core.Mul, core.Math, core.BitAnd, core.BitOr, core.BitXor, core.Shl, core.Shr:
			n = 1
		case core.Mod:
			if !e.Wraps {
				return 100
			}
		case core.And, core.Or:
			n, inside = 1, true
		case core.Eq, core.Ne, core.Lt, core.Le:
			if n = 1; !scalar(e.Args[0].Type) {
				return 100
			}
		case core.Field, core.Len, core.Is:
			if core.Root(e.Args[0]) == nil {
				return 100
			}
			// A field in memory of its own is only there if the value is of its case, which the
			// other side of an and may be what tells.
			if e.Kind == core.Field && l.prog.Type(e.Args[0].Type.Name).Machine[e.Variant].Fields[e.Index].Boxed {
				if inside {
					return 100
				}
				n = 1
			}
		case core.Index:
			if inside {
				return 100
			}
			n = 1
		default:
			return 100
		}
		for i, a := range e.Args {
			n += steps(a, inside || i > 0 && (e.Kind == core.And || e.Kind == core.Or))
		}
		return n
	}
	if e.Kind != core.And && e.Kind != core.Or && e.Kind != core.Not {
		budget = 99
	}
	return steps(e, false) <= budget
}

// cond goes to yes or no, by whether e is true.
func (l *lowering) cond(e *core.Expr, yes, no *Block) {
	if v := l.simple(e); v != nil {
		l.branch(v, yes, no)
		return
	}
	switch e.Kind {
	case core.Not:
		l.cond(e.Args[0], no, yes)
	case core.And, core.Or:
		mid := l.block()
		if e.Kind == core.And {
			l.cond(e.Args[0], mid, no)
		} else {
			l.cond(e.Args[0], yes, mid)
		}
		l.begin(mid)
		l.cond(e.Args[1], yes, no)
	case core.Eq:
		x, y := e.Args[0], e.Args[1]
		l.equal(x.Type, y.Type, l.value(x), l.value(y), yes, no)
	case core.Ne:
		x, y := e.Args[0], e.Args[1]
		l.equal(x.Type, y.Type, l.value(x), l.value(y), no, yes)
	case core.Lt, core.Le:
		l.branch(l.less(e), yes, no)
	case core.All, core.Any:
		l.finds(e, yes, no)
	case core.Is:
		l.branch(l.op(Eq, l.value(e.Args[0])[0], l.num(int64(e.Variant))), yes, no)
	case core.Call:
		if vs := l.call(e, yes, no); vs != nil {
			l.branch(vs[0], yes, no)
		}
	default:
		l.branch(l.value(e)[0], yes, no)
	}
}

func (l *lowering) lower(b []*core.Stmt) {
	for _, s := range b {
		if !s.Ghost {
			l.stmt(s)
		}
	}
}

func (l *lowering) stmt(s *core.Stmt) {
	outer := l.here
	l.here = &Place{l.called(l.fn.Name), s.Pos}
	defer func() { l.here = outer }()
	switch s.Kind {
	case core.Let:
		if s.Later {
			l.frame.vars[s.Name] = l.fresh(l.words(s.Type))
			return
		}
		l.bind(s.Name, s.Type, l.value(s.Expr))
		if l.fn.Locals[s.Name].Mode == core.Own {
			l.owns(s.Type, l.frame.vars[s.Name], false)
		}
	case core.Assign:
		vs := l.value(s.Expr)
		id := l.keep(s.Place.Type, vs)
		p := l.place(s.Place)
		l.drops(s.Drops)
		l.let(id)
		var old []*Value
		if s.DropOld {
			old = l.get(p)
		}
		l.set(p, vs)
		if s.Place.Kind == core.Var && l.fn.Locals[s.Place.Name].Mode == core.Own {
			l.owns(p.t, p.vars, false)
		}
		if s.DropOld {
			l.drop(p.t, old)
		}
	case core.Do:
		l.value(s.Expr)
	case core.Block:
		l.lower(s.Then)
	case core.If:
		if e := pushes([]*core.Stmt{s}); e != nil {
			vars := l.fresh(1)
			l.pushed([]*core.Stmt{s}, vars)
			l.apply(e, l.reads(vars))
			return
		}
		if s.Leads {
			l.led(s)
			return
		}
		yes, no, end := l.block(), l.block(), l.block()
		l.cond(s.Expr, yes, no)
		w := &ways{first: l.held}
		l.begin(yes)
		l.lower(s.Then)
		l.leads(w, end)
		l.begin(no)
		l.lower(s.Else)
		l.leads(w, end)
		l.meet(w, end)
	case core.While:
		l.while(s)
	case core.Match:
		l.match(s)
	case core.Free:
		l.drops(s.Drops)
	case core.Lead:
		l.drops(s.Drops)
		to := l.leading[s.Name]
		if !l.dead() {
			to.held = l.held
		}
		l.jump(to.at)
		l.begin(l.block())
	case core.Break:
		l.drops(s.Drops)
		r := l.loops[len(l.loops)-1]
		if !l.dead() {
			r.left = l.held
		}
		l.jump(r.end)
		l.begin(l.block())
	case core.Continue:
		l.drops(s.Drops)
		r := l.loops[len(l.loops)-1]
		if r.next == nil {
			r.next = l.block()
		}
		l.jump(r.next)
		l.begin(l.block())
	case core.Return:
		l.finish(s)
		l.begin(l.block())
	}
}

// lead is a block that several ways go to, and what is held there.
type lead struct {
	at   *Block
	held []hold
}

// led lowers an If whose Else runs where a Lead in Then goes there.
func (l *lowering) led(s *core.Stmt) {
	to, end := &lead{at: l.block(), held: l.held}, l.block()
	if l.leading == nil {
		l.leading = map[string]*lead{}
	}
	l.leading[s.Name] = to
	w := &ways{first: l.held}
	l.lower(s.Then)
	l.leads(w, end)
	l.held = to.held
	l.begin(to.at)
	l.lower(s.Else)
	l.leads(w, end)
	l.meet(w, end)
}

// ways keeps apart what is held on several ways that begin alike. Those that
// meet again hold the same then.
type ways struct{ first, last []hold }

// leads ends one of the ways by going to a block, and goes back to where the next
// one begins.
func (l *lowering) leads(w *ways, end *Block) {
	if !l.dead() {
		w.last = l.held
	}
	l.held = w.first
	l.jump(end)
}

func (l *lowering) meet(w *ways, end *Block) {
	l.held = w.last
	l.begin(end)
}

func last(b []*core.Stmt) int {
	at := len(b) - 1
	for at >= 0 && b[at].Ghost {
		at--
	}
	return at
}

// pushes says that every way through b ends by adding one word to the same
// sequence. One of those statements stands for all.
func pushes(b []*core.Stmt) *core.Expr {
	at := last(b)
	if at < 0 {
		return nil
	}
	switch s := b[at]; {
	case s.Kind == core.If:
		x, y := pushes(s.Then), pushes(s.Else)
		if x != nil && y != nil && x.Args[0].Args[0].Name == y.Args[0].Args[0].Name {
			return x
		}
	case s.Kind == core.Do && s.Expr.Kind == core.Builtin && s.Expr.Name == "push":
		if e := s.Expr; e.Args[0].Args[0].Kind == core.Var && scalar(e.Args[1].Type) {
			return e
		}
	}
	return nil
}

// pushed runs b but for the last step, and keeps the word to be added in vars.
func (l *lowering) pushed(b []*core.Stmt, vars []int) {
	at := last(b)
	l.lower(b[:at])
	s := b[at]
	if s.Kind == core.Do {
		l.writes(vars, l.value(s.Expr.Args[1]))
		return
	}
	yes, no, end := l.block(), l.block(), l.block()
	l.cond(s.Expr, yes, no)
	w := &ways{first: l.held}
	l.begin(yes)
	l.pushed(s.Then, vars)
	l.leads(w, end)
	l.begin(no)
	l.pushed(s.Else, vars)
	l.leads(w, end)
	l.meet(w, end)
}

func (l *lowering) bind(name string, t *core.Type, vs []*Value) {
	vars := l.fresh(l.words(t))
	l.frame.vars[name] = vars
	l.writes(vars, vs)
}

func (l *lowering) drops(names []string) {
	if l.apart(names) {
		return
	}
	for _, n := range names {
		l.split(n)
		t, vars := l.owner(n)
		vs := l.reads(vars)
		l.moved(vars)
		l.drop(t, vs)
	}
}

func (l *lowering) finish(s *core.Stmt) {
	if l.yes != nil && len(s.Drops) == 0 {
		l.cond(s.Expr, l.yes, l.no)
		return
	}
	var vs []*Value
	if s.Expr != nil {
		vs = l.value(s.Expr)
		defer l.let(l.keep(l.fn.Result, vs))
	}
	l.drops(s.Drops)
	switch {
	case l.yes != nil:
		l.branch(vs[0], l.yes, l.no)
	case l.done != nil:
		l.writes(l.out, vs)
		l.jump(l.done)
	default:
		l.leave(vs)
	}
}

// round is a loop whose body is lowered. Its next block, which comes before the
// next round, is only there when a continue leads to it.
type round struct {
	next, end *Block
	left      []hold // what is held where a break leads out
}

// while tests its condition before the loop and again at the end of each
// round, so that a round takes one jump.
func (l *lowering) while(s *core.Stmt) {
	before, body, end := l.block(), l.block(), l.block()
	held := l.held
	done := end // where the condition leads out
	if len(s.Else) > 0 {
		done = l.block()
	}
	again := func(to *Block) {
		if s.Expr.Endless() {
			l.jump(to)
		} else {
			l.cond(s.Expr, to, done)
		}
	}
	again(before)
	l.begin(before)
	l.jump(body)
	l.cur = body
	r := &round{end: end}
	l.loops = append(l.loops, r)
	l.lower(s.Then)
	l.loops = l.loops[:len(l.loops)-1]
	if r.next != nil {
		l.jump(r.next)
		l.held = held
		l.begin(r.next)
	}
	back := l.block()
	again(back)
	l.begin(back)
	l.jump(body)
	l.seal(body)
	if l.held = held; s.Expr.Endless() {
		l.held = r.left
	} else if done != end {
		l.begin(done)
		l.lower(s.Else)
		l.jump(end)
	}
	l.begin(end)
}

func (l *lowering) match(s *core.Stmt) {
	p := l.place(s.Expr)
	d := l.prog.Type(s.Expr.Type.Name)
	end := l.block()
	if s.Move && s.Expr.Kind == core.Var {
		l.moved(p.vars)
	}
	w := &ways{first: l.held}
	for i, a := range s.Arms {
		next := l.block()
		if i < len(s.Arms)-1 {
			arm := l.block()
			l.branch(l.op(Eq, l.getWord(p, 0), l.num(int64(a.Variant))), arm, next)
			l.begin(arm)
		}
		for k, n := range a.Binds {
			if n == "_" {
				continue
			}
			f := d.Machine[a.Variant].Fields[k]
			at := l.field(p, s.Expr.Type, a.Variant, k)
			vs := l.get(at)
			if l.bind(n, f.Type, vs); !d.Struct {
				l.only(vs)
			}
			if f.Boxed && s.Move {
				l.emit(Free, 0, at.base, l.num(l.spread(f.Type).stride))
			}
			if s.Move && f.Mode != core.Ref {
				l.owns(f.Type, l.frame.vars[n], false)
			}
		}
		l.lower(a.Body)
		l.leads(w, end)
		l.begin(next)
	}
	l.meet(w, end)
}

// called gives the name that the program text has for a function.
func (c *compiler) called(name string) string {
	if of := c.names[name]; of != "" {
		return of
	}
	return name
}

func isView(p core.Param) bool { return p.Type.Kind == core.Slice }

// seen gives the type of what a view shows, and any other type as it is.
func seen(t *core.Type) *core.Type {
	if t.Kind == core.Lent {
		return t.Elem
	}
	return t
}

// inline says whether a call of f is best replaced by its code.
func (l *lowering) inline(f *core.Fn) bool {
	// Small functions full of calls of others multiply, so there is an end for them too.
	return l.graph.inside[f.Name] && (l.graph.small(f.Name) && len(l.Blocks) < 5000 || l.graph.sites[f.Name] == 1 && len(l.Blocks) < 2000)
}

// call gives the result of a call. With yes and no it may instead go to one of
// them by the result, and give nothing.
func (l *lowering) call(e *core.Expr, yes, no *Block) []*Value {
	f := l.prog.Fn(e.Name)
	if f.Constant {
		return l.constant(f)
	}
	in := make([][]*Value, len(f.Params))
	out := make([]*place, len(f.Params))
	changes := false
	var held []int
	for i, p := range f.Params {
		a := e.Args[i]
		if p.Mode == core.MutRef {
			if changes = true; !parts(a.Args[0]) {
				at := l.place(a.Args[0])
				out[i] = &at
			}
			continue
		}
		in[i] = l.value(a)[:l.words(p.Type)]
		if p.Mode == core.Own {
			held = append(held, l.keep(p.Type, in[i]))
		}
	}
	for i, p := range f.Params {
		// After all that may take another Shared of the same value.
		if p.Mode == core.MutRef && out[i] == nil {
			at := l.place(e.Args[i].Args[0])
			out[i] = &at
		}
	}
	// From here on the function that is called has what it takes.
	l.let(held...)
	before := l.held
	for i, p := range out {
		if p != nil {
			in[i] = l.get(*p)[:l.words(f.Params[i].Type)]
		}
	}
	gives := func(i int) bool { return out[i] != nil && !isView(f.Params[i]) }
	back := func(i int, vs []*Value) {
		if gives(i) {
			l.set(*out[i], vs)
		}
	}
	if vs, ok := l.instruct(f, in); ok {
		return vs
	}
	if vs, ok := l.skill(f, in); ok {
		return vs
	}
	if g := l.instead(f); g != nil || !l.inline(f) {
		var end *Block
		var given []int
		if g == nil {
			g = f
			if s := l.graph.soon(f); s != nil && l.graph.circles[l.Name] {
				// Half of the calls of a function that takes a tree apart find nothing to
				// do. The caller asks for that itself.
				outer := l.frame
				l.frame = l.enter(f, in)
				given = l.fresh(l.words(f.Result))
				ends, goes := l.block(), l.block()
				end = l.block()
				l.cond(s.Expr, ends, goes)
				l.begin(ends)
				l.writes(given, l.value(s.Then[len(s.Then)-1].Expr))
				l.jump(end)
				l.frame = outer
				l.begin(goes)
			}
		}
		for i, p := range f.Params {
			if out[i] != nil {
				l.lends(e.Args[i].Args[0], p.Type, *out[i], i, nil)
			}
		}
		result, changed := l.asks(g, in)
		l.held = before
		for i := range f.Params {
			back(i, changed[i])
		}
		if end == nil {
			return result
		}
		l.writes(given, result)
		l.jump(end)
		l.begin(end)
		return l.reads(given)
	}
	outer := l.frame
	inner := l.enter(f, in)
	for i, p := range f.Params {
		if out[i] != nil {
			l.lends(e.Args[i].Args[0], p.Type, *out[i], i, inner.vars[p.Name])
		}
	}
	l.takes(f, inner)
	for i, p := range f.Params {
		// What the caller may only read stays as it is for the whole call.
		a := e.Args[i]
		if a.Kind == core.Borrow {
			a = a.Args[0]
		}
		if at := outer.frozen[a.Name]; a.Kind == core.Var && at != nil && inner.frozen[p.Name] != nil {
			inner.frozen[p.Name] = at
		}
	}
	if yes != nil && !changes {
		inner.yes, inner.no = yes, no
	} else {
		inner.done, inner.out = l.block(), l.fresh(l.words(f.Result))
	}
	l.frame = inner
	l.lower(f.Body)
	l.frame = outer
	l.held = before
	if inner.done == nil {
		return nil
	}
	l.jump(inner.done)
	l.begin(inner.done)
	for i, p := range f.Params {
		// Only what goes back is read, as each read here may join the ways out.
		if gives(i) {
			back(i, l.reads(inner.vars[p.Name]))
		}
	}
	return l.reads(inner.out)
}

// takes holds what a function got for itself. A private method may get a value
// whose invariants do not hold.
func (l *lowering) takes(f *core.Fn, inner *frame) {
	for i, p := range f.Params {
		if p.Mode == core.Own {
			l.owns(p.Type, inner.vars[p.Name], f.Private && i == 0 && p.Name == "self")
		}
	}
}

func (l *lowering) enter(f *core.Fn, in [][]*Value) *frame {
	inner := &frame{fn: f, vars: map[string][]int{}, frozen: map[string]*Block{}}
	outer := l.frame
	l.frame = inner
	for i, p := range f.Params {
		l.bind(p.Name, p.Type, in[i])
	}
	l.learn(f)
	at := l.next()
	for _, p := range f.Params {
		if p.Mode == core.Ref || p.Mode == core.Own && isView(p) {
			inner.frozen[p.Name] = at
		}
	}
	l.frame = outer
	return inner
}

// passing says how the words of a call travel.
type passing struct {
	in []bool // whether a parameter goes by address
	// out says that the result does; its address follows the parameters.
	out bool
}

func (l *layouts) passing(f *core.Fn) passing {
	p := passing{in: make([]bool, len(f.Params))}
	in, out := 1, l.words(f.Result)
	if out > wide {
		p.out, out = true, 0
	}
	for i, q := range f.Params {
		n := l.words(q.Type)
		if p.in[i] = n > wide; p.in[i] {
			n = 1
		}
		in += n
		if q.Mode == core.MutRef && !isView(q) && !p.in[i] {
			out += n
		}
	}
	for in > Registers || out > Registers {
		big, most := -1, 1
		for i, q := range f.Params {
			if n := l.words(q.Type); !p.in[i] && n > most {
				big, most = i, n
			}
		}
		if big < 0 {
			unsupported("%s takes more than %d single values", f.Name, Registers-1) // one is for where a large result goes
		}
		p.in[big] = true
		in -= most - 1
		if q := f.Params[big]; q.Mode == core.MutRef && !isView(q) {
			out -= most
		}
	}
	return p
}

// wrote says that a call changed all the memory that f may change.
func (l *lowering) wrote(f *core.Fn, call *Value) {
	l.altered(l.graph.writes[f.Name], call)
}

// invoke calls the code of f, and returns its result and what became of the
// parameters it changes.
func (l *lowering) invoke(f *core.Fn, in [][]*Value) (result []*Value, changed [][]*Value) {
	if f.On != nil {
		return l.system(f, in)
	}
	if !f.Extern {
		l.function(f)
	}
	how := l.passing(f)
	var words []*Value
	slots := make([]*Value, len(f.Params))
	used := int64(0)
	slot := func(n int) *Value {
		v := l.emit(Slot, used)
		used += int64(8 * n)
		return v
	}
	for i := range f.Params {
		if !how.in[i] {
			words = append(words, in[i]...)
			continue
		}
		slots[i] = slot(len(in[i]))
		for k, v := range in[i] {
			l.store(8, v, slots[i], int64(8*k))
		}
		words = append(words, slots[i])
	}
	var home *Value
	if how.out {
		home = slot(l.words(f.Result))
		words = append(words, home)
	}
	if l.guards {
		l.answers = func(param int, word func(*Value) Word) (out []Word) {
			p := f.Params[param]
			if isView(p) {
				return nil
			}
			if slots[param] != nil {
				for k := range in[param] {
					w := word(slots[param])
					w.From, w.N = Behind, int64(8*k)
					out = append(out, w)
				}
				return out
			}
			at := 0
			if !how.out {
				at = l.words(f.Result)
			}
			for i, q := range f.Params[:param] {
				if q.Mode == core.MutRef && !isView(q) && slots[i] == nil {
					at += l.words(q.Type)
				}
			}
			for k := range in[param] {
				out = append(out, Word{From: Given, N: int64(at + k)})
			}
			return out
		}
	}
	name := f.Name
	if f.Extern {
		name = "." + f.Name
	}
	call := l.risky(used, name, words...)
	l.wrote(f, call)
	at := int64(0)
	collect := func(from *Value, t *core.Type) []*Value {
		sizes := l.shape(t).sizes
		out := make([]*Value, len(sizes))
		for k := range out {
			if from != nil {
				out[k] = l.load(8, from, int64(8*k), call)
			} else {
				out[k] = l.emit(Result, at, call)
				at++
			}
			out[k].Half = sizes[k] <= 4
		}
		return out
	}
	result = collect(home, f.Result)
	changed = make([][]*Value, len(f.Params))
	for i, p := range f.Params {
		if p.Mode == core.MutRef && !isView(p) {
			changed[i] = collect(slots[i], p.Type)
		}
	}
	return result, changed
}

func (c *compiler) later(name string, run func()) {
	if !c.queued[name] {
		c.queued[name] = true
		c.queue = append(c.queue, run)
	}
}

// function makes the code of f, once.
func (c *compiler) function(f *core.Fn) {
	c.later("fn "+f.Name, func() {
		how := c.passing(f)
		words := 0
		for i, p := range f.Params {
			if how.in[i] {
				words++
			} else {
				words += c.words(p.Type)
			}
		}
		if how.out {
			words++
		}
		l, regs := c.start(f.Name, words)
		l.Deep = c.graph.circles[f.Name]
		in := make([][]*Value, len(f.Params))
		home := make([]*Value, len(f.Params))
		given := l.emit(Start, 0)
		given.State = true
		for i, p := range f.Params {
			n := c.words(p.Type)
			if !how.in[i] {
				in[i], regs = regs[:n], regs[n:]
				for k, size := range c.shape(p.Type).sizes {
					in[i][k].Half = size <= 4
				}
				continue
			}
			home[i], regs = regs[0], regs[1:]
			for k := range n {
				in[i] = append(in[i], l.load(8, home[i], int64(8*k), given))
				in[i][k].Half = c.shape(p.Type).sizes[k] <= 4
			}
		}
		l.frame = l.enter(f, in)
		l.gives(f, home, how.out)
		l.takes(f, l.frame)
		l.deep()
		l.leave = func(result []*Value) {
			var out []*Value
			if how.out {
				for k, v := range result {
					l.store(8, v, regs[0], int64(8*k))
				}
			} else {
				out = append(out, result...)
			}
			for i, p := range f.Params {
				if p.Mode != core.MutRef || isView(p) {
					continue
				}
				vs := l.reads(l.frame.vars[p.Name])
				if home[i] == nil {
					out = append(out, vs...)
					continue
				}
				for k, v := range vs {
					if find(v) != find(in[i][k]) {
						l.store(8, v, home[i], int64(8*k))
					}
				}
			}
			l.cur.Out = out
		}
		l.lower(f.Body)
		if f.Result.Kind == core.Unit {
			l.leave(nil)
		}
		maps.Copy(c.graph.writes[f.Name], l.admits(f.Name, c.graph.writes[f.Name]))
	})
}

func (l *lowering) builtin(e *core.Expr) []*Value {
	if e.Name == "wait" {
		return l.join(l.value(e.Args[0])[0], e.Args[0].Type.Elem, false)
	}
	if e.Args[0].Type.Kind == core.Coroutine && e.Name == "result" {
		return l.tried(e)
	}
	if t := e.Args[0].Type; t.IsEnd() && e.Name == "close" {
		l.giveUp(t, l.value(e.Args[0])[0])
		return nil
	} else if t.IsEnd() && e.Name == "clone" {
		end := l.value(e.Args[0])[0]
		l.lend(t, end)
		return []*Value{end}
	} else if t.IsEnd() && e.Name != "replace" {
		return l.talk(e)
	} else if t.Kind == core.Atomic && e.Name != "replace" {
		return l.publish(e)
	}
	if e.Name == "clone" {
		a := e.Args[0].Args[0]
		v := l.value(a)
		if l.trial.Clones {
			l.copies.count(l, func() *Value { return l.weight(e.Type, v) })
		}
		return l.clone(a.Type, v, e.Type.Kind == core.Vec && a.Type.Kind == core.Slice)
	}
	if e.Name == "append" && e.Args[1].Kind == core.ListOf {
		l.appendAll(e)
		return nil
	}
	var given []*Value
	for _, a := range e.Args[1:] {
		given = append(given, l.value(a)...)
	}
	if len(e.Args) == 2 && (e.Name == "push" || e.Name == "replace") {
		defer l.let(l.keep(e.Args[1].Type, given))
	}
	return l.apply(e, given)
}

// appendAll adds elements that are named one by one.
func (l *lowering) appendAll(e *core.Expr) {
	parts, held := l.values(e.Args[1].Args, e.Args[1].Type.Elem)
	defer l.let(held...)
	p := l.place(e.Args[0].Args[0])
	t := p.t.Elem
	v := l.get(p)
	n := l.op(Add, v[1], l.num(int64(len(parts))))
	v = l.room(v, n, t)
	for i, vs := range parts {
		at := l.element(v[0], l.op(Add, v[1], l.num(int64(i))), t)
		l.set(place{t: t, base: at, elem: t, at: upTo(l.words(t))}, vs)
	}
	v[1] = n
	l.set(p, v)
}

// apply changes a sequence, with an argument that is known.
func (l *lowering) apply(e *core.Expr, given []*Value) []*Value {
	p := l.place(e.Args[0].Args[0])
	if e.Name == "replace" {
		old := l.get(p)
		l.set(p, given)
		return old
	}
	v := l.get(p)
	t := p.t.Elem
	stride := l.spread(t).stride
	switch e.Name {
	case "swap":
		at := func(i *Value) place {
			return place{t: t, base: l.element(v[0], i, t), elem: t, at: upTo(l.words(t))}
		}
		a, b := at(given[0]), at(given[1])
		x, y := l.get(a), l.get(b)
		l.set(a, y)
		l.set(b, x)
		return nil
	case "push":
		if r := core.Root(e.Args[0].Args[0]); t.Kind == core.Coroutine && r.Name == core.Loose {
			v = l.swept(p, v, t)
		}
		v = l.room(v, l.op(Add, v[1], l.num(1)), t)
		l.set(place{t: t, base: l.element(v[0], v[1], t), elem: t, at: upTo(l.words(t))}, given)
		v[1] = l.op(Add, v[1], l.num(1))
	case "append":
		n, from := l.op(Add, v[1], given[1]), v[0]
		v = l.room(v, n, t)
		if e.Repeats() { // what is copied has moved along
			given[0] = l.op(Add, v[0], l.op(Sub, given[0], from))
		}
		if l.prog.Owns(t) {
			to := l.element(v[0], v[1], t)
			l.set(p, v) // which a clone that fails leaves as it is now
			l.each(given[0], given[1], t, func(at, i *Value) {
				defer l.let(l.hold(hold{what: all, t: t, vals: []*Value{to, i}}))
				l.set(place{t: t, base: l.element(to, i, t), elem: t, at: upTo(l.words(t))}, l.clone(t, l.at(at, t), false))
			})
			v[1] = n
			break
		}
		c := l.emit(Copy, 0, l.element(v[0], v[1], t), given[0], l.op(Mul, given[1], l.num(stride)), l.op(Mul, l.op(Sub, v[2], v[1]), l.num(stride)))
		for k := range l.words(t) {
			l.alters(t, k, c)
		}
		v[1] = n
	case "reserve":
		v = l.room(v, l.op(Add, v[1], given[0]), t)
	case "truncate":
		l.set(p, []*Value{v[0], given[0], v[2]})
		l.dropAll(t, []*Value{l.element(v[0], given[0], t), l.op(Sub, v[1], given[0])}, how{})
		return nil
	case "clear":
		l.set(p, []*Value{v[0], l.num(0), v[2]})
		l.dropAll(t, v, how{})
		return nil
	case core.Turned:
		l.surely("turn", t, stores{t.String(): t}, func(l *lowering, in []*Value) { l.turn(t, in[0], in[1]) }, v[0], v[1])
		return nil
	case takeOut:
		at := func(i *Value) place {
			return place{t: t, base: l.element(v[0], i, t), elem: t, at: upTo(l.words(t))}
		}
		n := l.op(Sub, v[1], l.num(1))
		out, last := l.get(at(given[0])), l.get(at(n))
		l.set(at(given[0]), last)
		l.set(p, []*Value{v[0], n, v[2]})
		return out
	case "pop", core.Taken:
		v[1] = l.op(Sub, v[1], l.num(1))
		l.set(p, v)
		return l.get(place{t: t, base: l.element(v[0], v[1], t), elem: t, at: upTo(l.words(t))})
	}
	l.set(p, v)
	return nil
}

// turn puts n elements in the opposite order.
func (l *lowering) turn(t *core.Type, ptr, n *Value) {
	l.each(ptr, l.op(Shr, n, l.num(1)), t, func(at, i *Value) {
		x := place{t: t, base: at, elem: t, at: upTo(l.words(t))}
		y := x
		y.base = l.element(ptr, l.op(Sub, l.op(Sub, n, l.num(1)), i), t)
		a, b := l.get(x), l.get(y)
		l.set(x, b)
		l.set(y, a)
	})
}

// room makes sure that a sequence can hold n elements.
func (l *lowering) room(v []*Value, n *Value, t *core.Type) []*Value {
	vars := l.fresh(2)
	grow, end := l.block(), l.block()
	grow.Cold = true
	l.write(vars[0], v[0])
	l.write(vars[1], v[2])
	l.branch(l.op(Le, n, v[2]), end, grow)
	l.begin(grow)
	g := l.emit(Grow, l.spread(t).stride, v[0], v[1], v[2], n)
	l.write(vars[0], l.emit(Result, 0, g))
	l.write(vars[1], l.emit(Result, 1, g))
	l.jump(end)
	l.begin(end)
	return []*Value{l.read(vars[0]), v[1], l.read(vars[1])}
}

// helper calls code that works on the words of a type. It returns n words. What
// is too much for the registers goes through the frame of the caller. Whoever adds one says what
// it changes.
func (l *lowering) helper(kind string, t *core.Type, n int, changes stores, body func(l *lowering, in []*Value) []*Value, words ...*Value) []*Value {
	return l.use(l.define(kind+" "+t.String(), len(words), n, changes, nil, body), n, words...)
}

// surely is helper for what never fails: without room on the stack the program
// ends.
func (l *lowering) surely(kind string, t *core.Type, changes stores, body func(l *lowering, in []*Value), words ...*Value) {
	l.use(l.code(kind+" "+t.String(), len(words), 0, changes, func(l *lowering, in []*Value) []*Value {
		body(l, in)
		return nil
	}), 0, words...)
}

// use calls a helper that was defined, which returns n words.
func (l *lowering) use(name string, n int, words ...*Value) []*Value {
	in, out := len(words) > Registers-1, n > Registers
	var given []*Value
	used := int64(0)
	if in {
		var home *Value
		if n == 0 && l.home != nil && len(words) <= l.homeWords {
			home = l.home
		} else {
			home = l.emit(Slot, used)
			used += int64(8 * len(words))
		}
		for k, v := range words {
			l.store(8, v, home, int64(8*k))
		}
		words = []*Value{home}
	}
	if out {
		given = append(given, l.emit(Slot, used))
		used += int64(8 * n)
	}
	given = append(given, words...)
	call := l.risky(used, name, given...)
	l.altered(l.said[name], call)
	made := make([]*Value, n)
	for i := range made {
		if out {
			made[i] = l.load(8, given[0], int64(8*i), call)
		} else {
			made[i] = l.emit(Result, int64(i), call)
		}
	}
	return made
}

// define makes sure that there is a helper of this name for so many words, which
// returns n, and gives the name. If it takes over what the words are, owned says
// what that is.
func (l *lowering) define(name string, many, n int, changes stores, owned func(in []*Value) hold, body func(l *lowering, in []*Value) []*Value) string {
	return l.code(name, many, n, changes, func(l *lowering, in []*Value) []*Value {
		if owned != nil {
			id := l.hold(owned(in))
			l.deep()
			l.let(id)
		} else {
			l.deep()
		}
		return body(l, in)
	})
}

func (l *lowering) code(name string, many, n int, changes stores, body func(l *lowering, in []*Value) []*Value) string {
	in, out := many > Registers-1, n > Registers
	changes = l.says(name, changes)
	l.later(name, func() {
		count := many
		if in {
			count = 1
		}
		if out {
			count++
		}
		m, regs := l.start(name, count)
		m.Deep, m.Helps = true, true
		m.frame = &frame{vars: map[string][]int{}}
		var to *Value
		if out {
			to, regs = regs[0], regs[1:]
		}
		if in {
			state := m.emit(Start, 0)
			state.State = true
			home := regs[0]
			if n == 0 {
				m.home, m.homeWords = home, many
			}
			regs = nil
			for k := range many {
				regs = append(regs, m.load(8, home, int64(8*k), state))
			}
		}
		result := body(m, regs)
		m.keeps(name, changes)
		if out {
			for k, v := range result {
				m.store(8, v, to, int64(8*k))
			}
			result = nil
		}
		m.cur.Out = result
	})
	return name
}

// each runs body for the elements of a sequence, given their addresses.
func (l *lowering) each(ptr, n *Value, t *core.Type, body func(at *Value, i *Value)) {
	i := l.fresh(1)[0]
	before, loop, end := l.block(), l.block(), l.block()
	l.write(i, l.num(0))
	l.branch(l.op(Lt, l.num(0), n), before, end)
	l.begin(before)
	l.jump(loop)
	l.cur = loop
	body(l.element(ptr, l.read(i), t), l.read(i))
	l.write(i, l.op(Add, l.read(i), l.num(1)))
	back := l.block()
	l.branch(l.op(Lt, l.read(i), n), back, end)
	l.begin(back)
	l.jump(loop)
	l.seal(loop)
	l.begin(end)
}

// at gives the words of the element at an address.
func (l *lowering) at(base *Value, t *core.Type) []*Value {
	return l.get(place{t: t, base: base, elem: t, at: upTo(l.words(t))})
}

// variants runs body for the variant that an enum has, or for a struct.
func (l *lowering) variants(t *core.Type, tag *Value, body func(v int)) {
	d := l.prog.Type(t.Name)
	end := l.block()
	for v := range d.Machine {
		next := l.block()
		if v < len(d.Machine)-1 {
			arm := l.block()
			l.branch(l.op(Eq, tag, l.num(int64(v))), arm, next)
			l.begin(arm)
		}
		body(v)
		l.jump(end)
		l.begin(next)
	}
	l.begin(end)
}

func (l *lowering) drop(t *core.Type, v []*Value) { l.dropped(t, v, how{}) }

// dropped frees what a value owns.
func (l *lowering) dropped(t *core.Type, v []*Value, h how) {
	h.given = h.given && l.prog.Ends(t) && !l.closes(t, h)
	switch {
	case !l.prog.Owns(t):
	case t.Kind == core.Coroutine:
		l.join(v[0], t.Elem, true)
	case t.IsEnd():
		if !h.given {
			l.giveUp(t, v[0])
		}
	case t.Kind == core.Atomic:
		l.use(l.dropper(t, how{}), 0, v...)
	case l.isShared(t):
		l.unshares(t, v[0], h)
	case t.Kind == core.Vec:
		if !l.prog.Owns(t.Elem) {
			l.emit(Free, 0, v[0], l.op(Mul, v[2], l.num(l.spread(t.Elem).stride)))
			return
		}
		if l.nests(t.Elem) {
			l.use(l.dropper(t, h), 0, v...)
			return
		}
		id := l.hold(hold{what: memory, t: t.Elem, vals: []*Value{v[0], v[2]}})
		l.dropAll(t.Elem, v, h)
		l.let(id)
		l.emit(Free, 0, v[0], l.op(Mul, v[2], l.num(l.spread(t.Elem).stride)))
	case !l.prog.Type(t.Name).Struct:
		l.use(l.dropper(t, h), 0, v...)
	case l.closes(t, h):
		f := l.prog.Fn(l.prog.Type(t.Name).Drop)
		bare := h
		bare.bare = true
		if f.Params[0].Mode != core.MutRef {
			id := l.hold(hold{t: t, vals: v, how: bare})
			l.invoke(f, [][]*Value{v})
			l.let(id)
		} else {
			self := place{t: t, vars: l.fresh(len(v))}
			l.writes(self.vars, v)
			before := l.held
			l.hold(hold{t: t, vars: self.vars, how: bare})
			l.hold(hold{what: lends, t: t, to: self, root: self.vars[0]})
			_, left := l.invoke(f, [][]*Value{v})
			l.held = before
			v = left[0]
		}
		l.dropFields(t, 0, v, bare)
	default:
		l.dropFields(t, 0, v, h)
	}
}

// dropTail drops v at the end of a helper, keeping enum variants in place when
// the value would otherwise go through a slot in the frame.
func (l *lowering) dropTail(t *core.Type, v []*Value, h how) {
	if l.isEnum(t) && l.words(t) > Registers-1 {
		h.given = h.given && l.prog.Ends(t)
		l.variants(t, v[0], func(k int) { l.dropFields(t, k, v, h) })
		return
	}
	l.dropped(t, v, h)
}

// dropOrder gives the order in which the fields of a variant are given up. A
// field through which the type can reach itself goes last if nothing behind it
// has an effect that can be seen.
func (l *lowering) dropOrder(t *core.Type, variant int) []int {
	fields := l.prog.Type(t.Name).Machine[variant].Fields
	order := upTo(len(fields))
	effect := func(f core.Param) bool { return f.Mode != core.Ref && !l.graph.quiet(f.Type) }
	for i := len(fields) - 1; i >= 0; i-- {
		f := fields[i]
		if f.Mode == core.Ref || !l.prog.Owns(f.Type) && !f.Boxed || !l.reaches(f.Type, t.Name) {
			continue
		}
		if effect(f) && slices.ContainsFunc(fields[i+1:], effect) {
			continue
		}
		return append(append(order[:i], order[i+1:]...), i)
	}
	return order
}

// nests says that a value of type t, or an element of it, can hold another one of its type,
// and so be as deep as one likes.
func (l *lowering) nests(t *core.Type) bool {
	for t.Elem != nil {
		t = t.Elem
	}
	return t.Kind == core.Named && l.contains(t, t.Name, map[string]bool{})
}

// reaches says that a value of type t can hold one of the named type target.
func (l *lowering) reaches(t *core.Type, target string) bool {
	return l.reachesIn(t, target, map[string]bool{})
}

func (l *lowering) reachesIn(t *core.Type, target string, seen map[string]bool) bool {
	if t == nil || t.IsView() || t.Kind == core.Sender {
		return false
	}
	if t.Elem != nil {
		return l.reachesIn(t.Elem, target, seen)
	}
	if t.Kind != core.Named {
		return false
	}
	if t.Name == target {
		return true
	}
	if seen[t.Name] {
		return false
	}
	seen[t.Name] = true
	return l.contains(t, target, seen)
}

// contains says that something in a value of type t can be or hold one of the type target.
func (l *lowering) contains(t *core.Type, target string, seen map[string]bool) bool {
	if slices.ContainsFunc(t.Args, func(a *core.Type) bool { return l.reachesIn(a, target, seen) }) {
		return true
	}
	d := l.prog.Type(t.Name)
	if d == nil {
		return false
	}
	for _, v := range d.Machine {
		if slices.ContainsFunc(v.Fields, func(f core.Param) bool {
			return f.Mode != core.Ref && l.reachesIn(f.Type, target, seen)
		}) {
			return true
		}
	}
	return false
}

// dropFields drops the parts of a value. Those that it has not come to yet are
// still held.
func (l *lowering) dropFields(t *core.Type, variant int, v []*Value, h how) {
	h.bare = false
	fields := l.prog.Type(t.Name).Machine[variant].Fields
	order := l.dropOrder(t, variant)
	ids := make([]int, len(order))
	for pos := len(order) - 1; pos >= 0; pos-- {
		i := order[pos]
		f := fields[i]
		if of, words := l.piece(t, variant, i, v); f.Mode != core.Ref && l.prog.Owns(of) {
			ids[pos] = l.hold(hold{t: of, vals: words, how: h})
		}
	}
	for pos, i := range order {
		f := fields[i]
		l.let(ids[pos])
		if f.Mode == core.Ref {
			continue
		}
		if f.Boxed {
			box := pick(v, l.shape(t).fields[variant][i])[0]
			var inner []*Value
			if l.prog.Owns(f.Type) {
				inner = l.at(box, f.Type)
			}
			l.emit(Free, 0, box, l.num(l.spread(f.Type).stride))
			if l.prog.Owns(f.Type) {
				l.dropped(f.Type, inner, h)
			}
			continue
		}
		of, words := l.piece(t, variant, i, v)
		l.dropped(of, words, h)
	}
}

// dropAll drops the elements of a sequence, which keeps its memory.
func (l *lowering) dropAll(t *core.Type, v []*Value, h how) {
	if l.prog.Owns(t) {
		h.given = h.given && l.prog.Ends(t)
		l.use(l.dropperOf(all, t, h), 0, v[0], v[1])
	}
}

// clone copies a value and the memory it owns. A view stays a view unless own
// is set.
func (l *lowering) clone(t *core.Type, v []*Value, own bool) []*Value {
	switch {
	case own || t.Kind == core.Vec:
		n := v[1]
		bytes := l.op(Mul, n, l.num(l.spread(t.Elem).stride))
		if !l.prog.Owns(t.Elem) {
			ptr := l.emit(Alloc, 0, bytes)
			l.emit(Copy, 0, ptr, v[0], bytes)
			return []*Value{ptr, n, n}
		}
		ptr := l.helper("clone all", t.Elem, 1, nothing, func(l *lowering, in []*Value) []*Value {
			to := l.emit(Alloc, 0, in[2])
			l.each(in[0], in[1], t.Elem, func(at, i *Value) {
				defer l.let(l.keep(&core.Type{Kind: core.Vec, Elem: t.Elem}, []*Value{to, i, in[1]}))
				l.fill(l.element(to, i, t.Elem), t.Elem, l.clone(t.Elem, l.at(at, t.Elem), false))
			})
			return []*Value{to}
		}, v[0], n, bytes)[0]
		return []*Value{ptr, n, n}
	case !l.prog.Owns(t):
		return v
	case l.isShared(t):
		l.shares(t, v[0])
		return v
	case l.prog.Type(t.Name).Struct:
		return l.cloneFields(t, 0, v)
	}
	return l.helper("clone", t, len(v), nothing, func(l *lowering, in []*Value) []*Value {
		out := l.fresh(len(in))
		l.variants(t, in[0], func(k int) { l.writes(out, l.cloneFields(t, k, in)) })
		return l.reads(out)
	}, v...)
}

func (l *lowering) cloneFields(t *core.Type, variant int, v []*Value) []*Value {
	out := slices.Clone(v)
	var held []int
	defer func() { l.let(held...) }()
	for i, words := range l.shape(t).fields[variant] {
		of, part := l.piece(t, variant, i, v)
		part = l.clone(of, part, false)
		held = append(held, l.keep(of, part))
		for k, w := range words {
			out[w] = part[k]
		}
	}
	return out
}

// flat says that equal values of t have equal bytes in memory.
func (l *lowering) flat(t *core.Type) bool {
	if t.Kind != core.Named {
		return scalar(t)
	}
	return false
}

// equal goes to yes or no, by whether two values are equal. Their types may
// store them differently, as [i64] and bytes do.
func (l *lowering) equal(t, u *core.Type, v, w []*Value, yes, no *Block) {
	switch t, u = seen(t), seen(u); {
	case scalar(t):
		l.branch(l.op(Eq, v[0], w[0]), yes, no)
	case t.IsSeq():
		same := l.block()
		l.branch(l.op(Eq, v[1], w[1]), same, no)
		l.begin(same)
		var r *Value
		if l.flat(t.Elem) && l.spread(t.Elem).stride == l.spread(u.Elem).stride {
			r = l.emit(Same, 0, v[0], w[0], l.op(Mul, v[1], l.num(l.spread(t.Elem).stride)))
		} else {
			r = l.helper("same "+t.Elem.String()+" and", u.Elem, 1, nothing, func(l *lowering, in []*Value) []*Value {
				return l.alike(in[0], in[1], in[2], t.Elem, u.Elem, func(v, w []*Value, next, no *Block) { l.equal(t.Elem, u.Elem, v, w, next, no) })
			}, v[0], w[0], v[1])[0]
		}
		l.branch(r, yes, no)
	default:
		// One that is part of itself has code of its own, which can come back to itself.
		pair := t.String() + " and " + u.String()
		if slices.Contains(l.comparing, pair) {
			r := l.helper("same value "+t.String()+" and", u, 1, nothing, func(l *lowering, in []*Value) []*Value {
				return []*Value{l.either(func(yes, no *Block) { l.equal(t, u, in[:len(v)], in[len(v):], yes, no) }, func(yes bool) *Value { return l.num(truth(yes)) })}
			}, append(slices.Clone(v), w...)...)[0]
			l.branch(r, yes, no)
			return
		}
		l.comparing = append(l.comparing, pair)
		defer func() { l.comparing = l.comparing[:len(l.comparing)-1] }()
		d := l.prog.Type(t.Name)
		fields := func(k int) {
			for i := range d.Machine[k].Fields {
				next := l.block()
				a, x := l.piece(t, k, i, v)
				b, y := l.piece(u, k, i, w)
				if a.IsSeq() != b.IsSeq() { // only one of them has it in memory of its own
					if a.IsSeq() {
						a, x = a.Elem, l.at(x[0], a.Elem)
					} else {
						b, y = b.Elem, l.at(y[0], b.Elem)
					}
				}
				l.equal(a, b, x, y, next, no)
				l.begin(next)
			}
			l.jump(yes)
			l.begin(l.block())
		}
		if d.Shared {
			differ := l.block()
			l.branch(l.op(Eq, v[0], w[0]), yes, differ)
			l.begin(differ)
		}
		if parts, how := l.prog.Telling(d); how == core.ByParts {
			l.told(t, u, v, w, parts, yes, no)
			return
		}
		if d.Struct {
			fields(0)
			return
		}
		same := l.block()
		l.branch(l.op(Eq, v[0], w[0]), same, no)
		l.begin(same)
		l.variants(t, v[0], fields)
		l.jump(yes)
	}
}

// digest mixes a value into the hash h. Values that are equal and of one type
// give one result.
func (l *lowering) digest(t *core.Type, v []*Value, h *Value) *Value {
	mix := func(l *lowering, h, x *Value) *Value {
		h = l.op(Mul, l.op(Xor, h, x), l.num(-0x61C8864680B583EB))
		return l.op(Xor, h, l.op(Shr, h, l.num(32)))
	}
	switch t = seen(t); {
	case scalar(t):
		return mix(l, h, v[0])
	case t.IsSeq() && l.flat(t.Elem):
		return l.emit(Digest, 0, v[0], l.op(Mul, v[1], l.num(l.spread(t.Elem).stride)), h)
	case t.IsSeq():
		return l.helper("hash all", t.Elem, 1, nothing, func(l *lowering, in []*Value) []*Value {
			h := l.fresh(1)[0]
			l.write(h, mix(l, in[2], in[1]))
			l.each(in[0], in[1], t.Elem, func(at, _ *Value) {
				l.write(h, l.digest(t.Elem, l.at(at, t.Elem), l.read(h)))
			})
			return []*Value{l.read(h)}
		}, v[0], v[1], h)[0]
	}
	d := l.prog.Type(t.Name)
	fields := func(l *lowering, k int, v []*Value, h *Value) *Value {
		for i := range d.Machine[k].Fields {
			of, words := l.piece(t, k, i, v)
			h = l.digest(of, words, h)
		}
		return h
	}
	if parts, how := l.prog.Telling(d); how == core.ByParts {
		for _, x := range parts {
			h = l.digestPart(t, v, x, h)
		}
		return h
	}
	if d.Struct {
		return fields(l, 0, v, h)
	}
	return l.helper("hash", t, 1, nothing, func(l *lowering, in []*Value) []*Value {
		h := l.fresh(1)[0]
		l.write(h, mix(l, in[len(in)-1], in[0]))
		l.variants(t, in[0], func(k int) { l.write(h, fields(l, k, in, l.read(h))) })
		return []*Value{l.read(h)}
	}, append(slices.Clone(v), h)...)[0]
}

// digestPart mixes in one of the parts that tell what a value stands for.
func (l *lowering) digestPart(t *core.Type, v []*Value, x core.Told, h *Value) *Value {
	of, words := l.follow(t, v, x.Path)
	if x.Each == nil {
		return l.digest(of, words, h)
	}
	return l.helper(fmt.Sprint("hash each ", x.Each), of.Elem, 1, nothing, func(l *lowering, in []*Value) []*Value {
		h := l.fresh(1)[0]
		l.write(h, l.op(Xor, in[2], in[1]))
		l.each(in[0], in[1], of.Elem, func(at, _ *Value) {
			part, words := l.follow(of.Elem, l.at(at, of.Elem), x.Each)
			l.write(h, l.digest(part, words, l.read(h)))
		})
		return []*Value{l.read(h)}
	}, words[0], words[1], h)[0]
}

// follow gives the part of a value to which a path leads.
func (l *lowering) follow(t *core.Type, v []*Value, path []int) (*core.Type, []*Value) {
	for _, i := range path {
		boxed := l.prog.Type(t.Name).Machine[0].Fields[i].Boxed
		if t, v = l.piece(t, 0, i, v); boxed {
			t, v = t.Elem, l.at(v[0], t.Elem)
		}
	}
	return t, v
}

// told goes to yes or no by whether the parts are equal that tell what two values stand for.
func (l *lowering) told(t, u *core.Type, v, w []*Value, parts []core.Told, yes, no *Block) {
	for _, x := range parts {
		next := l.block()
		a, p := l.follow(t, v, x.Path)
		b, q := l.follow(u, w, x.Path)
		if x.Each == nil {
			l.equal(a, b, p, q, next, no)
			l.begin(next)
			continue
		}
		long := l.block()
		l.branch(l.op(Eq, p[1], q[1]), long, no)
		l.begin(long)
		r := l.helper(fmt.Sprint("same ", x.Each, " of ", a.Elem, " and"), b.Elem, 1, nothing, func(l *lowering, in []*Value) []*Value {
			return l.alike(in[0], in[1], in[2], a.Elem, b.Elem, func(v, w []*Value, next, no *Block) {
				c, v := l.follow(a.Elem, v, x.Each)
				d, w := l.follow(b.Elem, w, x.Each)
				l.equal(c, d, v, w, next, no)
			})
		}, p[0], q[0], p[1])[0]
		l.branch(r, next, no)
		l.begin(next)
	}
	l.jump(yes)
}

// alike gives 1 if each of n elements at two places is equal by what same goes to, and 0
// otherwise.
func (l *lowering) alike(a, b, n *Value, t, u *core.Type, same func(v, w []*Value, next, no *Block)) []*Value {
	yes, no := l.block(), l.block()
	l.each(a, n, t, func(at, i *Value) {
		next := l.block()
		same(l.at(at, t), l.at(l.element(b, i, u), u), next, no)
		l.begin(next)
	})
	l.jump(yes)
	end := l.fresh(1)[0]
	last := l.block()
	l.begin(yes)
	l.write(end, l.num(1))
	l.jump(last)
	l.begin(no)
	l.write(end, l.num(0))
	l.jump(last)
	l.begin(last)
	return []*Value{l.read(end)}
}

// runtime calls a part of the runtime.
func (l *lowering) runtime(sym string, results int, args ...*Value) []*Value {
	call := l.calls(0, "."+sym, args...)
	out := make([]*Value, results)
	for i := range out {
		out[i] = l.emit(Result, int64(i), call)
	}
	return out
}

// program runs f with the arguments and ends with the code that it gives.
func (c *compiler) program(f *core.Fn) {
	l, regs := c.start(inner+"main", 2)
	l.frame = &frame{fn: f, vars: map[string][]int{}, frozen: map[string]*Block{}}
	state := l.emit(Start, 0)
	state.State = true
	t, n := f.Params[0].Type, l.op(Sub, regs[0], l.num(1))
	ptr := l.emit(Alloc, 0, l.op(Mul, n, l.num(l.spread(t.Elem).stride)))
	l.each(l.op(Add, regs[1], l.num(8)), n, &core.Type{Kind: core.I64}, func(at, i *Value) {
		s := l.runtime("length", 2, l.load(8, at, 0, state))
		s[1] = l.op(Sub, s[1], l.num(1)) // without the zero that ends it
		l.fill(l.element(ptr, i, t.Elem), t.Elem, l.clone(&core.Type{Kind: core.Slice, Elem: t.Elem.Elem}, s, true))
	})
	l.graph.sites[f.Name] = 2
	result, _ := l.invoke(f, [][]*Value{{ptr, n, n}})
	if c.tidy {
		l.runtime("leaks", 0)
	}
	l.runtime("exit", 0, result[0])
	l.cur.Out = nil
}

// main reads the arguments of the program, checks what the spec requires,
// calls f and prints what it gives, if that is something.
func (c *compiler) main(f *core.Fn) {
	if f == c.prog.Main {
		c.program(f)
		return
	}
	names, requires := f.Params, f.Requires
	silent := f.Result.Kind == core.Unit && !slices.ContainsFunc(f.Params, func(p core.Param) bool { return p.Mode == core.MutRef })
	if s := f.Implements; s != nil {
		names, requires = s.Params, s.Requires
	} else if !silent {
		unsupported("%s implements no spec, so it cannot be a program", f.Name)
	}
	l, regs := c.start(inner+"main", 2)
	l.frame = &frame{fn: f, vars: map[string][]int{}, frozen: map[string]*Block{}}
	run := l.runtime
	quit := func(code int) { run("exit", 0, l.num(int64(code))) }
	need := func(ok *Value, code int) {
		good, bad := l.block(), l.block()
		bad.Cold = true
		l.branch(ok, good, bad)
		l.begin(bad)
		quit(code)
		l.jump(good)
		l.begin(good)
	}
	seqOf := func(t *core.Type, k core.TypeKind) bool { return t.IsSeq() && t.Elem.Kind == k }
	state := l.emit(Start, 0)
	state.State = true
	fixed, rest := 0, false
	for i, p := range f.Params {
		switch {
		case p.Type.Kind == core.I64 && p.Mode == core.Own, seqOf(p.Type, core.U8):
			fixed++
		case seqOf(p.Type, core.I64) && i == len(f.Params)-1:
			rest = true
		default:
			unsupported("%s: a program cannot read parameter %s from its arguments", f.Name, p.Name)
		}
	}
	count := l.op(Sub, regs[0], l.num(1))
	if rest {
		need(l.op(Le, l.num(int64(fixed)), count), ExitBadArguments)
	} else {
		need(l.op(Eq, l.num(int64(fixed)), count), ExitBadArguments)
	}
	args := make([][]*Value, len(f.Params))
	// owned lists the memory that the program itself has to free.
	var owned [][2]*Value
	keep := func(t *core.Type, v []*Value) {
		if t.Elem != nil && len(v) == 3 {
			owned = append(owned, [2]*Value{v[0], l.op(Mul, v[2], l.num(l.spread(t.Elem).stride))})
		}
	}
	for i, p := range f.Params {
		at := l.op(Add, regs[1], l.num(int64(8*i+8)))
		switch {
		case p.Type.Kind == core.I64:
			args[i] = run("parse", 1, l.load(8, at, 0, state))
		case seqOf(p.Type, core.U8):
			v := run("read file", 2, l.load(8, at, 0, state))
			if p.Type.Kind == core.Vec || p.Mode == core.MutRef {
				v = l.clone(&core.Type{Kind: core.Slice, Elem: p.Type.Elem}, v, true)
			}
			args[i] = v
		default:
			n := l.op(Sub, count, l.num(int64(i)))
			ptr := l.emit(Alloc, 0, l.op(Mul, n, l.num(8)))
			l.each(at, n, p.Type.Elem, func(at, k *Value) {
				l.store(8, run("parse", 1, l.load(8, at, 0, state))[0], l.element(ptr, k, p.Type.Elem), 0)
			})
			args[i] = []*Value{ptr, n, n}
		}
		if isView(p) {
			keep(p.Type, args[i])
		}
		args[i] = args[i][:l.words(p.Type)]
		l.bind(names[i].Name, p.Type, args[i])
	}
	l.next()
	for _, e := range requires {
		if !runnable(e) {
			unsupported("%s: the precondition at %s is too rich to check when the program starts", f.Name, e.Pos)
		}
		ok, bad := l.block(), l.block()
		bad.Cold = true
		l.cond(e, ok, bad)
		l.begin(bad)
		quit(ExitPrecondition)
		l.jump(ok)
		l.begin(ok)
	}
	l.graph.sites[f.Name] = 2
	result, changed := l.invoke(f, args)
	t := f.Result
	if t.Kind == core.Unit && !silent {
		last := len(f.Params) - 1
		if t, result = f.Params[last].Type, changed[last]; result == nil {
			result = args[last]
		}
	}
	if !silent {
		keep(t, result)
	}
	for i, p := range f.Params {
		if p.Mode == core.Ref && !isView(p) {
			keep(p.Type, args[i])
		}
	}
	switch {
	case silent:
	case t.Kind == core.I64:
		run("print", 0, result[0])
		l.text(run, "\n")
	case t.Kind == core.U64:
		large, small, end := l.block(), l.block(), l.block()
		l.branch(l.op(Lt, result[0], l.num(0)), large, small)
		l.begin(large)
		run("print", 0, l.op(Udiv, result[0], l.num(10)))
		run("print", 0, l.op(Umod, result[0], l.num(10)))
		l.jump(end)
		l.begin(small)
		run("print", 0, result[0])
		l.jump(end)
		l.begin(end)
		l.text(run, "\n")
	case t.Kind == core.Bool:
		yes, no, end := l.block(), l.block(), l.block()
		l.branch(result[0], yes, no)
		l.begin(yes)
		l.text(run, "True\n")
		l.jump(end)
		l.begin(no)
		l.text(run, "False\n")
		l.jump(end)
		l.begin(end)
	case seqOf(t, core.U8):
		run("write", 0, result[0], result[1])
	case seqOf(t, core.I64):
		l.each(result[0], result[1], t.Elem, func(at, i *Value) {
			first, more := l.block(), l.block()
			l.branch(l.op(Eq, i, l.num(0)), first, more)
			l.begin(more)
			l.text(run, " ")
			l.jump(first)
			l.begin(first)
			run("print", 0, l.at(at, t.Elem)[0])
		})
		l.text(run, "\n")
	default:
		unsupported("a program cannot print a %s", t.Shown())
	}
	if c.tidy {
		for _, v := range owned {
			l.emit(Free, 0, v[0], v[1])
		}
		run("leaks", 0)
	}
	quit(0)
	l.cur.Out = nil
}

// Codes that a program ends with when it cannot do its work. The library takes 7,
// when every coroutine waits.
const (
	ExitBadArguments = 2
	ExitPrecondition = 3
	ExitNoMemory     = 4
	ExitNoStack      = 5
	ExitProcessor    = 8 // it is too old
	ExitLeak         = 9
)

func (l *lowering) text(run func(string, int, ...*Value) []*Value, s string) {
	v := l.emit(Data, 0)
	v.Sym = s
	run("write", 0, v, l.num(int64(len(s))))
}

// fixed gives the value of whole numbers that are joined, or nil if it is not
// always the same or one of its parts does not fit in a word.
func fixed(e *core.Expr) *big.Int {
	if e.Kind == core.Num && e.Num.IsInt64() {
		return e.Num
	}
	var ns []*big.Int
	for _, a := range e.Args {
		n := fixed(a)
		if n == nil || !n.IsInt64() {
			return nil
		}
		ns = append(ns, n)
	}
	switch e.Kind {
	case core.Neg:
		return new(big.Int).Neg(ns[0])
	case core.Add:
		return new(big.Int).Add(ns[0], ns[1])
	case core.Sub:
		return new(big.Int).Sub(ns[0], ns[1])
	case core.Mul:
		return new(big.Int).Mul(ns[0], ns[1])
	}
	return nil
}

func runnable(e *core.Expr) bool {
	switch e.Kind {
	case core.Num:
		return e.Num.IsInt64()
	case core.Truth:
		return true
	case core.Var:
		return scalar(e.Type)
	case core.Neg, core.Add, core.Sub, core.Mul:
		n := fixed(e)
		return n != nil && n.IsInt64()
	case core.Len:
		return e.Args[0].Kind == core.Var
	case core.Not, core.And, core.Or, core.Lt, core.Le, core.Eq, core.Ne:
		return !slices.ContainsFunc(e.Args, func(a *core.Expr) bool { return !runnable(a) })
	}
	return false
}
