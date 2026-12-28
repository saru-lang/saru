package ir

import (
	"fmt"
	"maps"
	"slices"
	"strconv"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// A coroutine is the address of its record, a block that whoever waits for it
// frees. The record has words for the scheduler, which is
// std/internal/coroutines, and after them the arguments, whose place the results
// take. A stub that is made for each spawn calls the function.
const (
	recordCode = 4
	recordSize = 5
	recordArgs = 6

	// The size is a multiple of 8. What it has below that says that the
	// coroutine failed, and that it was the stack that had no room.
	hasFailed = 1
	marksSize = 7
)

// scheduling lists the functions of the scheduler that the compiler calls.
var scheduling = []string{"start", "wait", "begin", "thread", "aside", "back", "read", "write", "connect", "sleep", "sweep", "attend", "leftOver", "await", "stop", "hangUp", "ticks", "mourn"}

// gentle lists the functions of std/internal/syscall that have another one in their place
// in a program with coroutines, which lets other coroutines run while it waits.
var gentle = map[string]bool{
	"read": true, "write": true, "connect": true, "sleep": true,
	"attend": true, "leftOver": true, "await": true, "stop": true, "hangUp": true, "ticks": true,
}

// instead gives that function for f, unless the scheduler or what is below it
// calls f.
func (l *lowering) instead(f *core.Fn) *core.Fn {
	if l.frame.fn != nil && strings.HasPrefix(l.frame.fn.Name, inner) {
		return nil
	}
	return l.graph.gently(f)
}

// gently gives the function of the scheduler that may stand in the place of f, or nil.
func (g *callGraph) gently(f *core.Fn) *core.Fn {
	name := f.Name[strings.LastIndexByte(f.Name, '.')+1:]
	if !g.coroutines || f.Module != "std/internal/syscall" || !gentle[name] {
		return nil
	}
	return g.prog.Fn(g.prog.Coroutines + name)
}

// asks calls the code of f. The scheduler is told of a call of the system that
// may take long.
func (l *lowering) asks(f *core.Fn, in [][]*Value) (result []*Value, changed [][]*Value) {
	if !l.graph.coroutines || !f.Slow {
		return l.invoke(f, in)
	}
	l.scheduler("aside", 0)
	result, changed = l.invoke(f, in)
	l.scheduler("back", 0)
	return result, changed
}

// Calls of the system have these names, followed by the number or the symbol.
const (
	SystemCall  = ".call "
	LibraryCall = ".library "
)

// ForeignCall begins the names of calls of other libraries. Behind it come a
// letter for each argument, f for a float and w for any other, after a > the type
// of the result, or how many floats it has, the function, and the library.
const ForeignCall = ".foreign "

func (l *lowering) foreign(f *core.Fn, on core.Entry) string {
	var args strings.Builder
	for _, p := range f.Params {
		if p.Type.Kind == core.Float {
			args.WriteByte('f')
		} else {
			args.WriteByte('w')
		}
	}
	result := f.Result.String()
	if f.Result.Kind == core.Named {
		result = strconv.Itoa(l.words(f.Result))
	}
	return fmt.Sprintf("%s%s>%s %s %s", ForeignCall, &args, result, on.Symbol, on.Library)
}

// atMost is how many bytes one call may add to a list.
const atMost = 1 << 30

// system calls the system as the declaration of f says.
func (l *lowering) system(f *core.Fn, in [][]*Value) (result []*Value, changed [][]*Value) {
	changed = make([][]*Value, len(f.Params))
	var words []*Value
	grows := -1
	for i, p := range f.Params {
		v := in[i]
		switch p.Type.Kind {
		case core.Slice:
			at := v[0]
			if n := find(v[1]); n.Op != Const || n.Imm == 0 {
				at = l.either(func(yes, no *Block) { l.branch(l.op(Eq, n, l.num(0)), yes, no) }, func(none bool) *Value {
					if none {
						return l.num(0)
					}
					return v[0]
				})
			}
			words = append(words, at)
		case core.Vec:
			grows = i
			words = append(words, l.op(Add, v[0], v[1]))
		default:
			most := v[0]
			if grows >= 0 && i == grows+1 {
				to := in[grows]
				most = l.least(l.least(l.op(Sub, to[2], to[1]), l.num(atMost)), most)
			}
			words = append(words, most)
		}
	}
	on := f.On[l.target]
	name := LibraryCall + on.Symbol
	switch {
	case on.Library != "":
		name = l.foreign(f, on)
	case on.Symbol == "":
		name = SystemCall + strconv.Itoa(on.Number)
	}
	call := l.calls(0, name, words...)
	l.wrote(f, call)
	if f.Result.Kind == core.Unit {
		return nil, changed
	}
	for i, size := range l.shape(f.Result).sizes {
		v := l.emit(Result, int64(i), call)
		v.Half = size <= 4
		result = append(result, v)
	}
	if grows >= 0 {
		n, v := result[0], in[grows]
		more := l.either(func(yes, no *Block) { l.branch(l.op(Lt, n, l.num(0)), yes, no) }, func(failed bool) *Value {
			if failed {
				return l.num(0)
			}
			return n
		})
		changed[grows] = []*Value{v[0], l.op(Add, v[1], more), v[2]}
	}
	return result, changed
}

// least gives the smaller of two numbers, where one below 0 counts as large.
func (l *lowering) least(x, y *Value) *Value {
	return l.either(func(yes, no *Block) { l.branch(l.op(Ult, x, y), yes, no) }, func(first bool) *Value {
		if first {
			return x
		}
		return y
	})
}

// machine is ahead of the names of what only the processor can do.
const (
	inner   = "~"
	machine = inner + "machine."
)

// Schedules says whether a function belongs to the scheduler.
func Schedules(name string) bool {
	return strings.HasPrefix(name, inner+"coroutines.") || strings.HasPrefix(name, machine)
}

// direct lists the functions of the machine that are single instructions, or
// few.
var direct = map[string]bool{
	"get": true, "put": true, "count": true, "observe": true, "release": true, "swap": true, "exchange": true, "add": true,
	"self": true, "room": true, "end": true, "pause": true,
}

// instruct gives the code of a function that the processor has instructions for,
// unless that is a part of the runtime.
func (l *lowering) instruct(f *core.Fn, in [][]*Value) ([]*Value, bool) {
	if f.Module == "std/math/bits" {
		v := l.bits(f.Name[strings.LastIndexByte(f.Name, '.')+1:], in)
		return []*Value{v}, v != nil
	}
	name, ok := strings.CutPrefix(f.Name, machine)
	if !ok {
		return nil, false
	}
	args := slices.Concat(in...)
	switch name {
	case "alloc":
		return []*Value{l.emit(Alloc, 0, args...)}, true
	case "free":
		l.emit(Free, 0, args...)
		return nil, true
	}
	if !direct[name] {
		return nil, false
	}
	at := int64(0)
	if len(args) > 1 {
		if i := find(args[1]); i.Op == Const && -30 < i.Imm && i.Imm < 500 {
			at, args = i.Imm, slices.Delete(args, 1, 2)
		} else {
			args = append([]*Value{l.op(Add, args[0], l.op(Shl, i, l.num(3)))}, args[2:]...)
		}
	}
	v := l.emit(Machine, 8*at, args...)
	v.Sym = name
	if f.Result.Kind == core.Unit {
		v.State = true
		return nil, true
	}
	return []*Value{v}, true
}

// bits gives what a function of std::math::bits does, if the processor has an
// instruction for it. The module says the same in the language.
func (l *lowering) bits(name string, in [][]*Value) *Value {
	x := in[0][0]
	rev := func(size int) *Value {
		v := l.emit(Rev, 0, x)
		v.Size = size
		return v
	}
	switch name {
	case "bitLength64":
		return l.op(Sub, l.num(64), l.emit(Clear, 0, x))
	case "leadingZeros64":
		return l.emit(Clear, 0, x)
	case "trailingZeros64":
		return l.emit(Low, 0, x)
	case "countOnes64":
		return l.emit(Ones, 0, x)
	case "reverse64":
		return l.emit(Flip, 0, x)
	case "reverseBytes16":
		return rev(2)
	case "reverseBytes32":
		return rev(4)
	case "reverseBytes64":
		return rev(8)
	case "rotateLeft64":
		k := l.op(And, in[1][0], l.num(63))
		return l.op(Or, l.op(Shl, x, k), l.op(Shr, x, l.op(And, l.op(Sub, l.num(64), k), l.num(63))))
	}
	return nil
}

// failing lists the functions of the scheduler that need memory.
var failing = []string{"channel"}

// scheduler calls a function of the scheduler.
func (l *lowering) scheduler(name string, area int64, args ...*Value) *Value {
	f := l.prog.Fn(l.prog.Coroutines + name)
	l.function(f)
	call := (*Value)(nil)
	if slices.Contains(failing, name) {
		call = l.risky(area, f.Name, args...)
	} else {
		call = l.calls(area, f.Name, args...)
	}
	l.wrote(f, call)
	return call
}

// coroutine starts a call as a coroutine and gives its record.
func (l *lowering) coroutine(e *core.Expr) *Value {
	call := e.Args[0]
	f := l.prog.Fn(call.Name)
	var words []*Value
	args := make([][]*Value, len(f.Params))
	var held []int
	for i, p := range f.Params {
		args[i] = l.value(call.Args[i])[:l.words(p.Type)]
		words = append(words, args[i]...)
		if p.Mode == core.Own {
			held = append(held, l.keep(p.Type, args[i]))
		}
	}
	size := 8 * int64(recordArgs+max(len(words), l.words(e.Type.Elem)))
	record := l.emit(Alloc, 0, l.num(size))
	l.let(held...)
	l.lent("lend", f, func(i int) []*Value { return args[i] }, (*lowering).lend)
	l.sites++
	name := fmt.Sprintf("start %d %s", l.sites, f.Name)
	changes := maps.Clone(l.graph.writes[f.Name])
	for _, p := range f.Params {
		if p.Mode == core.Ref && l.prog.Ends(p.Type) { // it gives back the ends that it borrows
			maps.Copy(changes, l.graph.ending(p.Type))
		}
	}
	changes = l.says(name, changes)
	l.later(name, func() { l.stub(name, f, e, size, changes) })
	code := l.emit(Code, 0)
	code.Sym = name
	l.store(8, code, record, 8*recordCode)
	l.store(8, l.num(size), record, 8*recordSize)
	for k, v := range words {
		l.store(8, v, record, int64(8*(recordArgs+k)))
	}
	l.altered(changes, l.scheduler("start", 0, record))
	return record
}

// stub makes the function that carries out the coroutine of a spawn, given its
// record of so many bytes. If the coroutine fails, it says so in the record,
// unless nobody asks because the coroutine has no name.
func (c *compiler) stub(name string, f *core.Fn, start *core.Expr, bytes int64, changes stores) {
	call := start.Args[0]
	l, in := c.start(name, 1)
	l.Coroutine = true
	l.here = &Place{f.Name, call.Pos}
	given := l.emit(Start, 0)
	given.State = true
	l.frame = &frame{vars: map[string][]int{}, frozen: map[string]*Block{}}
	again := *call
	again.Args = nil
	at := int64(recordArgs)
	for _, p := range f.Params {
		again.Args = append(again.Args, &core.Expr{Kind: core.Var, Pos: call.Pos, Name: p.Name, Type: p.Type})
		var words []*Value
		for _, size := range l.shape(p.Type).sizes {
			v := l.load(8, in[0], 8*at, given)
			v.Half = size <= 4
			words = append(words, v)
			at++
		}
		l.bind(p.Name, p.Type, words)
	}
	home := l.next()
	for _, p := range f.Params {
		l.frame.frozen[p.Name] = home
	}
	lent := func(i int) []*Value { return l.reads(l.frame.vars[f.Params[i].Name]) }
	if l.guards {
		if start.Index != core.NoName {
			l.hold(hold{what: marks, vals: []*Value{in[0], l.num(bytes | hasFailed)}, param: 8 * recordSize})
		}
		for i, p := range f.Params {
			if p.Mode == core.Ref && l.prog.Ends(p.Type) {
				l.hold(hold{what: ends, t: p.Type, vals: lent(i), how: how{lent: true}})
			}
		}
	}
	result := l.value(&again)
	for k, v := range result {
		l.store(8, v, in[0], int64(8*(recordArgs+k)))
	}
	l.held = nil
	for i, p := range f.Params {
		if p.Mode == core.Ref && l.prog.Ends(p.Type) {
			l.giveUpIn(p.Type, lent(i), how{lent: true})
		}
	}
	l.keeps(name, changes)
	l.cur.Out = nil
}

// swept makes room in a full list of coroutines that have no names, where
// nobody knows a place by its number: those that are done are freed. If most
// still run, the list gets longer, so that a coroutine costs the same however
// many run.
func (l *lowering) swept(p place, v []*Value, t *core.Type) []*Value {
	n, room := l.fresh(1)[0], l.fresh(2)
	full, longer, end := l.block(), l.block(), l.block()
	l.write(n, v[1])
	l.writes(room, []*Value{v[0], v[2]})
	l.branch(l.op(Lt, v[1], v[2]), end, full)
	l.begin(full)
	call := l.scheduler("sweep", 0, v[0], v[1])
	l.altered(stores{t.String(): t}, call)
	left := l.emit(Result, 0, call)
	l.write(n, left)
	if l.guards {
		l.set(p, []*Value{v[0], left, v[2]}) // if there is no memory for more
	}
	l.branch(l.op(Lt, l.op(Mul, left, l.num(2)), v[2]), end, longer)
	l.begin(longer)
	more := l.room([]*Value{v[0], left, v[2]}, l.op(Add, l.op(Mul, v[2], l.num(2)), l.num(8)), t)
	l.writes(room, []*Value{more[0], more[2]})
	l.jump(end)
	l.begin(end)
	return []*Value{l.read(room[0]), l.read(n), l.read(room[1])}
}

// join waits for a coroutine and gives its result, or drops that. All memory
// that the coroutine changed is reached through addresses that are read only
// now. If the coroutine failed, so does who waits for it, unless that one has
// failed itself and only drops what it had.
func (l *lowering) join(record *Value, t *core.Type, drops bool) []*Value {
	call := l.scheduler("wait", 0, record)
	size := l.emit(Result, 0, call)
	end := l.block()
	if l.guards {
		failed, well := l.block(), l.block()
		failed.Cold = true
		l.branch(l.op(Eq, l.op(And, size, l.num(hasFailed)), l.num(0)), well, failed)
		l.begin(failed)
		l.emit(Free, 0, record, l.op(And, size, l.num(^marksSize)))
		if drops {
			l.risky(0, ".again", size)
			l.jump(end)
		} else {
			l.risky(0, ".fail", size)
			l.jump(well)
		}
		l.begin(well)
		size = l.op(And, l.emit(Result, 0, call), l.num(^marksSize))
	}
	out := l.taken(record, t, call)
	l.emit(Free, 0, record, size)
	if drops {
		l.drop(t, out)
		out = nil
	}
	l.jump(end)
	l.begin(end)
	return out
}

// taken reads what a coroutine that is done left in its record.
func (l *lowering) taken(record *Value, t *core.Type, done *Value) []*Value {
	out := make([]*Value, l.words(t))
	for k, size := range l.shape(t).sizes {
		out[k] = l.load(8, record, int64(8*(recordArgs+k)), done)
		out[k].Half = size <= 4
	}
	return out
}

// tried waits for a coroutine and gives a Result, whose Err says that it
// failed.
func (l *lowering) tried(e *core.Expr) []*Value {
	t := e.Args[0].Type.Elem
	record := l.value(e.Args[0])[0]
	call := l.scheduler("wait", 0, record)
	size := l.emit(Result, 0, call)
	failed := func(yes, no *Block) { l.branch(l.op(Ne, l.op(And, size, l.num(hasFailed)), l.num(0)), yes, no) }
	return l.eitherOf(l.words(e.Type), failed, func(failed bool) []*Value {
		var out []*Value
		if !failed {
			out = l.taken(record, t, call)
		}
		l.emit(Free, 0, record, l.op(And, size, l.num(^marksSize)))
		if failed {
			return l.value(e.Arms[1].Result)
		}
		l.bind(core.Got, t, out)
		return l.value(e.Arms[0].Result)
	})
}
