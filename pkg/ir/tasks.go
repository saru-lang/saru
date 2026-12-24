package ir

import (
	"fmt"
	"maps"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// A task is the address of its record, a block that whoever waits for it frees.
// The record has words for the scheduler, which is std/internal/tasks, and after
// them the arguments, whose place the results take. A stub that is made for each
// start calls the function.
const (
	recordCode = 4
	recordSize = 5
	recordArgs = 6
)

// scheduling lists the functions of the scheduler that the compiler calls.
var scheduling = []string{"start", "alone", "wait", "spread", "begin", "thread", "aside", "back", "read", "write", "connect", "sleep"}

// How a program with tasks calls the system. Some calls have another function in
// their place, which lets other tasks run while it waits. Those that never take
// long stay as they are, and the others are announced to the scheduler.
var (
	gentle = map[string]bool{"read": true, "write": true, "connect": true, "sleep": true}
	brief  = map[string]bool{
		"accept": true, "close": true, "entryKind": true, "exit": true, "length": true, "listen": true, "mode": true,
		"now": true, "permit": true, "queue": true, "random": true, "watch": true,
	}
)

// asks calls the system for a function other than those of the scheduler.
func (l *lowering) asks(f *core.Fn, in [][]*Value) (result []*Value, changed [][]*Value) {
	name := f.Name[strings.LastIndexByte(f.Name, '.')+1:]
	inside := l.frame.fn != nil && strings.HasPrefix(l.frame.fn.Name, l.prog.Tasks)
	switch {
	case !l.graph.tasks || f.Module != "std/syscall" || brief[name] || inside:
		return l.invoke(f, in)
	case gentle[name]:
		return l.invoke(l.prog.Fn(l.prog.Tasks+name), in)
	}
	l.scheduler("aside", 0)
	result, changed = l.invoke(f, in)
	l.scheduler("back", 0)
	return result, changed
}

// machine is ahead of the names of what only the processor can do.
const machine = "~machine."

// direct lists the functions of the machine that are single instructions, or
// few.
var direct = map[string]bool{
	"get": true, "put": true, "count": true, "observe": true, "release": true, "swap": true, "exchange": true, "add": true,
	"self": true, "room": true, "end": true, "pause": true,
}

// instruct gives the code of a function of the machine, unless that is a part
// of the runtime.
func (l *lowering) instruct(f *core.Fn, in [][]*Value) ([]*Value, bool) {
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

// scheduler calls a function of the scheduler.
func (l *lowering) scheduler(name string, area int64, args ...*Value) *Value {
	f := l.prog.Fn(l.prog.Tasks + name)
	l.function(f)
	call := l.emit(Call, area, args...)
	call.Sym = f.Name
	return call
}

// touched says that a call may have changed what f writes.
func (l *lowering) touched(call *Value, f *core.Fn, more ...*core.Type) {
	writes := maps.Clone(l.graph.writes[f.Name])
	for _, t := range more {
		writes[t.String()] = t
	}
	for _, k := range slices.Sorted(maps.Keys(writes)) {
		for w := range l.words(writes[k]) {
			l.write(l.class(writes[k], w), call)
		}
	}
}

// task starts a call as a task and gives its record.
func (l *lowering) task(e *core.Expr) *Value {
	call := e.Args[0]
	f := l.prog.Fn(call.Name)
	var words []*Value
	for i, p := range f.Params {
		words = append(words, l.value(call.Args[i])[:l.words(p.Type)]...)
	}
	size := l.num(8 * int64(recordArgs+max(len(words), l.words(f.Result))))
	record := l.emit(Alloc, 0, size)
	l.sites++
	name := fmt.Sprintf("start %d %s", l.sites, f.Name)
	l.later(name, func() { l.stub(name, f, call) })
	code := l.emit(Code, 0)
	code.Sym = name
	l.store(8, code, record, 8*recordCode)
	l.store(8, size, record, 8*recordSize)
	for k, v := range words {
		l.store(8, v, record, int64(8*(recordArgs+k)))
	}
	how := "start"
	if e.Name != "" {
		how = e.Name
	}
	l.touched(l.scheduler(how, 0, record), f)
	return record
}

// stub makes the function that carries out a task, given its record.
func (c *compiler) stub(name string, f *core.Fn, call *core.Expr) {
	l, in := c.start(name, 1)
	l.Task = true
	l.here = Place{f.Name, call.Pos}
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
	for k, v := range l.value(&again) {
		l.store(8, v, in[0], int64(8*(recordArgs+k)))
	}
	l.cur.Out = nil
}

// join waits for a task and gives its result. All memory that the task changed
// is reached through addresses that are read only now.
func (l *lowering) join(record *Value, t *core.Type) []*Value {
	call := l.scheduler("wait", 0, record)
	size := l.emit(Result, 0, call)
	out := make([]*Value, l.words(t))
	for k, size := range l.shape(t).sizes {
		out[k] = l.load(8, record, int64(8*(recordArgs+k)), call)
		out[k].Half = size <= 4
	}
	l.emit(Free, 0, record, size)
	return out
}
