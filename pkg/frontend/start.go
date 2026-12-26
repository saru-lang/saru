package frontend

import (
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// A task is a call that may still run while the code after it does. It never
// outlives the function that has it: whoever holds a task when a scope ends
// waits for it there. To a proof it is what the call gives.

// starting stands for the tasks that the statement at hand started, which no
// variable has yet.
const starting = "."

// waits is the name of the method that gives the result of a task.
const waits = "wait"

// tasksUse stands for the module that every program with tasks needs, which
// reaches the processor through another.
const (
	tasksUse    = "&"
	tasksPath   = "std/internal/tasks"
	machinePath = "std/internal/machine"
	// inner begins the names of both, so that no other module has them.
	inner = "~"
)

// start parses start f(x), start alone f(x) and start guarded f(x).
func (p *parser) start() *core.Expr {
	e := node(core.Start, p.next().pos)
	p.src.uses[tasksUse] = token{text: tasksPath, pos: e.Pos}
	if n := p.ahead(1); (p.is(core.Alone) || p.is(core.Guarded)) && n.kind == 'n' && !n.newline && !reserved[n.text] {
		e.Name = p.next().text
	}
	if e.Name == core.Guarded {
		p.src.uses[errorsUse] = token{text: errorsPath, pos: e.Pos}
	}
	e.Args = []*core.Expr{p.unary()}
	return e
}

// left gives what start f(x) means when it stands alone: the task belongs to
// the function at hand, which waits for it before it returns. All such tasks
// are in one list, from which those that are done are taken when it is full.
func left(e *core.Expr) *core.Expr {
	e.Index = noName
	all := node(core.Var, e.Pos)
	all.Name = core.Loose
	add := node(core.Method, e.Pos, all, e)
	add.Name = "push"
	return add
}

// noName marks a start whose task has no name.
const noName = 1

// crew makes the list for them.
func crew(pos core.Pos) *core.Stmt {
	return &core.Stmt{Kind: core.Let, Pos: pos, Name: core.Loose, Mut: true, Expr: node(core.ListOf, pos),
		Type: &core.Type{Kind: core.Vec, Elem: named("Task")}}
}

// start checks a call that runs as a task.
func (c *checker) start(e *core.Expr) {
	c.top = true // what is wrong with a change is said below
	call := c.value(e.Args[0], nil)
	if e.Args[0] = call; call.Kind != core.Call {
		core.Fail(e.Pos, "task", "start stands before a call of a fn")
	}
	f := c.prog.Fn(call.Name)
	for _, p := range f.Params {
		if p.Mode == core.MutRef {
			core.Fail(e.Pos, "task", "%s changes %s, and a task shares nothing that changes; let it take the value and give the new one back", f.Name, p.Name)
		}
	}
	if c.prog.Views(f.Result) && !c.prog.Generic(f.Result) {
		core.Fail(e.Pos, "task", "%s gives a view, and the result of a task has to be a value of its own", f.Name)
	}
	if c.prog.Ends(f.Result) {
		core.Fail(e.Pos, "task", "%s gives an end of a channel, and nobody could give that up before the task was waited for; make the channel here and pass an end", f.Name)
	}
	if e.Index == noName && f.Result.Kind != core.Unit {
		core.Fail(e.Pos, "unused-result", "%s gives a result, which nobody would get; name the task, as in t = start %s(...), and wait for it", f.Name, f.Name)
	}
	e.Type = &core.Type{Kind: core.Task, Elem: f.Result}
	if e.Name == core.Guarded && e.Index != noName {
		c.ends(e)
	}
}

// ends makes the result of a guarded task a Result, which is an Err if the
// task had to end early.
func (c *checker) ends(e *core.Expr) {
	of := e.Type.Elem
	got := &core.Expr{Kind: core.Var, Pos: e.Pos, Name: core.Got, Type: of}
	if of.Kind == core.Unit {
		of = &core.Type{Kind: core.Named, Name: core.Nothing}
		got = &core.Expr{Kind: core.Make, Pos: e.Pos, Type: of, Name: core.Nothing}
	}
	e.Type.Elem = c.library(e.Pos, resultType, of, c.problem())
	made := &maker{c, e.Pos, e.Type.Elem}
	e.Arms = []*core.Arm{{Pos: e.Pos, Result: made.of("Ok", got)}, {Pos: e.Pos, Result: made.why("Exhausted")}}
}

// wait checks a call of the only method that a task has.
func (c *checker) wait(e *core.Expr) {
	r := e.Args[0]
	if e.Name != waits {
		core.Fail(e.Pos, "task", "a task has no method %s; wait gives its result", e.Name)
	}
	arity(e, 1)
	if r.Kind != core.Var {
		core.Fail(e.Pos, "task", "wait ends a task, so take it out of its list first, as in t = ts.pop()")
	}
	r.Move = true
	delete(c.live, r.Name)
	e.Kind = core.Builtin
}

// task gives the type that Task[T] or Task means.
func (c *checker) task(pos core.Pos, t *core.Type, machine bool) *core.Type {
	if !machine {
		misplaced(pos)
	}
	out := &core.Type{Kind: core.Task, Elem: nothing}
	switch len(t.Args) {
	case 0:
	case 1:
		out.Elem = c.resolve(pos, t.Args[0], true)
		noTasks(pos, []*core.Type{out.Elem})
	default:
		core.Fail(pos, "type", "Task takes one type, that of the result")
	}
	return out
}

func misplaced(pos core.Pos) {
	core.Fail(pos, "task", "a task can be in a variable, in a list that is a variable, and in a take parameter, and nowhere else")
}

func noTasks(pos core.Pos, ts []*core.Type) {
	if slices.ContainsFunc(ts, (*core.Type).Tasks) {
		misplaced(pos)
	}
}

// still refuses to look into tasks, whose results are not there yet.
func still(pos core.Pos, t *core.Type) {
	if t.Tasks() {
		core.Fail(pos, "task", "a task can only be waited for, moved and kept in a list; wait gives its result")
	}
}

// tasks checks where the signature of f has tasks.
func (c *checker) tasks(f *core.Fn) {
	for _, p := range f.Params {
		if p.Type.Tasks() && (p.Mode != core.Own || p.Type.Kind == core.Slice) {
			core.Fail(f.Pos, "task", "%s holds a task, so write take before it", p.Name)
		}
	}
	if f.Result.Tasks() {
		core.Fail(f.Pos, "task", "%s cannot return a task, because none outlives the function that started it", f.Name)
	}
}

// waitFirst puts the tasks ahead of what they may read among names that are
// freed together.
func (c *checker) waitFirst(names []string) {
	rank := func(n string) int {
		if c.fnc.Locals[n].Type.Tasks() {
			return 0
		}
		return 1
	}
	slices.SortStableFunc(names, func(a, b string) int { return rank(a) - rank(b) })
}

// lent requires that no task still reads memory that changes at pos.
func (t *tracker) lent(s sources, pos core.Pos, why string) {
	for n, v := range t.tasks {
		if !s.overlap(v) {
			continue
		}
		what := shown(s)
		if strings.HasPrefix(what, ".held") || what == "" {
			core.Fail(pos, "lent", "a task reads a value that has no name and is gone after this statement; give it a name first")
		}
		by := "a task"
		if name := plain(n); !strings.HasPrefix(name, ".") && name != "" {
			by += " in " + name
		}
		core.Fail(pos, "lent", "%s %s while %s may still read it; wait for the task first", what, why, by)
	}
}
