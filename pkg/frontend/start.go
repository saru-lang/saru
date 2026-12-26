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

// waits is the name of the method that gives the result of a task, and results
// that of the one that gives a Result, which says so if the task failed.
const (
	waits   = "wait"
	results = "result"
)

// awaits says whether e takes a task and waits for it.
func awaits(e *core.Expr) bool { return e.Name == waits || e.Name == results }

// spawnWord starts a task where the name of a function follows it.
const spawnWord = "spawn"

// tasksUse stands for the module that every program with tasks needs, which
// reaches the processor through another.
const (
	tasksUse    = "&"
	tasksPath   = "std/internal/tasks"
	machinePath = "std/internal/machine"
	// inner begins the names of both, so that no other module has them.
	inner = "~"
)

// start parses spawn f(x).
func (p *parser) start() *core.Expr {
	e := node(core.Start, p.next().pos)
	p.src.uses[tasksUse] = token{text: tasksPath, pos: e.Pos}
	e.Args = []*core.Expr{p.unary()}
	return e
}

// left gives what spawn f(x) means when it stands alone: the task belongs to
// the function at hand, which waits for it before it returns. All such tasks
// are in one list, from which those that are done are taken when it is full.
func left(e *core.Expr) *core.Expr {
	e.Index = core.NoName
	all := node(core.Var, e.Pos)
	all.Name = core.Loose
	add := node(core.Method, e.Pos, all, e)
	add.Name = "push"
	return add
}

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
		core.Fail(e.Pos, "task", "spawn stands before a call of a fn")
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
	if e.Index == core.NoName {
		c.ownless(e.Pos, f)
	}
	e.Type = &core.Type{Kind: core.Task, Elem: f.Result}
}

// ownless requires that nobody misses what a task without a name does if it
// fails, as nobody learns of that. Who receives what it sends would take the
// part that came for all there is. In a loop over what comes from elsewhere,
// each task stands for itself.
func (c *checker) ownless(pos core.Pos, f *core.Fn) {
	if f.Result.Kind != core.Unit {
		core.Fail(pos, "unused-result", "%s gives a result, which nobody would get; name the task, as in t = spawn %s(...), and wait for it", f.Name, f.Name)
	}
	if slices.ContainsFunc(c.loops, func(l *loop) bool { return l.hears }) {
		return
	}
	for _, p := range f.Params {
		if c.prog.Sends(p.Type) {
			core.Fail(pos, "task", "%s sends through %s, and if it ran out of memory halfway, nobody would learn that something is missing; name the task, as in t = spawn %s(...), and wait for it", f.Name, p.Name, f.Name)
		}
	}
}

// asked makes what a task gives a Result, which is an Err if the task failed.
func (c *checker) asked(e *core.Expr, of *core.Type) {
	got := &core.Expr{Kind: core.Var, Pos: e.Pos, Name: core.Got, Type: of}
	if of.Kind == core.Unit {
		of = &core.Type{Kind: core.Named, Name: core.Nothing}
		got = &core.Expr{Kind: core.Make, Pos: e.Pos, Type: of, Name: core.Nothing}
	}
	e.Type = c.library(e.Pos, resultType, of, c.problem())
	made := &maker{c, e.Pos, e.Type}
	e.Arms = []*core.Arm{{Pos: e.Pos, Result: made.of("Ok", got)}, {Pos: e.Pos, Result: made.why("Exhausted")}}
}

// wait checks a call of one of the two methods that a task has.
func (c *checker) wait(e *core.Expr) {
	r := e.Args[0]
	if !awaits(e) {
		core.Fail(e.Pos, "task", "a task has no method %s; wait gives what it gives, and result a Result that says whether it failed", e.Name)
	}
	arity(e, 1)
	if r.Kind != core.Var {
		core.Fail(e.Pos, "task", "%s ends a task, so take it out of its list first, as in t = ts.pop()", e.Name)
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
