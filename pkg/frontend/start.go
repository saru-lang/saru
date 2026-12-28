package frontend

import (
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// A coroutine is a call that may still run while the code after it does. It
// never outlives the function that has it: whoever holds a coroutine when a
// scope ends waits for it there. To a proof it is what the call gives.

// starting stands for the coroutines that the statement at hand started, which
// no variable has yet.
const starting = "."

// waits is the name of the method that gives the result of a coroutine, and
// results that of the one that gives a Result, which says so if the coroutine
// failed.
const (
	waits         = "wait"
	results       = "result"
	coroutineType = "Coroutine"
)

// awaits says whether e takes a coroutine and waits for it.
func awaits(e *core.Expr) bool { return e.Name == waits || e.Name == results }

// spawnWord starts a coroutine where the name of a function follows it.
const spawnWord = "spawn"

// coroutinesUse stands for the module that every program with coroutines needs,
// which reaches the processor through another.
const (
	coroutinesUse  = "&"
	coroutinesPath = "std/internal/coroutines"
	machinePath    = "std/internal/machine"
	// inner begins the names of both, so that no other module has them.
	inner = "~"
)

// start parses spawn f(x).
func (p *parser) start() *core.Expr {
	e := node(core.Start, p.next().pos)
	p.src.uses[coroutinesUse] = token{text: coroutinesPath, pos: e.Pos}
	e.Args = []*core.Expr{p.unary()}
	return e
}

// left gives what spawn f(x) means when it stands alone: the coroutine belongs
// to the function at hand, which waits for it before it returns. All such
// coroutines are in one list, from which those that are done are taken when it
// is full.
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
		Type: &core.Type{Kind: core.Vec, Elem: named(coroutineType)}}
}

// start checks a call that runs as a coroutine.
func (c *checker) start(e *core.Expr) {
	c.top = true // what is wrong with a change is said below
	call := c.value(e.Args[0], nil)
	if e.Args[0] = call; call.Kind != core.Call {
		core.Fail(e.Pos, "coroutine", "spawn stands before a call of a fn")
	}
	f := c.prog.Fn(call.Name)
	for _, p := range f.Params {
		if p.Mode == core.MutRef {
			core.Fail(e.Pos, "coroutine", "%s changes %s, and a coroutine shares nothing that changes; let the value move into it, and give the new one back", f.Name, p.Name)
		}
	}
	if c.prog.Views(f.Result) && !c.prog.Generic(f.Result) {
		core.Fail(e.Pos, "coroutine", "%s gives a view, and the result of a coroutine has to be a value of its own", f.Name)
	}
	if c.prog.Ends(f.Result) {
		core.Fail(e.Pos, "coroutine", "%s gives an end of a channel, and nobody could give that up before the coroutine was waited for; make the channel here and pass an end", f.Name)
	}
	if e.Index == core.NoName {
		c.ownless(e.Pos, f)
	}
	e.Type = &core.Type{Kind: core.Coroutine, Elem: f.Result}
}

// ownless requires that nobody misses what a coroutine without a name does if
// it fails, as nobody learns of that. Who receives what it sends would take the
// part that came for all there is. In a loop over what comes from elsewhere,
// each coroutine stands for itself.
func (c *checker) ownless(pos core.Pos, f *core.Fn) {
	if f.Result.Kind != core.Unit {
		core.Fail(pos, "unused-result", "%s gives a result, which nobody would get; name the coroutine, as in t = spawn %s(...), and wait for it", f.Name, f.Name)
	}
	if slices.ContainsFunc(c.loops, func(l *loop) bool { return l.hears }) {
		return
	}
	for _, p := range f.Params {
		if c.prog.Sends(p.Type) {
			core.Fail(pos, "coroutine", "%s sends through %s, and if it ran out of memory halfway, nobody would learn that something is missing; name the coroutine, as in t = spawn %s(...), and wait for it", f.Name, p.Name, f.Name)
		}
	}
}

// asked makes what a coroutine gives a Result, which is an Err if the coroutine
// failed.
func (c *checker) asked(e *core.Expr, of *core.Type) {
	got := &core.Expr{Kind: core.Var, Pos: e.Pos, Name: core.Got, Type: of}
	if of.Kind == core.Unit {
		of = &core.Type{Kind: core.Named, Name: core.Void}
		got = &core.Expr{Kind: core.Make, Pos: e.Pos, Type: of, Name: core.Void}
	}
	e.Type = c.library(e.Pos, resultType, of, c.problem())
	made := &maker{c, e.Pos, e.Type}
	e.Arms = []*core.Arm{{Pos: e.Pos, Result: made.of("Ok", got)}, {Pos: e.Pos, Result: made.why("Exhausted")}}
}

// wait checks a call of one of the two methods that a coroutine has.
func (c *checker) wait(e *core.Expr) {
	r := e.Args[0]
	if !awaits(e) {
		core.Fail(e.Pos, "coroutine", "a coroutine has no method %s; wait gives what it gives, and result a Result that says whether it failed", e.Name)
	}
	arity(e, 1)
	if r.Kind != core.Var {
		core.Fail(e.Pos, "coroutine", "%s ends a coroutine, so take it out of its list first, as in t = ts.pop()", e.Name)
	}
	r.Move = true
	delete(c.live, r.Name)
	e.Kind = core.Builtin
}

// coroutine gives the type that Coroutine[T] or Coroutine means.
func (c *checker) coroutine(pos core.Pos, t *core.Type, machine bool) *core.Type {
	if !machine {
		misplaced(pos)
	}
	out := &core.Type{Kind: core.Coroutine, Elem: nothing}
	switch len(t.Args) {
	case 0:
	case 1:
		out.Elem = c.resolve(pos, t.Args[0], true)
		noCoroutines(pos, []*core.Type{out.Elem})
	default:
		core.Fail(pos, "type", "Coroutine takes one type, that of the result")
	}
	return out
}

func misplaced(pos core.Pos) {
	core.Fail(pos, "coroutine", "a coroutine can be in a variable, in a list that is a variable, and in a move parameter, and nowhere else")
}

func noCoroutines(pos core.Pos, ts []*core.Type) {
	if slices.ContainsFunc(ts, (*core.Type).Coroutines) {
		misplaced(pos)
	}
}

// still refuses to look into coroutines, whose results are not there yet.
func still(pos core.Pos, t *core.Type) {
	if t.Coroutines() {
		core.Fail(pos, "coroutine", "a coroutine can only be waited for, moved and kept in a list; wait gives its result")
	}
}

// coroutines checks where the signature of f has coroutines.
func (c *checker) coroutines(f *core.Fn) {
	for _, p := range f.Params {
		if p.Type.Coroutines() && (p.Mode != core.Own || p.Type.Kind == core.Slice) {
			core.Fail(f.Pos, "coroutine", "%s holds a coroutine, so write move before it", p.Name)
		}
	}
	if f.Result.Coroutines() {
		core.Fail(f.Pos, "coroutine", "%s cannot return a coroutine, because none outlives the function that started it", f.Name)
	}
}

// waitFirst puts the coroutines ahead of what they may read among names that
// are freed together.
func (c *checker) waitFirst(names []string) {
	rank := func(n string) int {
		if _, _, t := c.prog.Part(c.fnc, n); t.Coroutines() {
			return 0
		}
		return 1
	}
	slices.SortStableFunc(names, func(a, b string) int { return rank(a) - rank(b) })
}

// lent requires that no coroutine still reads memory that changes at pos.
func (t *tracker) lent(s sources, pos core.Pos, why string) {
	for n, v := range t.coroutines {
		if !s.overlap(v) {
			continue
		}
		what := shown(s)
		if strings.HasPrefix(what, ".held") || what == "" {
			core.Fail(pos, "lent", "a coroutine reads a value that has no name and is gone after this statement; give it a name first")
		}
		by := "a coroutine"
		if name := plain(n); !strings.HasPrefix(name, ".") && name != "" {
			by += " in " + name
		}
		core.Fail(pos, "lent", "%s %s while %s may still read it; wait for the coroutine first", what, why, by)
	}
}
