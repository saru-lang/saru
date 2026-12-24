package verify

import (
	"slices"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/kernel"
)

// The code after start runs even if the task never ends, and then nobody has
// shown that there is a value like the one that the call promises. So what is
// promised holds from the start on only for a function that is sure to end, and
// for any other one once the task was waited for.

// start gives the result of a call that runs as a task, and what will be known
// when it was waited for.
func (g *gen) start(st *state, e *core.Expr) (out *kernel.Term, due []*kernel.Term) {
	call := e.Args[0]
	f := g.prog.Fn(call.Name)
	in, final := g.calls(st, call)
	out = g.fresh(f.Name, sortOf(f.Result))
	result := out
	if f.Result.Kind == core.Unit {
		result = nil
	}
	st.assume(g.plain(out, f.Result)...)
	if result != nil {
		due = g.stored(out, f.Result)
	}
	for _, c := range g.ensures(f, in, final, result, true) {
		due = append(due, c.f)
	}
	if g.ends(f, map[string]bool{}) {
		st.assume(due...)
	}
	return out, due
}

// give puts a value in a variable, with what waiting for it will tell.
func (g *gen) give(st *state, name string, e *core.Expr) {
	var due []*kernel.Term
	switch {
	case e.Kind == core.Start:
		st.env[name], due = g.start(st, e)
	default:
		if e.Kind == core.Var && e.Move {
			due = st.due[e.Name]
		}
		st.env[name] = g.run(st, e)
	}
	delete(st.due, name)
	if due != nil {
		if st.due == nil {
			st.due = map[string][]*kernel.Term{}
		}
		st.due[name] = due
	}
}

// wait gives the result of a task. That it is there says that the call ended.
func (g *gen) wait(st *state, e *core.Expr) *kernel.Term {
	task := e.Args[0]
	out := st.env[task.Name]
	st.assume(st.due[task.Name]...)
	if e.Type.Kind == core.Unit {
		return nil
	}
	st.assume(g.stored(out, e.Type)...)
	return out
}

// ends says that a call of f is sure to end. Every loop and every circle of
// calls was shown to; what the system does was not, nor what some type does
// that is not known here, nor what waits for a channel, nor the tasks that a
// function is given, which it may wait for.
func (g *gen) ends(f *core.Fn, seen map[string]bool) bool {
	if f.Extern || f.Talks || f.Hears || slices.ContainsFunc(f.Params, func(p core.Param) bool { return p.Type.Tasks() }) {
		return false
	}
	seen[f.Name] = true
	for _, n := range f.Calls {
		if next := g.prog.Fn(n); next != nil && !next.Proof && !seen[n] && !g.ends(next, seen) {
			return false
		}
	}
	return true
}

// plain lists what is true of any value of type t for which there surely is
// one: how large its numbers and its lists are, and not what the type says
// always holds.
func (g *gen) plain(v *kernel.Term, t *core.Type) []*kernel.Term {
	if t.Kind != core.Named {
		return g.held(v, t)
	}
	d := g.prog.Type(t.Name)
	if !d.Struct || d.Machine == nil {
		return nil
	}
	var out []*kernel.Term
	for i, f := range d.Machine[0].Fields {
		out = append(out, g.plain(field(v, 0, i, sortOf(f.Type)), f.Type)...)
	}
	return out
}
