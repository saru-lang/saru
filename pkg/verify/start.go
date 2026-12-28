package verify

import (
	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/kernel"
)

// The code after spawn runs even if the coroutine never ends, and then nobody
// has shown that there is a value like the one that the call promises. So what
// is promised holds from the start on only for a function that is sure to end,
// and for any other one once the coroutine was waited for.

// start gives the result of a call that runs as a coroutine, and what will be
// known when it was waited for.
func (g *gen) start(st *state, e *core.Expr) (out *kernel.Term, due []*kernel.Term) {
	call := e.Args[0]
	f := g.prog.Fn(call.Name)
	in, final := g.calls(st, call)
	if f.Acts != core.Quiet && g.prog.Effects != nil {
		g.did(st, g.began())
	}
	out = g.fresh(f.Name, g.sortOf(f.Result))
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
	if g.prog.Sure(f) {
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

// result gives what a coroutine gave, or that it failed. Only the first says
// that the call ended.
func (g *gen) result(st *state, e *core.Expr) *kernel.Term {
	coroutine := e.Args[0]
	given := st.env[coroutine.Name]
	due := append([]*kernel.Term{}, st.due[coroutine.Name]...)
	if of := coroutine.Type.Elem; of.Kind != core.Unit {
		due = append(due, g.stored(given, of)...)
	}
	out := g.fresh("result", g.sortOf(e.Type))
	well := kernel.Eq(out, g.meaning(e.Arms[0].Result, env{core.Got: given}))
	st.assume(kernel.Or(
		kernel.And(append([]*kernel.Term{well}, due...)...),
		kernel.Eq(out, g.meaning(e.Arms[1].Result, nil)),
	))
	return out
}

// wait gives the result of a coroutine. That it is there says that the call
// ended.
func (g *gen) wait(st *state, e *core.Expr) *kernel.Term {
	coroutine := e.Args[0]
	out := st.env[coroutine.Name]
	st.assume(st.due[coroutine.Name]...)
	if e.Type.Kind == core.Unit {
		return nil
	}
	g.learn(st, out, e.Type, g.stored)
	return out
}

// plain lists what is true of any value of type t for which there surely is
// one: how large its numbers and its lists are, and not what the type says
// always holds.
func (g *gen) plain(v *kernel.Term, t *core.Type) []*kernel.Term {
	if t.Kind != core.Named {
		return g.held(v, t)
	}
	d := g.prog.Type(t.Name)
	if g.hides(v, t) {
		return g.ofShown(v, t, g.plain)
	}
	if !d.Struct || d.Machine == nil {
		return nil
	}
	var out []*kernel.Term
	for i, f := range d.Machine[0].Fields {
		if !f.Ghost {
			out = append(out, g.plain(g.fieldOf(v, t, 0, i, f.Type), f.Type)...)
		}
	}
	return out
}
