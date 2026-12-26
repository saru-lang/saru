package verify

import (
	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/kernel"
)

// An end of a channel is a number to a proof, of which nothing is known.
// Sending and receiving may never return, so whatever they tell is known only
// after they did.

// channel gives an end of a new channel. Both are the same number.
func (g *gen) channel(st *state, e *core.Expr) *kernel.Term {
	if e.Index == 1 {
		return g.place(st, e.Args[0]).term
	}
	room := kernel.Le(kernel.Num(0), g.run(st, e.Args[0]))
	g.prove(st, e.Pos, "the room for messages is not negative", room)
	st.assume(room)
	return g.fresh("channel", kernel.Int)
}

// talk gives what sending or receiving tells. That a message came says that
// there is one, so what always holds of its type does.
func (g *gen) talk(st *state, e *core.Expr) *kernel.Term {
	if e.Name == "close" {
		return nil
	}
	end := e.Args[0].Args[0]
	if same := g.place(st, end).term; e.Name == "clone" {
		return same
	}
	at := 1
	if end.Type.Kind == core.Sender {
		g.run(st, e.Args[1])
		at++
	}
	if len(e.Args) > at {
		time := kernel.Le(kernel.Num(0), g.run(st, e.Args[at]))
		g.prove(st, e.Pos, "the time to wait is not negative", time)
		st.assume(time)
	}
	out := g.fresh(e.Name, sortOf(e.Type))
	st.assume(g.stored(out, e.Type)...)
	var ways []*kernel.Term
	for _, a := range e.Arms {
		if a.Result.Variant == 0 {
			ways = append(ways, hasTag(out, 0))
		} else {
			ways = append(ways, kernel.Eq(out, g.meaning(a.Result, nil)))
		}
	}
	st.assume(kernel.Or(ways...))
	return out
}

// publish gives what a Latest has at the moment. Another coroutine may have put
// it there, so all that is known is what always holds of its type.
func (g *gen) publish(st *state, e *core.Expr) *kernel.Term {
	if e.Name == "set" {
		g.run(st, e.Args[1])
		return nil
	}
	out := g.fresh(e.Name, sortOf(e.Type))
	st.assume(g.stored(out, e.Type)...)
	return out
}
