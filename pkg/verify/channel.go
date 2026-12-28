package verify

import (
	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/kernel"
)

// An end of a channel is a number to a proof, of which nothing is known.
// Sending and receiving may never return, so whatever they tell is known only
// after they did.

// channel gives the ends of a new channel. Both are the same number.
func (g *gen) channel(st *state, e *core.Expr) *kernel.Term {
	room := kernel.Le(kernel.Num(0), g.run(st, e.Args[0]))
	g.prove(st, e.Pos, "the room for messages is not negative", room)
	st.assume(room)
	end := g.fresh("channel", kernel.Int)
	return g.made(e.Type, 0, []*kernel.Term{end, end})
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
	var sent *kernel.Term
	if end.Type.Kind == core.Sender {
		sent = g.run(st, e.Args[1])
		at++
	}
	if len(e.Args) > at {
		g.run(st, e.Args[at])
	}
	out := g.fresh(e.Name, g.sortOf(e.Type))
	g.learn(st, out, e.Type, g.stored)
	var ways []*kernel.Term
	for _, a := range e.Arms {
		if a.Result.Variant == 0 {
			ways = append(ways, hasTag(out, 0))
		} else {
			ways = append(ways, kernel.Eq(out, g.meaning(a.Result, nil)))
		}
	}
	st.assume(kernel.Or(ways...))
	if t := end.Type.Elem; sent != nil && g.leavesTrace(t) { // what does not go out is given up
		g.perhaps(st, kernel.Not(hasTag(out, 0)), func(side *state) { g.gone(side, t, sent, nil) })
	}
	return out
}

// publish gives what an Atomic has at the moment. Another coroutine may have put
// it there, so all that is known is what always holds of its type.
func (g *gen) publish(st *state, e *core.Expr) *kernel.Term {
	if e.Name == "set" {
		g.run(st, e.Args[1])
		return nil
	}
	out := g.fresh(e.Name, g.sortOf(e.Type))
	g.learn(st, out, e.Type, g.stored)
	return out
}
