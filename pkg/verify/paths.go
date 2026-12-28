package verify

import (
	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/kernel"
)

const (
	// manyWays is on how many ways through a function a statement is looked at by itself at
	// most. A claim is easier to prove for a single way, but each choice doubles their number.
	// A function whose claims would know too much together gets fewer of them, down to one,
	// and what follows more ways is proved for all at once.
	manyWays = 256
	fewer    = 4
	// shareOfFacts is which part of its steps a function may spend on looking at the facts of
	// its claims if it is to get more than one way.
	shareOfFacts = 12
)

// split runs code that may end in several states, and goes on from each, or
// from one that stands for them all.
func (g *gen) split(st *state, run func(end func(*state)), rest func(*state)) {
	var ends []*state
	asked := g.asked()
	run(func(st *state) {
		if g.asked() > asked { // a loop in here asks what is claimed after it, and waits for no other way
			rest(st)
			return
		}
		ends = append(ends, st)
	})
	if len(ends) < 2 || len(ends)*(st.splits+1) <= g.ways {
		for _, end := range ends {
			end.splits = len(ends)*(st.splits+1) - 1
			rest(end)
		}
		return
	}
	one := g.joined(st, ends)
	one.splits = st.splits
	rest(one)
}

// asked is how many questions about what follows are open.
func (g *gen) asked() int {
	if g.loops == nil {
		return 0
	}
	return g.loops.asking
}

// renew gives a variable a value of which only its type is known.
func (g *gen) renew(st *state, n string) {
	old := st.env[n]
	v := g.fresh(n, old.Sort)
	st.env[n] = v
	delete(st.due, n)
	local, runs := g.fn.Locals[n]
	if !runs {
		return
	}
	if g.open(&core.Expr{Kind: core.Var, Name: n}) {
		g.learn(st, v, local.Type, g.held)
	} else {
		g.learn(st, v, local.Type, g.stored)
	}
	if local.Type.Kind == core.Slice && local.Mode == core.MutRef {
		st.assume(kernel.Eq(kernel.Len(v), kernel.Len(old)))
	}
}
