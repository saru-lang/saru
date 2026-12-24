package verify

import (
	"maps"
	"slices"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/kernel"
)

// fewWays is on how many ways through a function a statement is looked at by
// itself. A claim is easier to prove for a single way, but each choice doubles
// their number, so what follows more of them is proved for all ways at once.
const fewWays = 256

// split runs code that may end in several states, and goes on from each, or
// from one that stands for them all.
func (g *gen) split(st *state, run func(end func(*state)), rest func(*state)) {
	var ends []*state
	run(func(st *state) { ends = append(ends, st) })
	if len(ends) < 2 || len(ends)*(st.splits+1) <= fewWays {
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

// joined gives a state of which all is true that is true of each of the ends,
// which began as st. A number says which of them it is, and what only holds in
// one of them holds if the number is that one.
func (g *gen) joined(st *state, ends []*state) *state {
	at := st.fork()
	which := g.fresh("way", kernel.Int)
	in := func(k int, f *kernel.Term) *kernel.Term {
		return kernel.Implies(kernel.Eq(which, kernel.Num(int64(k))), f)
	}
	ways := make([]*kernel.Term, len(ends))
	for k := range ends {
		ways[k] = kernel.Eq(which, kernel.Num(int64(k)))
	}
	at.assume(kernel.Or(ways...))
	for k, end := range ends {
		for _, f := range end.hyps[len(st.hyps):] {
			at.assume(in(k, f))
		}
	}
	for _, n := range slices.Sorted(maps.Keys(st.env)) {
		if !slices.ContainsFunc(ends, func(end *state) bool { return end.env[n] != ends[0].env[n] }) {
			at.env[n] = ends[0].env[n]
			continue
		}
		g.renew(at, n)
		for k, end := range ends {
			at.assume(in(k, same(at.env[n], end.env[n])))
		}
	}
	at.due = nil
	for k, end := range ends {
		for n, due := range end.due {
			if _, ok := st.env[n]; !ok {
				continue
			}
			if at.due == nil {
				at.due = map[string][]*kernel.Term{}
			}
			for _, f := range due {
				at.due[n] = append(at.due[n], in(k, f))
			}
		}
	}
	return at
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
		st.assume(g.held(v, local.Type)...)
	} else {
		st.assume(g.stored(v, local.Type)...)
	}
	if local.Type.Kind == core.Slice && local.Mode == core.MutRef {
		st.assume(kernel.Eq(kernel.Len(v), kernel.Len(old)))
	}
}
