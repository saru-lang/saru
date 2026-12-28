package verify

import (
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/kernel"
)

// What the function at hand did outside of the program so far is a list that
// only grows. A call adds a list of which its promises are known, and whatever
// may do more than is known adds a list of which nothing is.

// canTell says that what a function promises may speak of its effects. One that has
// a parameter with this name does nothing outside, and speaks of that.
func (g *gen) canTell(f *core.Fn) bool {
	return g.prog.Effects != nil && !f.Proof && !slices.ContainsFunc(f.Params, func(p core.Param) bool { return p.Name == core.EffectsName })
}

// unknownEffects gives a list of effects of which nothing is known.
func (g *gen) unknownEffects() *kernel.Term {
	return g.fresh(core.EffectsName, g.sortOf(g.prog.Effects))
}

// did adds effects to those of the function at hand. The first ones are the list, so
// that a promise about them reads as the callee has made it.
func (g *gen) did(st *state, effects *kernel.Term) {
	if effects.Op == kernel.OpEmpty {
		return
	}
	if so := st.env[core.EffectsName]; so.Op != kernel.OpEmpty {
		effects = kernel.Concat(so, effects)
	}
	st.env[core.EffectsName] = effects
}

// didSome adds effects of which nothing is known. No proof can speak of them where
// no code at hand has the type of an effect.
func (g *gen) didSome(st *state) {
	if g.canTell(g.fn) {
		g.did(st, g.unknownEffects())
	}
}

// maybeDid takes over what was done in a part of an expression that runs only
// under a condition.
func (g *gen) maybeDid(st *state, when *kernel.Term, side *state) {
	if was, is := st.env[core.EffectsName], side.env[core.EffectsName]; was != is {
		st.env[core.EffectsName] = choose(when, is, was)
	}
}

// began gives the act that starts a coroutine. What the coroutine does is no
// act of the function that started it, as nobody knows how far it is.
func (g *gen) began() *kernel.Term {
	s := g.sortOf(g.prog.Effects.Elem)
	i := slices.IndexFunc(g.prog.Type(g.prog.Effects.Elem.Name).Logic, func(v core.Variant) bool { return strings.HasSuffix(v.Name, "CoroutineStarted") })
	if i < 0 {
		panic("std::builtin::effects has none for a coroutine that begins")
	}
	return kernel.Push(kernel.Empty(g.sortOf(g.prog.Effects)), kernel.Con(s, i))
}

// act says that some statement may do something outside of the program.
func (g *gen) act(b []*core.Stmt) bool {
	return slices.ContainsFunc(b, func(s *core.Stmt) bool {
		return !s.Ghost && (g.prog.LeavesIn(g.fn, []*core.Stmt{s}) || g.acts(s.Expr) || g.acts(s.Place) || g.act(s.Then) || g.act(s.Else) ||
			slices.ContainsFunc(s.Arms, func(a *core.Arm) bool { return g.act(a.Body) }))
	})
}

func (g *gen) acts(e *core.Expr) bool {
	if e == nil {
		return false
	}
	if e.Kind == core.Call {
		if f := g.prog.Fn(e.Name); f != nil && f.Acts != core.Quiet {
			return true
		}
	}
	return slices.ContainsFunc(e.Args, g.acts) || slices.ContainsFunc(e.Arms, func(a *core.Arm) bool { return g.acts(a.Result) })
}
