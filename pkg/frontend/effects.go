package frontend

import (
	"slices"

	"github.com/saru-lang/saru/pkg/core"
)

// What a function did outside of the program is in effects, in order. A promise of
// what is true at its end can speak of it, and so can proofs within its code.
// The standard library adds an effect next to the call of the system that does it,
// with a line such as effects += [effects.Sent(to, data)] in a proof, and nothing
// takes one away or adds one elsewhere.
//
// To proofs, it is a List[effects.Effect]. The word is that of a home as well (homes.go),
// so effects.connectCount() is a method of the value, and effects.Sent is what the home has. The
// name behind the dot decides which it is: what takes such a list first is a method.

const (
	effectsPath = "std/builtin/effects"
	effectType  = "Effect"
)

// maySpeakOf notes that a module may speak of effects, which needs the module that
// describes them.
func (p *parser) maySpeakOf(t token) {
	if t.text == core.EffectsName && !p.src.is(effectsPath) {
		p.src.uses[homeUse+effectsPath] = token{text: effectsPath, pos: t.pos}
	}
}

// effectsHere says that a name stands for what the function at hand did outside.
func (c *checker) effectsHere(name string) bool {
	return name == core.EffectsName && c.scope[name] == nil && c.fnc != nil && !c.fnc.Proof && !c.before
}

// aheadOfHome tells that a value called effects stands ahead of what e names in the module.
func (c *checker) aheadOfHome(e *core.Expr) {
	if r := e.Args[0]; r.Kind == core.Var && r.Pos.Made == 0 && c.scope[core.EffectsName] != nil && c.scope[core.EffectsName].id == r.Name && c.homeWith(core.EffectsName, e.Name) != nil {
		core.Fail(e.Pos, "effects", "a value called effects stands ahead of effects.%s; give the value another name, such as did", e.Name)
	}
}

// effectsType gives the type of effects.
func (c *checker) effectsType(pos core.Pos) *core.Type {
	if c.prog.Effects == nil {
		m := c.mods[effectsPath]
		c.in(context{mod: m}, func() {
			c.prog.Effects = c.resolve(pos, &core.Type{Kind: core.List, Elem: named(effectType)}, false)
		})
	}
	return c.prog.Effects
}

// acting finds out which functions do something outside of the program: those
// that say so themselves, and all that call one. Of a function that only an
// interface promises, nobody knows, and neither of one that may give up a value
// whose drop calls such a function.
func (c *checker) acting() {
	callers := map[string][]*core.Fn{}
	var next []*core.Fn
	for _, f := range c.prog.Fns {
		for _, n := range f.Calls {
			callers[n] = append(callers[n], f)
		}
		switch promised := f.Extern && f.Module == ""; {
		case f.Proof:
		case adds(f.Body), f.Extern && !promised && says(f):
			f.Acts = core.DoesAct
			next = append(next, f)
		case promised:
			f.Acts = core.MayAct
			next = append(next, f)
		}
	}
	spread := func() {
		for len(next) > 0 {
			f := next[0]
			next = next[1:]
			for _, g := range callers[f.Name] {
				if !g.Proof && g.Acts < f.Acts {
					g.Acts = f.Acts
					next = append(next, g)
				}
			}
		}
	}
	spread()
	// A drop may itself give up such a value, so this goes on until nothing changes.
	drops := map[*core.Fn]bool{}
	for {
		acts := c.dropsThatAct()
		if len(acts) == 0 {
			break
		}
		for _, f := range c.prog.Fns {
			if !f.Proof && !drops[f] && mayGiveUp(f, acts) {
				drops[f] = true
				if f.Acts == core.Quiet {
					f.Acts = core.MayAct
					next = append(next, f)
				}
			}
		}
		if len(next) == 0 {
			break
		}
		spread()
	}
	for _, f := range c.prog.Fns {
		if drops[f] && (says(f) || readsEffects(f.Body)) {
			core.Fail(f.Pos, "effects", "%s has a value that may do something outside of the program when it is given up, so nothing can be said of effects here", f.Name)
		}
		// A parameter that only proofs see is no local.
		if f.Acts != core.Quiet && !f.Proof {
			_, taken := f.Locals[core.EffectsName]
			if taken || slices.ContainsFunc(f.Params, func(p core.Param) bool { return p.Name == core.EffectsName }) {
				core.Fail(f.Pos, "effects", "in %s, effects is what it does outside of the program, so nothing else can have this name", f.Name)
			}
		}
	}
	for _, t := range c.prog.Types {
		if f := c.prog.Fn(t.Drop); t.Drop != "" && f != nil && f.Acts == core.DoesAct && !f.Instance {
			core.Fail(f.Pos, "effects", "%s runs wherever a value is given up, and no promise tells of that, so it cannot add to effects", f.Name)
		}
	}
}

// dropsThatAct gives the types whose values may do something outside of the
// program when they are given up, alone or as a part of another value.
func (c *checker) dropsThatAct() map[string]bool {
	out := map[string]bool{}
	for _, t := range c.prog.Types {
		if f := c.prog.Fn(t.Drop); t.Drop != "" && f != nil && f.Acts != core.Quiet {
			out[t.Name] = true
		}
	}
	for more := len(out) > 0; more; {
		more = false
		for _, t := range c.prog.Types {
			if !out[t.Name] && slices.ContainsFunc(slices.Concat(t.Logic, t.Machine), func(v core.Variant) bool {
				return slices.ContainsFunc(v.Fields, func(p core.Param) bool { return !p.Ghost && within(p.Type, out) })
			}) {
				out[t.Name], more = true, true
			}
		}
	}
	return out
}

// within says that a value of type t can own one of these types.
func within(t *core.Type, types map[string]bool) bool {
	return t != nil && (t.Kind == core.Named && types[t.Name] || within(t.Elem, types) ||
		slices.ContainsFunc(t.Args, func(a *core.Type) bool { return within(a, types) }))
}

// mayGiveUp says that such a value may be given up in f. It is content with any
// value of these types that f can see.
func mayGiveUp(f *core.Fn, types map[string]bool) bool {
	var expr func(e *core.Expr) bool
	var block func(b []*core.Stmt) bool
	expr = func(e *core.Expr) bool {
		return e != nil && (within(e.Type, types) || slices.ContainsFunc(e.Args, expr) ||
			slices.ContainsFunc(e.Arms, func(a *core.Arm) bool { return expr(a.Result) || block(a.Body) }))
	}
	block = func(b []*core.Stmt) bool {
		return slices.ContainsFunc(b, func(s *core.Stmt) bool {
			return !s.Ghost && (expr(s.Expr) || expr(s.Place) || block(s.Then) || block(s.Else) ||
				slices.ContainsFunc(s.Arms, func(a *core.Arm) bool { return expr(a.Result) || block(a.Body) }))
		})
	}
	return !f.Extern && (within(f.Result, types) || block(f.Body) ||
		slices.ContainsFunc(f.Params, func(p core.Param) bool { return !p.Ghost && within(p.Type, types) }))
}

func says(f *core.Fn) bool {
	return slices.ContainsFunc(f.Ensures, func(e *core.Expr) bool { return e.Reads(core.EffectsName) })
}

// readsEffects says that a proof within some code speaks of effects.
func readsEffects(b []*core.Stmt) bool {
	reads := func(e *core.Expr) bool { return e.Reads(core.EffectsName) }
	return slices.ContainsFunc(b, func(s *core.Stmt) bool {
		return reads(s.Expr) || slices.ContainsFunc(s.Invariants, reads) || readsEffects(s.Then) || readsEffects(s.Else) ||
			slices.ContainsFunc(s.Arms, func(a *core.Arm) bool { return readsEffects(a.Body) })
	})
}

// adds says that some statement adds to effects.
func adds(b []*core.Stmt) bool {
	return slices.ContainsFunc(b, func(s *core.Stmt) bool {
		return s.Kind == core.Assign && s.Ghost && s.Place.Kind == core.Var && s.Place.Name == core.EffectsName ||
			adds(s.Then) || adds(s.Else) || slices.ContainsFunc(s.Arms, func(a *core.Arm) bool { return adds(a.Body) })
	})
}
