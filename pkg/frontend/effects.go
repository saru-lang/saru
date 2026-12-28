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
// whose drop does something, or a value of any type.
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
	for c.prog.SpreadLeaves() {
		for _, f := range c.prog.Fns {
			if f.Acts == core.Quiet && !f.Proof && !f.Extern && c.prog.LeavesIn(f, f.Body) {
				f.Acts = core.MayAct
				next = append(next, f)
			}
		}
		spread()
	}
	for _, f := range c.prog.Fns {
		// A parameter that only proofs see is no local.
		if f.Acts != core.Quiet && !f.Proof {
			_, taken := f.Locals[core.EffectsName]
			if taken || slices.ContainsFunc(f.Params, func(p core.Param) bool { return p.Name == core.EffectsName }) {
				core.Fail(f.Pos, "effects", "in %s, effects is what it does outside of the program, so nothing else can have this name", f.Name)
			}
		}
	}
}

func says(f *core.Fn) bool {
	return slices.ContainsFunc(f.Ensures, func(e *core.Expr) bool { return e.Reads(core.EffectsName) })
}

// adds says that some statement adds to effects.
func adds(b []*core.Stmt) bool {
	return slices.ContainsFunc(b, func(s *core.Stmt) bool {
		return s.Kind == core.Assign && s.Ghost && s.Place.Kind == core.Var && s.Place.Name == core.EffectsName ||
			adds(s.Then) || adds(s.Else) || slices.ContainsFunc(s.Arms, func(a *core.Arm) bool { return adds(a.Body) })
	})
}
