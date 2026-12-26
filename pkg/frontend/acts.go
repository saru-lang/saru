package frontend

import (
	"slices"

	"github.com/saru-lang/saru/pkg/core"
)

// What a function did outside of the program is in acts, in order. A promise of
// what is true at its end can speak of it, and so can proofs within its code.
// The standard library adds an act next to the call of the system that does it,
// with a line such as acts += [outside.Sent(to, data)] in a proof, and nothing
// takes one away or adds one elsewhere.

const outsidePath = "std/outside"

// actsHere says that a name stands for what the function at hand did outside.
func (c *checker) actsHere(name string) bool {
	return name == core.ActsName && c.scope[name] == nil && c.fnc != nil && !c.fnc.Proof && !c.before
}

// actsType gives the type of acts.
func (c *checker) actsType(pos core.Pos) *core.Type {
	if c.prog.Act == nil {
		m := c.mods[outsidePath]
		if m == nil {
			core.Fail(pos, "unknown-name", "acts is a list of what std::outside describes, so this needs a line use std::outside")
		}
		c.in(context{mod: m}, func() {
			c.prog.Act = c.resolve(pos, &core.Type{Kind: core.List, Elem: named("Act")}, false)
		})
	}
	return c.prog.Act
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
		if drops[f] && (says(f) || readsActs(f.Body)) {
			core.Fail(f.Pos, "acts", "%s has a value that may do something outside of the program when it is given up, so nothing can be said of acts here", f.Name)
		}
		// A parameter that only proofs see is no local.
		if f.Acts != core.Quiet && !f.Proof {
			_, taken := f.Locals[core.ActsName]
			if taken || slices.ContainsFunc(f.Params, func(p core.Param) bool { return p.Name == core.ActsName }) {
				core.Fail(f.Pos, "acts", "in %s, acts is what it does outside of the program, so nothing else can have this name", f.Name)
			}
		}
	}
	for _, t := range c.prog.Types {
		if f := c.prog.Fn(t.Drop); t.Drop != "" && f != nil && f.Acts == core.DoesAct && !f.Instance {
			core.Fail(f.Pos, "acts", "%s runs wherever a value is given up, and no promise tells of that, so it cannot add to acts", f.Name)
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
	return slices.ContainsFunc(f.Ensures, func(e *core.Expr) bool { return e.Reads(core.ActsName) })
}

// readsActs says that a proof within some code speaks of acts.
func readsActs(b []*core.Stmt) bool {
	reads := func(e *core.Expr) bool { return e.Reads(core.ActsName) }
	return slices.ContainsFunc(b, func(s *core.Stmt) bool {
		return reads(s.Expr) || slices.ContainsFunc(s.Invariants, reads) || readsActs(s.Then) || readsActs(s.Else) ||
			slices.ContainsFunc(s.Arms, func(a *core.Arm) bool { return readsActs(a.Body) })
	})
}

// adds says that some statement adds to acts.
func adds(b []*core.Stmt) bool {
	return slices.ContainsFunc(b, func(s *core.Stmt) bool {
		return s.Kind == core.Assign && s.Ghost && s.Place.Kind == core.Var && s.Place.Name == core.ActsName ||
			adds(s.Then) || adds(s.Else) || slices.ContainsFunc(s.Arms, func(a *core.Arm) bool { return adds(a.Body) })
	})
}
