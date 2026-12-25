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
			core.Fail(pos, "unknown-name", "acts is a list of what std.outside describes, so this needs a line use std.outside")
		}
		c.in(context{mod: m}, func() {
			c.prog.Act = c.resolve(pos, &core.Type{Kind: core.List, Elem: named("Act")}, false)
		})
	}
	return c.prog.Act
}

// acting finds out which functions do something outside of the program: those
// that say so themselves, and all that call one. Of a function that only an
// interface promises, nobody knows.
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
	for _, f := range c.prog.Fns {
		if f.Acts == core.Quiet {
			continue
		}
		if _, taken := f.Locals[core.ActsName]; taken {
			core.Fail(f.Pos, "acts", "in %s, acts is what it does outside of the program, so nothing else can have this name", f.Name)
		}
	}
	for _, t := range c.prog.Types {
		if f := c.prog.Fn(t.Drop); t.Drop != "" && f != nil && f.Acts == core.DoesAct && !f.Instance {
			core.Fail(f.Pos, "acts", "%s runs wherever a value is given up, and no promise tells of that, so it cannot add to acts", f.Name)
		}
	}
}

func says(f *core.Fn) bool {
	return slices.ContainsFunc(f.Ensures, func(e *core.Expr) bool { return e.Reads(core.ActsName) })
}

// adds says that some statement adds to acts.
func adds(b []*core.Stmt) bool {
	return slices.ContainsFunc(b, func(s *core.Stmt) bool {
		return s.Kind == core.Assign && s.Ghost && s.Place.Kind == core.Var && s.Place.Name == core.ActsName ||
			adds(s.Then) || adds(s.Else) || slices.ContainsFunc(s.Arms, func(a *core.Arm) bool { return adds(a.Body) })
	})
}
