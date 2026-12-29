package frontend

import "github.com/saru-lang/saru/pkg/core"

// A fn of spec.sa that has only ensure lines says what is true of its result,
// and not what that is. Promises and proofs can speak of what it gives all the
// same, if it gives the same whenever it is given the same:
//
//	fn sin(x: f64) -> f64:
//	    ensure ...
//
//	law wave(x: f64):
//	    ensure abs(sin(x)) <= 1.0
//
// They know a function of which nothing is known but the ensure lines. That
// there is one follows from the impl, so the proof of that does not know what
// such functions promise: with an ensure line that nothing can fulfil, it would
// prove itself.

// unsaid gives the def that stands for such a function, which is made for the
// first that speaks of it.
func (c *checker) unsaid(e *core.Expr, s *specDecl, want *core.Type) *core.Def {
	if s.Law {
		core.Fail(e.Pos, "unknown-name", "%s is a law, which gives no value", e.Name)
	}
	if s.def == nil {
		s.def = &defDecl{decl: s.decl, requires: s.Requires, lazy: true, Def: &core.Def{Pos: s.Pos, Name: s.Name, Params: s.Params, Result: s.Result.Type,
			ResultName: s.Result.Name, Steady: true, Checks: where(s.Requires, s.Checks)}}
	}
	ordered(e, s.Params)
	args := c.solve(e, s.decl, c.targs(e, false), s.Params, e.Args, s.Result.Type, want, false)
	d := c.def(s.def, args)
	if _, seen := c.spokenOf[d.Name]; seen {
		return d
	}
	c.spokenOf[d.Name] = e.Pos
	c.spec(s, args)
	for i, p := range d.Params {
		if t := s.Params[i].Type; c.unlike(s.mod, t) {
			c.eitherWay(e.Pos, e.Name, t)
		}
		if t := c.loose(p.Type, map[string]bool{}); t != nil {
			c.eitherWay(e.Pos, e.Name, t)
		}
	}
	return d
}

func (c *checker) eitherWay(at core.Pos, name string, t *core.Type) {
	core.Fail(at, "type", "promises cannot speak of what %s gives: two values of %s can be equal and yet be stored in different ways, so %s might tell them apart; they can if it says ensure result == ... or return ... in %s", name, t.Shown(), name, specFile)
}

// loose finds a type within t of which code may see more than promises do, such
// as a map, whose entries have an order in memory. A type within itself counts as
// one, because nobody could say in one line that memory can hold its values.
func (c *checker) loose(t *core.Type, within map[string]bool) *core.Type {
	switch t.Kind {
	case core.Int, core.Bool, core.Float:
		return nil
	case core.List:
		return c.loose(t.Elem, within)
	case core.Named:
		d := c.prog.Type(t.Name)
		if d.Opaque || d.Mixed || d.Shared || d.Model != nil || d.Drop != "" || within[t.Name] || c.carries(t) {
			return t
		}
		within[t.Name] = true
		defer delete(within, t.Name)
		for _, v := range d.Logic {
			for _, f := range v.Fields {
				if f.Ghost {
					return t
				}
				if of := c.loose(f.Type, within); of != nil {
					return of
				}
			}
		}
		return nil
	}
	return t
}

// steadies requires that the functions which promises speak of give the same
// each time.
func (c *checker) steadies() {
	c.linked()
	// One impl can be for any types, and promises speak of it for particular ones.
	spoken := map[*specDecl]core.Pos{}
	for _, s := range c.prog.Specs {
		if at, asked := c.spokenOf[s.Name]; asked {
			if _, seen := spoken[c.declares[s]]; !seen {
				spoken[c.declares[s]] = at
			}
		}
	}
	for _, s := range c.prog.Specs {
		at, asked := spoken[c.declares[s]]
		if s.Steady = asked; !asked {
			continue
		}
		for _, f := range c.prog.Fns {
			if f.Implements != s {
				continue
			}
			// For any type, only this says how the values are stored.
			for _, q := range f.Params {
				if t := c.modelled(q.Type); t != nil {
					c.eitherWay(at, s.Name, t)
				}
			}
			if !c.prog.Sure(f) || c.prog.Varies(f) {
				core.Fail(at, "effect", "promises cannot speak of what %s gives: it uses the system, a channel or an Atomic, so it may give something else each time", s.Name)
			}
		}
	}
}

// modelled finds a type within t whose values stand for others.
func (c *checker) modelled(t *core.Type) *core.Type {
	if t.Elem != nil {
		return c.modelled(t.Elem)
	}
	if t.Kind != core.Named {
		return nil
	}
	if c.prog.Type(t.Name).Model != nil {
		return t
	}
	for _, a := range t.Args {
		if of := c.modelled(a); of != nil {
			return of
		}
	}
	return nil
}
