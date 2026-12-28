package core

import (
	"slices"
	"strings"
)

// Where a value ends, its drop runs, and it may do something outside of the program. What
// is said here of which statements end which values has to be what pkg/ir does, since the
// prover adds to effects by it. TestWhatIsGivenUpIsWhatIsProved holds the two together.

// GivenUp names what an interface promises with drop: what giving up a value does, with all
// that is in it. Each type that implements such an interface gets a function of this name
// that does no more, and shows that.
const GivenUp = "drop as a whole"

// Leaves says that something may be done outside of the program when a value of type t is
// given up. Of one that stands for any type, nobody knows.
func (p *Program) Leaves(t *Type) bool {
	switch {
	case t == nil || t.IsView() || t.Kind == Sender: // the last Receiver gives up what still lies in a channel
		return false
	case t.Kind == Named:
		return p.types[t.Name].Leaves || slices.ContainsFunc(t.Args, p.Leaves)
	}
	return p.Leaves(t.Elem)
}

// SpreadLeaves notes for each type whether Leaves holds of it, by what is known of the
// functions so far. It says whether that has changed anything.
func (p *Program) SpreadLeaves() bool {
	changed := false
	for more := true; more; {
		more = false
		for _, t := range p.Types {
			if !t.Leaves && p.mayLeave(t) {
				t.Leaves, more, changed = true, true, true
			}
		}
	}
	return changed
}

func (p *Program) mayLeave(t *TypeDecl) bool {
	if f := p.Fn(t.Drop); t.Opaque || t.Drop != "" && (f == nil || f.Acts != Quiet) {
		return true
	}
	return slices.ContainsFunc(t.Machine, func(v Variant) bool {
		return slices.ContainsFunc(v.Fields, func(f Param) bool { return !f.Ghost && f.Mode != Ref && p.Leaves(f.Type) })
	})
}

// GivesUp gives the types of what a statement gives up itself, without those within it.
func (p *Program) GivesUp(f *Fn, s *Stmt) []*Type {
	if s.Ghost {
		return nil
	}
	var out []*Type
	for _, n := range s.Drops {
		_, _, t := p.Part(f, n)
		out = append(out, t)
	}
	if s.DropOld {
		out = append(out, s.Place.Type)
	}
	return out
}

// Empties gives the type of the values that a call of a builtin may give up, or nil. What
// is sent goes if nobody takes it, and a message that is received belongs to who asked. An
// Atomic may give one up with any call but one for a further Atomic.
func (e *Expr) Empties() *Type {
	if e.Kind != Builtin || len(e.Args) == 0 {
		return nil
	}
	switch t := e.Args[0].Type; {
	case t == nil:
	case t.Kind == Vec && (e.Name == "clear" || e.Name == "truncate"), t.Kind == Sender && e.Name == "send",
		t.Kind == Receiver && e.Name == "close", t.Kind == Atomic && e.Name != "clone":
		return t.Elem
	}
	return nil
}

// LeavesIn says that running b may do something outside of the program by giving up a
// value.
func (p *Program) LeavesIn(f *Fn, b []*Stmt) bool {
	return slices.ContainsFunc(b, func(s *Stmt) bool {
		return !s.Ghost && (slices.ContainsFunc(p.GivesUp(f, s), p.Leaves) || p.leavesIn(f, s.Expr) || p.leavesIn(f, s.Place) ||
			p.LeavesIn(f, s.Then) || p.LeavesIn(f, s.Else) || p.LeavesIn(f, s.Runs) ||
			slices.ContainsFunc(s.Arms, func(a *Arm) bool { return p.leavesIn(f, a.Result) || p.LeavesIn(f, a.Body) }))
	})
}

func (p *Program) leavesIn(f *Fn, e *Expr) bool {
	return e != nil && (p.Leaves(e.Empties()) || slices.ContainsFunc(e.Args, func(a *Expr) bool { return p.leavesIn(f, a) }) ||
		slices.ContainsFunc(e.Arms, func(a *Arm) bool { return p.leavesIn(f, a.Result) || p.LeavesIn(f, a.Body) }))
}

// MayRun says that f may run when a value of type t is given up. Generic code is not told
// from what is made of it for particular types.
func (p *Program) MayRun(t *Type, f *Fn) bool {
	seen := map[string]bool{}
	var runs func(name string) bool
	var ends func(t *Type) bool
	ends = func(t *Type) bool {
		if t == nil || t.Kind != Named {
			return t != nil && ends(t.Elem)
		}
		d := p.types[t.Name]
		if slices.ContainsFunc(t.Args, ends) {
			return true
		}
		if d == nil || seen[PartOf+t.Name] {
			return false
		}
		seen[PartOf+t.Name] = true
		return runs(d.Drop) || slices.ContainsFunc(d.Machine, func(v Variant) bool {
			return slices.ContainsFunc(v.Fields, func(f Param) bool { return ends(f.Type) })
		})
	}
	runs = func(name string) bool {
		g := p.Fn(name)
		if g == nil || seen[name] {
			return false
		}
		seen[name] = true
		if ofAny(name) == ofAny(f.Name) || slices.ContainsFunc(g.Calls, runs) {
			return true
		}
		for _, v := range g.Locals {
			if ends(v.Type) {
				return true
			}
		}
		return false
	}
	return ends(t)
}

// InDrop says that f may run when some value is given up.
func (p *Program) InDrop(f *Fn) bool {
	return slices.ContainsFunc(p.Types, func(t *TypeDecl) bool {
		return t.Drop != "" && p.MayRun(&Type{Kind: Named, Name: t.Name}, f)
	})
}

// ofAny gives a name without the types in brackets.
func ofAny(name string) string {
	var out strings.Builder
	deep := 0
	for _, r := range name {
		switch r {
		case '[':
			deep++
		case ']':
			deep--
		default:
			if deep == 0 {
				out.WriteRune(r)
			}
		}
	}
	return out.String()
}
