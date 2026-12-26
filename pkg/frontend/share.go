package frontend

import (
	"github.com/saru-lang/saru/pkg/core"
)

// Several owners have one value through shares of it. Nobody sees another one
// change it: a share whose value changes gets a copy first, unless it is the
// only one. So proofs take a share for an impl with one field, and know no more.
//
// A Latest is a place for one share after another. Any coroutine that has it at hand
// may take a share of what is there now, or put another one there. Nothing is
// known of what comes out but what always holds of its type.

const (
	shareType  = "Share"
	latestType = "Latest"
	takesNow   = "now"
	sets       = "set"
)

// newest are the methods of a Latest.
var newest = map[string]bool{takesNow: true, sets: true}

// shared requires that several owners can have a value of type t. What it holds is
// known once all types are.
func (c *checker) shared(pos core.Pos, t *core.Type) {
	c.later(func() {
		switch {
		case c.prog.Views(t) && !c.prog.Generic(t):
			core.Fail(pos, "share", "a %s looks into memory that somebody else owns, so it cannot be shared; share a value of its own", t)
		case c.prog.Ends(t):
			core.Fail(pos, "share", "a %s has an end of a channel, which counts who has it, and a share does not tell; hold the end beside the share", t)
		}
	})
}

// latest gives the type that Latest[T] means.
func (c *checker) latest(pos core.Pos, t *core.Type, machine bool) *core.Type {
	if len(t.Args) != 1 {
		core.Fail(pos, "type", "%s takes one type, that of the values it has", latestType)
	}
	return c.latestOf(pos, c.resolve(pos, t.Args[0], machine), machine)
}

// latestOf gives the type of a place for values of type t.
func (c *checker) latestOf(pos core.Pos, t *core.Type, machine bool) *core.Type {
	noCoroutines(pos, []*core.Type{t})
	out := &core.Type{Kind: core.Latest, Elem: t}
	if machine {
		c.shared(pos, out.Elem)
		c.later(func() {
			if c.leadsBack(out.Elem, out, map[string]bool{}) {
				core.Fail(pos, "share", "a %s has a %s in it, so it could hold itself and never go away", out.Elem, out)
			}
		})
	}
	return out
}

// leadsBack says whether a value of type t may hold a place of type to, also
// behind other places.
func (c *checker) leadsBack(t, to *core.Type, seen map[string]bool) bool {
	switch {
	case core.Same(t, to):
		return true
	case t.Elem != nil:
		return c.leadsBack(t.Elem, to, seen)
	case t.Kind != core.Named || seen[t.Name]:
		return false
	}
	seen[t.Name] = true
	for _, v := range c.prog.Type(t.Name).Machine {
		for _, f := range v.Fields {
			if !f.Ghost && c.leadsBack(f.Type, to, seen) {
				return true
			}
		}
	}
	return false
}

// publishes checks Latest(share), which makes a place.
func (c *checker) publishes(e *core.Expr, want *core.Type) {
	arity(e, 1)
	var first *core.Type
	switch {
	case len(e.Targs) > 0:
		first = c.library(e.Pos, shareType, c.targs(e, true)...)
	case want != nil && want.Kind == core.Latest:
		first = c.library(e.Pos, shareType, want.Elem)
	}
	e.Args[0] = c.value(e.Args[0], first)
	t := e.Args[0].Type
	if t.Kind != core.Named || !c.prog.Type(t.Name).Shared {
		core.Fail(e.Pos, "type", "%s takes a %s, as in %s(%s(x)), found %s", latestType, shareType, latestType, shareType, t)
	}
	e.Kind = core.Publish
	e.Type = c.latestOf(e.Pos, t.Args[0], true)
}

// publish checks a call of a method of a Latest.
func (c *checker) publish(e *core.Expr) {
	r := e.Args[0]
	t := r.Type
	if !newest[e.Name] {
		notOfLatest(e, t)
	}
	e.Kind = core.Builtin
	c.fnc.Varies = true
	e.Args[0] = &core.Expr{Kind: core.Borrow, Pos: r.Pos, Type: t, Args: []*core.Expr{r}}
	share := c.library(e.Pos, shareType, t.Elem)
	if e.Name == takesNow {
		arity(e, 1)
		e.Type = share
	} else {
		arity(e, 2)
		e.Args[1] = c.value(e.Args[1], share)
		e.Type = nothing
	}
	c.alive(r)
}

func notOfLatest(e *core.Expr, t *core.Type) {
	core.Fail(e.Pos, "unknown-name", "a %s has no method %s; it has %s, which gives the share that is there, and %s, which puts another one there", t, e.Name, takesNow, sets)
}

// parted takes note that a change reaches into what a share has, and requires
// that this can be copied.
func (c *checker) parted(at *core.Expr) {
	if in := at.Args[0].Type; at.Kind == core.Field && in.Kind == core.Named && c.prog.Type(in.Name).Shared {
		c.single(at.Pos, at.Type, "changed through a share, which copies it")
		at.Apart = true
	}
}
