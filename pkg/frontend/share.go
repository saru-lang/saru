package frontend

import (
	"github.com/saru-lang/saru/pkg/core"
)

// Several owners have one value, each through a Shared of its own. Nobody sees another one
// change it: a Shared whose value changes gets a copy first, unless it is the
// only one. So proofs take a Shared for an impl with one field, and know no more.
//
// An Atomic is a place for one Shared after another. Any coroutine that has it at hand
// may take the one that is there, or put another value there. Nothing is
// known of what comes out but what always holds of its type.

const (
	sharedType = "Shared"
	atomicType = "Atomic"
	creates    = "new"
	gets       = "get"
	sets       = "set"
)

// makers are the types whose values only the compiler can make. Like others they are made
// with new.
var makers = map[string]bool{sharedType: true, atomicType: true, channelType: true}

// maker reads TYPE.new(...) of such a type, of which the parser has e.
func (p *parser) maker(e *core.Expr) *core.Expr {
	out := node(core.Call, e.Pos)
	out.Name, out.Targs = e.Name, e.Targs
	p.given(out)
	switch e.Name {
	case channelType:
		if p.ghost {
			core.Fail(e.Pos, "ghost", "a channel is for code that runs")
		}
		p.src.uses[coroutinesUse] = token{text: coroutinesPath, pos: e.Pos}
		p.src.uses[errorsUse] = token{text: errorsPath, pos: e.Pos}
		out.Kind = core.Channel
	case atomicType:
		p.src.uses[coroutinesUse] = token{text: coroutinesPath, pos: e.Pos}
		out.Args = shares(out.Args)
	}
	return out
}

// shares makes each value one that several can own.
func shares(es []*core.Expr) (out []*core.Expr) {
	for _, e := range es {
		x := node(core.Call, e.Pos, e)
		x.Name = sharedType
		out = append(out, x)
	}
	return out
}

// atomically are the methods of an Atomic.
var atomically = map[string]bool{gets: true, sets: true}

// shared requires that several owners can have a value of type t. What it holds is
// known once all types are.
func (c *checker) shared(pos core.Pos, t *core.Type) {
	c.later(func() {
		switch {
		case c.prog.Views(t) && !c.prog.Generic(t):
			core.Fail(pos, "shared", "a %s looks into memory that somebody else owns, so it cannot be in a Shared; give it a value of its own", t)
		case c.prog.Ends(t):
			core.Fail(pos, "shared", "a %s has an end of a channel, which counts who has it, and a Shared does not tell; hold the end beside it", t)
		}
	})
}

// atomic gives the type that Atomic[T] means.
func (c *checker) atomic(pos core.Pos, t *core.Type, machine bool) *core.Type {
	if len(t.Args) != 1 {
		core.Fail(pos, "type", "%s takes one type, that of the values it has", atomicType)
	}
	return c.atomicOf(pos, c.resolve(pos, t.Args[0], machine), machine)
}

// atomicOf gives the type of a place for values of type t.
func (c *checker) atomicOf(pos core.Pos, t *core.Type, machine bool) *core.Type {
	noCoroutines(pos, []*core.Type{t})
	out := &core.Type{Kind: core.Atomic, Elem: t}
	if machine {
		c.shared(pos, out.Elem)
		c.later(func() {
			if c.leadsBack(out.Elem, out, map[string]bool{}) {
				core.Fail(pos, "shared", "a %s has an %s in it, so it could hold itself and never go away", out.Elem, out)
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

// publishes checks Atomic.new(x), which makes a place. The value is in a Shared already.
func (c *checker) publishes(e *core.Expr, want *core.Type) {
	arity(e, 1)
	var first *core.Type
	switch {
	case len(e.Targs) > 0:
		first = c.library(e.Pos, sharedType, c.targs(e, true)...)
	case want != nil && want.Kind == core.Atomic:
		first = c.library(e.Pos, sharedType, want.Elem)
	}
	e.Args[0] = c.value(e.Args[0], first)
	t := e.Args[0].Type
	e.Kind = core.Publish
	e.Type = c.atomicOf(e.Pos, t.Args[0], true)
}

// publish checks a call of a method of an Atomic.
func (c *checker) publish(e *core.Expr) {
	r := e.Args[0]
	t := r.Type
	if !atomically[e.Name] {
		notOfAtomic(e, t)
	}
	e.Kind = core.Builtin
	c.fnc.Varies = true
	e.Args[0] = &core.Expr{Kind: core.Borrow, Pos: r.Pos, Type: t, Args: []*core.Expr{r}}
	shared := c.library(e.Pos, sharedType, t.Elem)
	if e.Name == gets {
		arity(e, 1)
		e.Type = shared
	} else {
		arity(e, 2)
		e.Args[1] = c.value(shares(e.Args[1:])[0], shared)
		e.Type = nothing
	}
	c.alive(r)
}

func notOfAtomic(e *core.Expr, t *core.Type) {
	core.Fail(e.Pos, "unknown-name", "an %s has no method %s; it has %s, which gives the Shared that is there, and %s, which puts another value there", t, e.Name, gets, sets)
}

// parted takes note that a change reaches into what a Shared has, and requires
// that this can be copied.
func (c *checker) parted(at *core.Expr) {
	if in := at.Args[0].Type; at.Kind == core.Field && in.Kind == core.Named && c.prog.Type(in.Name).Shared {
		c.single(at.Pos, at.Type, "changed in a Shared, which copies it")
		c.needsClone(at.Pos, at.Type, "changed in a Shared, which copies it")
		at.Apart = true
	}
}
