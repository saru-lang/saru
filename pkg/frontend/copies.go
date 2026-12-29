package frontend

import (
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// A promise says what a value is, and nobody has it twice there or not at all. Where the body of a
// promise runs as code, this takes a copy wherever a value would have to be given away that the
// function does not own, or needs again. An impl can do with fewer.

// inCopies checks the body of a function that is one of a promise.
func (c *checker) inCopies(body []*core.Stmt, check func()) {
	was, read := c.copies, c.read
	defer func() { c.copies, c.read = was, read }()
	c.copies, c.read = true, map[string]int{}
	countReads(body, c.read)
	check()
}

// asWritten checks any other body, whose copies are written there.
func (c *checker) asWritten(check func()) {
	was := c.copies
	defer func() { c.copies = was }()
	c.copies = false
	check()
}

// countReads counts how often a body reads each variable. What runs for each element counts twice.
func countReads(body []*core.Stmt, read map[string]int) {
	var in func(e *core.Expr, times int)
	var block func(body []*core.Stmt, times int)
	arms := func(as []*core.Arm, times int) {
		for _, a := range as {
			in(a.Result, times)
			in(a.Guard, times)
			block(a.Body, times)
		}
	}
	in = func(e *core.Expr, times int) {
		if e == nil {
			return
		}
		if e.Kind == core.Var {
			read[e.Name] += times
		}
		if e.Kind == core.Each || e.Kind == core.All || e.Kind == core.Any || e.Kind == core.Lambda {
			times = 2
		}
		for _, a := range e.Args {
			in(a, times)
		}
		arms(e.Arms, times)
	}
	block = func(body []*core.Stmt, times int) {
		for _, s := range body {
			in(s.Expr, times)
			in(s.Place, times)
			arms(s.Arms, times)
			block(s.Then, times)
			block(s.Else, times)
		}
	}
	block(body, 1)
}

// takesCopy puts a copy in the place of a value that would have to move, and says whether it did.
func (c *checker) takesCopy(e *core.Expr) bool {
	if !c.copies || c.clones(e.Type, map[string]bool{}) != nil {
		return false
	}
	if e.Kind == core.Var {
		if b := c.byID(e.Name); b != nil && b.mode == core.Own && !b.bound && !b.frozen && c.read[plain(e.Name)] <= 1 {
			return false
		}
	}
	place := *e
	*e = *c.copyOf(&place)
	return true
}

// copiesAll gives a list of copies for one of views, where the promise speaks of a list of values, or
// nil. A function of the library may give views in code of what it gives in a promise.
func (c *checker) copiesAll(e *core.Expr, want *core.Type) *core.Expr {
	if !c.copies || !e.Type.IsSeq() || !want.IsSeq() || !c.prog.Views(e.Type.Elem) || c.prog.Views(want.Elem) ||
		!core.Same(e.Type.Elem.Logic(), want.Elem.Logic()) || c.clones(want.Elem, map[string]bool{}) != nil {
		return nil
	}
	for e.Kind == core.Borrow {
		e = e.Args[0]
	}
	if e.Kind != core.Var {
		e = c.hoist(e)
	}
	list := variableAt(e.Pos, e.Name)
	if !strings.HasPrefix(e.Name, ".") {
		list.Name = plain(e.Name)
	}
	one := node(core.Method, e.Pos, variableAt(e.Pos, "item"))
	one.Name = "clone"
	each := node(core.Each, e.Pos, list, one)
	each.Name = "item"
	all := c.value(each, &core.Type{Kind: core.Vec, Elem: want.Elem})
	all = c.hoist(all)
	same := node(core.Eq, e.Pos, duplicate(all), duplicate(e))
	for _, a := range same.Args {
		a.Type = nil
	}
	c.hoisted = append(c.hoisted, &core.Stmt{Kind: core.Assert, Ghost: true, Pos: e.Pos, Expr: c.ghost(same, boolean)})
	if want.Kind == core.Vec {
		c.moves(all)
		return all
	}
	return c.fit(all, want)
}

// copyOf is what e.clone() is for a value that was checked.
func (c *checker) copyOf(e *core.Expr) *core.Expr {
	x := node(core.Builtin, e.Pos, e)
	x.Name = "clone"
	c.builtin(x, false)
	return x
}
