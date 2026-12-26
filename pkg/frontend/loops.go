package frontend

import (
	"fmt"
	"maps"

	"github.com/saru-lang/saru/pkg/core"
)

// over reads "for x in xs" and "for i, x in xs". What xs is, a list or the end
// of a channel, is known when it is checked.
func (p *parser) over(s *core.Stmt, of int, names ...token) []*core.Stmt {
	s.Kind, s.Expr = core.For, p.expr()
	a := &core.Arm{Pos: names[0].pos}
	for _, n := range names {
		a.Binds = append(a.Binds, n.text)
	}
	if len(names) == 2 && names[0].text == names[1].text && names[0].text != unwanted {
		core.Fail(names[1].pos, "duplicate", "%s is already in scope", names[1].text)
	}
	p.loop(s, of, names...)
	if s.Decreases != nil {
		core.Fail(s.Pos, "syntax", "this loop ends with the list or the channel, so it takes no decreases line")
	}
	s.Arms = []*core.Arm{a}
	return []*core.Stmt{s}
}

// stepped ends each round of a loop with a step, also where it ends early.
func stepped(b []*core.Stmt, step func() *core.Stmt) []*core.Stmt {
	return append(early(b, step), step())
}

func early(b []*core.Stmt, step func() *core.Stmt) (out []*core.Stmt) {
	for _, s := range b {
		switch s.Kind {
		case core.Continue:
			out = append(out, step())
		case core.If, core.Block:
			s.Then, s.Else = early(s.Then, step), early(s.Else, step)
		case core.Match:
			for _, a := range s.Arms {
				a.Body = early(a.Body, step)
			}
		}
		out = append(out, s)
	}
	return out
}

// loopOver turns a loop over a list or a channel into the while that it stands
// for.
func (c *checker) loopOver(s *core.Stmt) {
	t, bad := c.attempt(duplicate(s.Expr), true)
	if bad != nil {
		panic(bad)
	}
	of := seenAs(t)
	switch {
	case of.IsSeq():
		c.overList(s, of)
	case of.Kind == core.Receiver, of.Kind == core.Named && c.made[of.Name].of != nil && c.methodOf(c.made[of.Name].of, receives) != nil:
		c.overChannel(s)
	default:
		core.Fail(s.Expr.Pos, "type", "for goes over range(...), a list or what a Receiver gives, and this is %s", t)
	}
}

// seenAs gives the type of what a view shows, and any other type as it is.
func seenAs(t *core.Type) *core.Type {
	if t.Kind == core.Lent {
		return t.Elem
	}
	return t
}

// overChannel makes "for x in inbox" a loop that receives until the channel is
// closed and empty.
func (c *checker) overChannel(s *core.Stmt) {
	from, x := s.Expr, s.Arms[0]
	at := from
	for at.Kind == core.Field {
		at = at.Args[0]
	}
	if at.Kind != core.Var {
		core.Fail(from.Pos, "syntax", "the Receiver of a loop needs a name")
	}
	if len(x.Binds) == 2 {
		core.Fail(x.Pos, "syntax", "messages have no index, so write for %s in ...", x.Binds[1])
	}
	next := node(core.Method, from.Pos, from)
	next.Name = receives
	s.Kind, s.Hears, s.Expr, s.Arms = core.While, true, node(core.Truth, s.Pos), nil
	s.Expr.Name = "True"
	s.Then = []*core.Stmt{{Kind: core.Match, Pos: s.Pos, Expr: next, Arms: []*core.Arm{
		{Pos: x.Pos, Name: "Some", Binds: x.Binds, Body: s.Then},
		{Pos: s.Pos, Name: "None", Body: []*core.Stmt{{Kind: core.Break, Pos: s.Pos}}},
	}}}
	c.stmt(s)
}

// listed begins the name of the list that a loop goes over.
const listed = ".list"

// overList makes a loop over a list one over its indexes. It looks at the list
// through a view, so that nothing can change it meanwhile.
func (c *checker) overList(s *core.Stmt, t *core.Type) {
	c.taken[listed]++
	n := fmt.Sprint(c.taken[listed])
	pos, x := s.Expr.Pos, s.Arms[0]
	v := func(name string) *core.Expr {
		e := node(core.Var, pos)
		e.Name = name
		return e
	}
	list, i, end := listed+n, ".at"+n, ".end"+n
	if len(x.Binds) == 2 && x.Binds[0] != unwanted {
		i = x.Binds[0]
	}
	item := x.Binds[len(x.Binds)-1]
	let := func(name string, mut bool, t *core.Type, e *core.Expr) *core.Stmt {
		return &core.Stmt{Kind: core.Let, Pos: x.Pos, Name: name, Mut: mut, Type: t, Expr: e}
	}
	var out []*core.Stmt
	from := s.Expr
	if t.Kind == core.Vec {
		switch from.Kind {
		case core.Var, core.Field, core.Index:
		default: // the list has no owner yet
			out = append(out, let(".made"+n, false, nil, from))
			from = v(".made" + n)
		}
	}
	over := let(list, false, nil, from)
	over.Shows = true
	if item != unwanted {
		show := let(item, false, nil, node(core.Index, pos, v(list), v(i)))
		show.Shows = true
		s.Then = append([]*core.Stmt{show}, s.Then...)
	}
	s.Then = stepped(s.Then, func() *core.Stmt {
		return &core.Stmt{Kind: core.Assign, Pos: x.Pos, Place: v(i), Expr: node(core.Add, x.Pos, v(i), number(x.Pos, 1))}
	})
	loop := *s
	*s = core.Stmt{Kind: core.Block, Pos: s.Pos}
	loop.Kind, loop.Arms = core.While, nil
	loop.Expr = node(core.Lt, pos, v(i), v(end))
	loop.Invariants = append([]*core.Expr{
		node(core.Le, pos, number(pos, 0), v(i)), node(core.Le, pos, v(i), v(end)),
	}, loop.Invariants...)
	loop.Decreases = []*core.Expr{node(core.Sub, pos, v(end), v(i))}
	word := kind(core.I64)
	out = append(out, over, let(i, true, word, number(pos, 0)), let(end, false, word, node(core.Len, pos, v(list))), &loop)
	s.Then = out
	c.stmt(s)
}

// shows gives an element of a list if it is a number or a truth, and otherwise
// a view of it. A list as a whole is viewed as well.
func (c *checker) shows(e *core.Expr) *core.Expr {
	e = c.spot(e)
	t := behind(e).Type
	switch t.Kind {
	case core.Vec:
		return c.fit(behind(e), &core.Type{Kind: core.Slice, Elem: t.Elem})
	case core.Named:
		if e.Type.Kind == core.Lent {
			return e
		}
		return c.fit(e, &core.Type{Kind: core.Lent, Elem: t})
	case core.Coroutine, core.Sender, core.Receiver, core.Latest:
		core.Fail(e.Pos, "type", "a loop cannot look at each %s; go over the indexes with range", t)
	}
	return behind(e)
}

// each names the element at hand of what goes over a list, or the number of
// what goes over a range, while run checks what is done with it.
func (c *checker) each(e *core.Expr, t *core.Type, run func()) {
	outer := c.scope
	c.scope = maps.Clone(outer)
	delete(c.scope, e.Name)
	name := e.Name
	c.declare(e.Pos, name, &binding{typ: t})
	e.Name = c.scope[name].id
	before := len(c.live)
	c.steady(e.Pos, run)
	if len(c.live) != before {
		core.Fail(e.Pos, "moved", "this runs for each element, so it cannot move a value")
	}
	c.scope = outer
}

// goesOver checks all, any or a list made with for in code that runs. Code
// computes what a promise means that says the same, so nothing is left to prove
// but that each step can be taken.
func (c *checker) goesOver(e *core.Expr, want *core.Type) *core.Expr {
	bodies := 1
	if e.Kind == core.Each && e.Index == core.Filtered {
		bodies = 2
	}
	n := len(e.Args) - bodies
	if n == 0 {
		core.Fail(e.Pos, "ghost", "this speaks of all numbers there are, so it belongs in promises and proofs, not in code that runs")
	}
	logic := duplicate(e)
	var means []*core.Expr
	c.copies = true
	if n == 1 {
		list := c.ghost(duplicate(e.Args[0]), nil)
		if !list.Type.IsSeq() {
			core.Fail(list.Pos, "type", "expected a list, found %s", list.Type)
		}
		means = append(means, list)
		c.within(e.Name, list.Type.Elem, func(id string) { means = append(means, c.eachMeans(logic, id, bodies)...) })
	} else {
		c.within(e.Name, integer, func(id string) { means = append(means, c.eachMeans(logic, id, bodies)...) })
	}
	whole := c.ghost(logic, nil)
	c.copies = false
	of := word64
	if n == 1 {
		if a := e.Args[0]; a.Kind == core.ListOf {
			e.Args[0] = c.value(a, nil)
			e.Args[0] = c.look(e.Args[0])
		} else {
			e.Args[0] = c.look(a)
		}
		if t := e.Args[0].Type; !t.IsSeq() {
			core.Fail(e.Args[0].Pos, "type", "code goes over a list, and this is %s, which stands for one", seenAs(t))
		}
		switch t := e.Args[0].Type.Elem; t.Kind {
		case core.Vec:
			of = &core.Type{Kind: core.Slice, Elem: t.Elem}
		case core.Named:
			of = &core.Type{Kind: core.Lent, Elem: t}
		default:
			of = t
		}
	} else {
		e.Args[0], e.Args[1] = c.value(e.Args[0], word64), c.value(e.Args[1], word64)
	}
	last := len(e.Args) - 1
	c.each(e, of, func() {
		if e.Kind != core.Each {
			e.Args[last] = c.value(e.Args[last], boolean)
			e.Type = boolean
			return
		}
		if bodies == 2 {
			e.Args[last-1] = c.value(e.Args[last-1], boolean)
		}
		var elem *core.Type
		if want != nil && want.IsSeq() {
			elem = want.Elem
		}
		e.Args[last] = c.value(e.Args[last], elem)
		e.Type = &core.Type{Kind: core.Vec, Elem: e.Args[last].Type}
	})
	if e.Kind == core.Each {
		if t := e.Args[last].Type; c.prog.Views(t) {
			core.Fail(e.Args[last].Pos, "type", "the new list would hold views; write a copy of each, as in [x.clone() for x in xs]")
		}
		if t := means[len(means)-1].Type; !core.Same(e.Args[last].Type.Logic(), t) {
			core.Fail(e.Pos, "type", "code makes such a list with a loop, because promises speak of %s by what it stands for", t)
		}
	}
	e.Means = append([]*core.Expr{whole}, means...)
	return e
}

// eachMeans says what is done with one element, as a promise would.
func (c *checker) eachMeans(e *core.Expr, id string, bodies int) (out []*core.Expr) {
	name := node(core.Var, e.Pos)
	name.Name = id
	out = append(out, name)
	for i, a := range e.Args[len(e.Args)-bodies:] {
		want := boolean
		if e.Kind == core.Each && i == bodies-1 {
			want = nil
		}
		out = append(out, c.ghost(duplicate(a), want))
	}
	return out
}

// joins refuses + between lists, which would make a new one at each step.
func (c *checker) joins(e *core.Expr) {
	if k := e.Args[0].Kind; k == core.Num || k == core.Real {
		return
	}
	if t := c.guess(e.Args[0], true); t != nil && seenAs(t).IsSeq() {
		core.Fail(e.Pos, "type", "+ joins lists in promises and proofs; code writes xs.append(ys), or f\"{a}{b}\" for texts")
	}
}
