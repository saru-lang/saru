package frontend

import (
	"fmt"
	"maps"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// over reads "for x in xs", "for i, x in xs" and "for i, k, v in xs". What xs is, a
// list, a Map, a Set or the end of a channel, is known when it is checked.
func (p *parser) over(s *core.Stmt, of int, names ...token) []*core.Stmt {
	s.Kind, s.Expr = core.For, p.expr()
	a := &core.Arm{Pos: names[0].pos}
	for _, n := range names {
		if n.text != unwanted && slices.Contains(a.Binds, n.text) {
			core.Fail(n.pos, "duplicate", "%s is already in scope", n.text)
		}
		a.Binds = append(a.Binds, n.text)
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
	table := c.goesOverAll(of)
	if table != mapType && table != sortedType {
		noTable(s.Arms[0])
	}
	if s.Move {
		b := c.scope[s.Expr.Name]
		switch {
		case !of.IsSeq():
			core.Fail(s.Expr.Pos, "type", "for … in move takes the elements out of a List that is one's own, and this is %s", t)
		case t.Kind != core.Vec, s.Expr.Kind == core.Var && b != nil && b.typ.Kind != core.Vec:
			core.Fail(s.Expr.Pos, "moved", "this list is only lent here, so a loop cannot take its elements; leave out move to look at them")
		}
	}
	switch {
	case s.Move:
		c.takesAll(s)
	case table != "":
		c.overTable(s, table)
	case of.IsSeq():
		c.overList(s, of)
	case isString(of):
		c.overString(s)
	case of.Kind == core.Receiver, of.Kind == core.Named && c.made[of.Name].of != nil && c.methodOf(c.made[of.Name].of, receives) != nil:
		c.overChannel(s)
	default:
		core.Fail(s.Expr.Pos, "type", "for goes over range(...), a list, a Map, a Set, a Deque, a string or what a Receiver gives, and this is %s", t)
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
	loop := *s
	*s = core.Stmt{Kind: core.Block, Pos: s.Pos}
	c.places(&loop, i, end)
	word := kind(core.I64)
	out = append(out, over, indexed(let(i, true, word, number(pos, 0))), let(end, false, word, node(core.Len, pos, v(list))), &loop)
	s.Then = out
	c.stmt(s)
}

// takesAll makes a loop that owns the elements of a list. Each round takes one, and
// however the loop ends, what is left is freed as the list that it is.
func (c *checker) takesAll(s *core.Stmt) {
	c.taken[listed]++
	n := fmt.Sprint(c.taken[listed])
	pos, x := s.Expr.Pos, s.Arms[0]
	list, i, end := listed+n, ".at"+n, ".end"+n
	if len(x.Binds) == 2 && x.Binds[0] != unwanted {
		i = x.Binds[0]
	}
	item := x.Binds[len(x.Binds)-1]
	if item == unwanted {
		item = ".item" + n
	}
	of := func(name string, args ...*core.Expr) *core.Expr {
		e := node(core.Method, pos, append([]*core.Expr{variableAt(pos, list)}, args...)...)
		e.Name = name
		return e
	}
	let := func(name string, mut bool, t *core.Type, e *core.Expr) *core.Stmt {
		return &core.Stmt{Kind: core.Let, Pos: x.Pos, Name: name, Mut: mut, Type: t, Expr: e}
	}
	word, from, loop := kind(core.I64), s.Expr, *s
	loop.Move = false
	loop.Then = append([]*core.Stmt{let(item, false, nil, of(core.Taken, variableAt(pos, i)))}, s.Then...)
	*s = core.Stmt{Kind: core.Block, Pos: s.Pos}
	c.places(&loop, i, end)
	s.Then = []*core.Stmt{
		let(list, true, nil, from), {Kind: core.Do, Pos: pos, Expr: of(core.Turned)},
		indexed(let(i, true, word, number(pos, 0))), let(end, false, word, node(core.Len, pos, variableAt(pos, list))), &loop,
	}
	c.stmt(s)
}

// indexed says of a Let that a for loop goes on with what it declares.
func indexed(s *core.Stmt) *core.Stmt {
	s.Index = true
	return s
}

// places makes s, a loop over what has places, a while in which the variable i goes
// from 0 up to end.
func (c *checker) places(s *core.Stmt, i, end string) {
	pos, at := s.Expr.Pos, s.Arms[0].Pos
	v := func(name string) *core.Expr { return variableAt(pos, name) }
	s.Then = stepped(s.Then, func() *core.Stmt {
		return &core.Stmt{Kind: core.Assign, Counts: true, Pos: at, Place: v(i), Expr: node(core.Add, at, v(i), number(at, 1))}
	})
	s.Kind, s.Arms = core.While, nil
	s.Expr = node(core.Lt, pos, v(i), v(end))
	s.Invariants = append([]*core.Expr{
		node(core.Le, pos, number(pos, 0), v(i)), node(core.Le, pos, v(i), v(end)),
	}, s.Invariants...)
	s.Decreases = []*core.Expr{node(core.Sub, pos, v(end), v(i))}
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
	case core.Coroutine, core.Sender, core.Receiver, core.Atomic:
		core.Fail(e.Pos, "type", "a loop cannot look at each %s; go over the indexes with range", t)
	}
	return behind(e)
}

// each names the element at hand of what goes over a list, or the number of
// what goes over a range, while run checks what is done with it.
func (c *checker) each(e *core.Expr, t *core.Type, owned bool, run func()) {
	outer := c.scope
	c.scope = maps.Clone(outer)
	delete(c.scope, e.Name)
	name := e.Name
	c.declare(e.Pos, name, &binding{typ: t})
	e.Name = c.scope[name].id
	before := maps.Clone(c.live)
	c.steadyFor(e.Pos, e.Name, run)
	if owned {
		maps.DeleteFunc(before, func(n string, _ bool) bool { return strings.Split(n, partOfIt)[0] == e.Name })
		maps.DeleteFunc(c.live, func(n string, _ bool) bool { return strings.Split(n, partOfIt)[0] == e.Name })
	}
	if !maps.Equal(c.live, before) {
		core.Fail(e.Pos, "moved", "this runs for each element, so it cannot move a value")
	}
	c.scope = outer
}

// wantedOf gives the type that is wanted of what all, any or in goes over. A text that is written
// out is its bytes there, in code as in a promise.
func (c *checker) wantedOf(kind core.Kind, over *core.Expr, machine bool) *core.Type {
	if kind != core.All && kind != core.Any {
		return nil
	}
	t := c.listedText(over, nil, machine)
	if t == ownBytes && !joins(over) {
		return peekText // it lies in the program, so nothing is copied
	}
	return t
}

// OfAllNumbers begins what is wrong with code that has all(p(n) for n in int).
const OfAllNumbers = "this speaks of all numbers there are"

// goesOver checks all, any or a list made with for in code that runs. Code
// computes what a promise means that says the same, so nothing is left to prove
// but that each step can be taken.
//
// If its elements are taken, each belongs to what is done with it.
func (c *checker) goesOver(e *core.Expr, want *core.Type, taken bool) *core.Expr {
	bodies := 1
	if e.Kind == core.Each && e.Index == core.Filtered {
		bodies = 2
	}
	n := len(e.Args) - bodies
	if n == 0 {
		core.Fail(e.Pos, "ghost", "%s, so it belongs in promises and proofs, not in code that runs", OfAllNumbers)
	}
	var meant *core.Type // the type of an element, where nothing else tells it
	if e.Kind == core.Each && want != nil && want.IsSeq() && isEmpty(e.Args[len(e.Args)-1]) {
		meant = want.Elem.Logic()
	}
	means := c.wholeMeans(e, n, bodies, meant)
	of := word64
	if n == 1 {
		if a := e.Args[0]; a.Kind == core.ListOf {
			e.Args[0] = c.value(a, nil)
			e.Args[0] = c.look(e.Args[0])
		} else if t := c.wantedOf(e.Kind, a, true); t != nil {
			e.Args[0] = c.lookAs(a, t)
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
		if taken {
			of = e.Args[0].Type.Elem
		}
	} else {
		e.Args[0], e.Args[1] = c.value(e.Args[0], word64), c.value(e.Args[1], word64)
	}
	last := len(e.Args) - 1
	c.each(e, of, taken, func() {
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
		var known []*fact
		if bodies == 2 {
			known = factsOf(e.Args[last-1], true)
		}
		c.knowing(known, func() {
			if elem != nil && elem.IsView() {
				e.Args[last] = c.viewOfEach(e, e.Args[last], elem)
			} else {
				e.Args[last] = c.value(e.Args[last], elem)
			}
		})
		if elem == nil || !elem.IsInt() { // a number has room in a wider one as it is
			elem = e.Args[last].Type
		}
		e.Type = &core.Type{Kind: core.Vec, Elem: elem}
	})
	if e.Kind == core.Each {
		if (want == nil || !want.IsSeq()) && c.prog.Views(e.Args[last].Type) {
			c.holdsViews(e)
		}
		if of, t := e.Args[last].Type, means[len(means)-1].Type; !core.Same(c.stands(of), t) && !core.Same(of.Logic(), t) {
			core.Fail(e.Pos, "type", "code gives %s for each element, and promises that say the same would give %s", of, t)
		}
	}
	e.Means = means
	return e
}

// isEmpty says that a list has nothing in it that tells the type of its elements.
func isEmpty(e *core.Expr) bool {
	switch e.Kind {
	case core.ListOf:
		return !slices.ContainsFunc(e.Args, func(a *core.Expr) bool { return !isEmpty(a) })
	case core.Each:
		return isEmpty(e.Args[len(e.Args)-1])
	}
	return false
}

// wholeMeans says of e what a promise would mean by it, and then what it goes over, the name
// of one element and what is done with that. A promise goes over the list of what the
// elements stand for, so this does as well, unless what is done takes more than that says,
// such as a method of the type that code stores.
func (c *checker) wholeMeans(e *core.Expr, lists, bodies int, elem *core.Type) (out []*core.Expr) {
	logic := duplicate(e)
	var whole *core.Type
	if elem != nil {
		whole = &core.Type{Kind: core.List, Elem: elem}
	}
	if lists != 1 {
		c.within(e.Name, integer, func(id string) { out = c.eachMeans(logic, id, bodies, elem) })
		return append([]*core.Expr{c.ghost(logic, whole)}, out...)
	}
	of := duplicate(e.Args[0]) // names in it are looked up as those of a promise
	list := c.ghost(of, c.wantedOf(e.Kind, of, false))
	if !list.Type.IsSeq() {
		notListed(list)
	}
	over := func(list, named *core.Expr) []*core.Expr {
		of := duplicate(logic)
		of.Args[0] = named
		all := []*core.Expr{c.ghost(of, whole), list}
		c.within(e.Name, list.Type.Elem, func(id string) { all = append(all, c.eachMeans(logic, id, bodies, elem)...) })
		return all
	}
	if stands := c.abstract(list); stands != list {
		const all = ".all"
		meant := func() {
			c.within(all, stands.Type, func(id string) {
				out = over(stands, variableAt(e.Pos, all))
				out[0] = replaced(out[0], map[string]*core.Expr{id: stands})
			})
		}
		says := func() (bad *core.Diagnostic) {
			defer core.Catch(&bad)
			c.shadow(meant)
			return nil
		}
		if says() == nil {
			meant() // so that no name in it is given again
			return out
		}
	}
	return over(list, logic.Args[0])
}

// takesInto makes a list from elements that it takes out of another one. The program does so
// with a loop, and to proofs it is the list that looking at each would give.
func (c *checker) takesInto(e *core.Expr, want *core.Type) *core.Expr {
	pos := e.Pos
	if k := e.Args[0].Kind; k != core.Var && k != core.Field && k != core.Index {
		// Both ways to see it speak of one list. The name is new, since what was checked is not looked at again.
		e.Args[0] = variableAt(pos, c.hoist(c.value(e.Args[0], nil)).Name)
	}
	says := duplicate(e)
	says.Move = false
	live, declared := maps.Clone(c.live), c.declared[:len(c.declared):len(c.declared)]
	says = c.goesOver(says, want, true)
	c.live, c.declared = live, declared // what the loop below moves is still there
	c.taken[madeAnew]++
	name := fmt.Sprint(madeAnew, c.taken[madeAnew])
	c.declare(pos, name, &binding{typ: says.Type, mut: true})
	id := c.scope[name].id
	push := node(core.Method, pos, variableAt(pos, name), e.Args[len(e.Args)-1])
	push.Name = "push"
	loop := &core.Stmt{Kind: core.For, Pos: pos, Move: true, Expr: e.Args[0], Arms: []*core.Arm{{Pos: pos, Binds: []string{e.Name}}}, Then: []*core.Stmt{{Kind: core.Do, Pos: pos, Expr: push}}}
	if e.Filters() {
		loop.Then = []*core.Stmt{{Kind: core.If, Pos: pos, Expr: e.Args[1], Then: loop.Then}}
	}
	held := c.hoisted
	c.hoisted = nil
	c.stmt(loop)
	c.hoisted = append(held, &core.Stmt{Kind: core.Let, Pos: pos, Name: id, Type: says.Type, Expr: says, Runs: append(append([]*core.Stmt{
		{Kind: core.Let, Pos: pos, Mut: true, Name: id, Type: says.Type, Expr: &core.Expr{Kind: core.ListOf, Pos: pos, Type: says.Type}},
	}, c.hoisted...), loop)})
	c.scope[name].mut = false
	out := &core.Expr{Kind: core.Var, Pos: pos, Name: id, Type: says.Type}
	c.moves(out)
	return out
}

// roundByRound makes a list where what is done with an element needs a value ahead of it, as a text
// with values does, so that no one expression makes the element. The program does it with the loop
// that somebody would write by hand, whose invariant says what the list has so far:
//
//	mut names: List[string] = []
//	for i in range(n):
//	    invariant names == [f"k{j}" for j in range(i)]
//	    names.push(f"k{i}")
//
// It gives nil where one expression does.
func (c *checker) roundByRound(e *core.Expr, want *core.Type) *core.Expr {
	if e.Kind != core.Each {
		return nil
	}
	n := len(e.Args) - 1
	if e.Filters() {
		n--
	}
	over, does := e.Args[:n:n], e.Args[n:]
	if !slices.ContainsFunc(does, mayMake) {
		return nil
	}
	attempt := func(run func()) (bad *core.Diagnostic) {
		defer core.Catch(&bad)
		c.shadow(run)
		return nil
	}
	if bad := attempt(func() { c.goesOver(duplicate(e), want, false) }); bad == nil || bad.Code != "nested-call" {
		return nil
	}
	pos, of := e.Pos, want
	if of == nil || of.Kind != core.Vec {
		if attempt(func() {
			t := word64
			if len(over) == 1 {
				t = c.look(duplicate(over[0])).Type.Elem
			}
			c.declare(pos, e.Name, &binding{typ: t})
			of = &core.Type{Kind: core.Vec, Elem: c.owning(pos, c.value(duplicate(does[len(does)-1]), nil).Type)}
		}) != nil {
			return nil
		}
	}
	c.taken[madeAnew]++
	name := fmt.Sprint(madeAnew, c.taken[madeAnew])
	c.declare(pos, name, &binding{typ: of, mut: true})
	id := c.scope[name].id
	push := node(core.Method, pos, variableAt(pos, name), does[len(does)-1])
	push.Name = "push"
	steps := []*core.Stmt{{Kind: core.Do, Pos: pos, Expr: push}}
	if e.Filters() {
		steps = []*core.Stmt{{Kind: core.If, Pos: pos, Expr: does[0], Then: steps}}
	}
	// soFar says that the list is what the same would make of a part.
	soFar := func(part ...*core.Expr) *core.Expr {
		same := duplicate(e)
		same.Name += "'"
		same.Args = append(part, same.Args[n:]...)
		for _, a := range same.Args[len(part):] {
			renamed(a, e.Name, same.Name)
		}
		return node(core.Eq, pos, variableAt(pos, name), same)
	}
	held := append(c.hoisted, &core.Stmt{Kind: core.Let, Pos: pos, Mut: true, Name: id, Type: of, Expr: &core.Expr{Kind: core.ListOf, Pos: pos, Type: of}})
	c.hoisted = nil
	var loop *core.Stmt
	if at := ".at" + name; len(over) == 2 {
		loop = overNumbers(e, name, steps, soFar)
	} else {
		list := over[0]
		if k := list.Kind; k != core.Var && k != core.Field && k != core.Index {
			if list = c.lookAs(list, nil); list.Kind != core.Var {
				list = c.hoist(list)
			}
			list = variableAt(pos, list.Name)
		}
		loop = &core.Stmt{Kind: core.For, Pos: pos, Expr: list, Arms: []*core.Arm{{Pos: pos, Binds: []string{at, e.Name}}}, Then: steps,
			Invariants: []*core.Expr{soFar(node(core.SliceOf, pos, duplicate(list), number(pos, 0), variableAt(pos, at)))}}
	}
	c.stmt(loop)
	c.hoisted = append(append(held, c.hoisted...), loop)
	c.scope[name].mut = false
	out := &core.Expr{Kind: core.Var, Pos: pos, Name: id, Type: of}
	c.moves(out)
	return out
}

// mayMake says that e has a part that may make a value of its own.
func mayMake(e *core.Expr) (found bool) {
	visit(e, func(x *core.Expr) {
		found = found || x.Kind == core.Format || x.Kind == core.Method || x.Kind == core.Call || x.Kind == core.ListOf || x.Kind == core.Each
	})
	return found
}

// overNumbers gives the loop of roundByRound for a list e over a range, as counted makes it.
func overNumbers(e *core.Expr, name string, steps []*core.Stmt, soFar func(...*core.Expr) *core.Expr) *core.Stmt {
	pos, from, end := e.Pos, ".from"+name, ".end"+name
	v := func(name string) *core.Expr { return variableAt(pos, name) }
	let := func(name string, e *core.Expr) *core.Stmt {
		return &core.Stmt{Kind: core.Let, Pos: pos, Name: name, Type: kind(core.I64), Expr: e}
	}
	count := indexed(let(e.Name, v(from)))
	count.Mut = true
	step := &core.Stmt{Kind: core.Assign, Counts: true, Pos: pos, Place: v(e.Name), Expr: node(core.Add, pos, v(e.Name), number(pos, 1))}
	loop := &core.Stmt{Kind: core.While, Pos: pos, Expr: node(core.Lt, pos, v(e.Name), v(end)), Then: append(steps, step),
		Invariants: []*core.Expr{
			node(core.Le, pos, v(from), v(e.Name)),
			node(core.Or, pos, node(core.Le, pos, v(e.Name), v(end)), node(core.Eq, pos, v(e.Name), v(from))),
			soFar(v(from), v(e.Name)),
		},
		Decreases: []*core.Expr{node(core.Sub, pos, v(end), v(e.Name))}}
	return &core.Stmt{Kind: core.Block, Pos: pos, Then: []*core.Stmt{let(from, e.Args[0]), let(end, e.Args[1]), count, loop}}
}

// madeAnew begins the name of a list that is made in this way.
const madeAnew = ".new"

// eachMeans says what is done with one element, as a promise would.
func (c *checker) eachMeans(e *core.Expr, id string, bodies int, elem *core.Type) (out []*core.Expr) {
	name := node(core.Var, e.Pos)
	name.Name = id
	out = append(out, name)
	var known []*fact
	for i, a := range e.Args[len(e.Args)-bodies:] {
		want := boolean
		if e.Kind == core.Each && i == bodies-1 {
			want = elem
		}
		c.knowing(known, func() { out = append(out, c.ghost(duplicate(a), want)) })
		known = factsOf(out[len(out)-1], true)
	}
	return out
}
