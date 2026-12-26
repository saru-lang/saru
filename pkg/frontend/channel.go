package frontend

import (
	"github.com/saru-lang/saru/pkg/core"
)

// Coroutines talk through channels. The two ends of one are values with an
// owner like any other, and a coroutine that borrows one counts as having it
// too. The one for sending is closed when all that had it gave it up.

const (
	channelWord  = "channel"
	senderType   = "Sender"
	receiverType = "Receiver"
	sends        = "send"
	receives     = "receive"
	closes       = "close"
	twins        = "twin"

	// errorsUse stands for the module that says why a message did not go out.
	errorsUse  = "&errors"
	errorsPath = "std/errors"
)

// talks are the methods that the ends of a channel have.
var talks = map[string]bool{sends: true, receives: true, closes: true, twins: true}

// opens says that "out, inbox = channel[T](n)" comes next.
func (p *parser) opens() bool {
	return p.peek().kind == 'n' && !reserved[p.peek().text] && p.ahead(1).text == "," && p.ahead(1).kind == 's' && p.ahead(2).kind == 'n' && p.ahead(3).text == "="
}

// channel reads the only statement that names two values: the ends of a channel.
func (p *parser) channel() []*core.Stmt {
	if p.ghost {
		core.Fail(p.peek().pos, "ghost", "a channel is for code that runs")
	}
	var names []token
	name := func() {
		n := p.fresh()
		if p.bound(n.text) != nil {
			core.Fail(n.pos, "duplicate", "%s is already in scope", n.text)
		}
		p.know(n, false)
		if n.text == unwanted {
			n.text = p.aside()
		}
		names = append(names, n)
	}
	name()
	p.expect(",")
	name()
	p.expect("=")
	if !p.is(channelWord) {
		core.Fail(p.peek().pos, "syntax", "two names are for the ends of a channel, as in out, inbox = channel[int](16)")
	}
	at := p.next()
	p.src.uses[coroutinesUse] = token{text: coroutinesPath, pos: at.pos}
	p.src.uses[errorsUse] = token{text: errorsPath, pos: at.pos}
	if !p.is("[") {
		core.Fail(at.pos, "syntax", "channel needs the type of its messages, as in channel[int](16)")
	}
	made, other := node(core.Channel, at.pos), node(core.Channel, at.pos, node(core.Var, at.pos))
	p.list("[", "]", func() { made.Targs = append(made.Targs, p.typ()) })
	if made.Args = p.args(); len(made.Args) != 1 || len(made.Targs) != 1 {
		core.Fail(at.pos, "syntax", "channel takes one type and how many messages may wait in it, as in channel[int](16)")
	}
	other.Args[0].Name, other.Index = names[0].text, 1
	return []*core.Stmt{
		{Kind: core.Let, Pos: names[0].pos, Name: names[0].text, Expr: made},
		{Kind: core.Let, Pos: names[1].pos, Name: names[1].text, Expr: other},
	}
}

// heard rewrites "for x in inbox" as a loop that receives until the channel is
// closed and empty.
func (p *parser) heard(s *core.Stmt, of int, x token) []*core.Stmt {
	from := p.expr()
	at := from
	for at.Kind == core.Field {
		at = at.Args[0]
	}
	if at.Kind != core.Var {
		core.Fail(from.Pos, "syntax", "for goes over range(...) or over what a Receiver with a name gives")
	}
	s.Kind, s.Hears, s.Expr = core.While, true, node(core.Truth, s.Pos)
	s.Expr.Name = "True"
	p.loop(s, of, nil, x)
	if s.Decreases != nil {
		core.Fail(s.Pos, "syntax", "this loop ends when the channel is closed, which no decreases line can show")
	}
	next := node(core.Method, from.Pos, from)
	next.Name = receives
	s.Then = []*core.Stmt{{Kind: core.Match, Pos: s.Pos, Expr: next, Arms: []*core.Arm{
		{Pos: x.pos, Name: "Some", Binds: []string{x.text}, Body: s.Then},
		{Pos: s.Pos, Name: "None", Body: []*core.Stmt{{Kind: core.Break, Pos: s.Pos}}},
	}}}
	return []*core.Stmt{s}
}

// end gives the type that Sender[T] or Receiver[T] means.
func (c *checker) end(pos core.Pos, t *core.Type, machine bool) *core.Type {
	if isSpec(pos.File) {
		core.Fail(pos, "channel", "promises say nothing of channels; %s belongs in the code", t.Name)
	}
	if len(t.Args) != 1 {
		core.Fail(pos, "type", "%s takes one type, that of the messages", t.Name)
	}
	out := &core.Type{Kind: core.Sender, Elem: c.resolve(pos, t.Args[0], machine)}
	if t.Name == receiverType {
		out.Kind = core.Receiver
	}
	if machine {
		c.message(pos, out.Elem)
	}
	return out
}

// message requires that values of type t can be sent. What they hold is known
// once all types are.
func (c *checker) message(pos core.Pos, t *core.Type) {
	if t.Coroutines() {
		core.Fail(pos, "channel", "a coroutine cannot be sent, because it never outlives the function that started it")
	}
	c.later(func() {
		if c.prog.Views(t) && !c.prog.Generic(t) {
			core.Fail(pos, "channel", "a %s looks into memory that somebody else owns, so it cannot be sent; send a value of its own", t)
		}
		if c.prog.Receives(t) {
			core.Fail(pos, "channel", "a Receiver cannot be sent, because a channel could then hold its own end and never go away; send a Sender and answer through that")
		}
	})
}

// channel checks what makes a channel or gives its other end.
func (c *checker) channel(e *core.Expr) {
	if e.Index == 1 {
		e.Args[0] = c.place(e.Args[0])
		e.Type = &core.Type{Kind: core.Receiver, Elem: e.Args[0].Type.Elem}
		return
	}
	e.Args[0] = c.value(e.Args[0], word64)
	e.Type = c.end(e.Pos, &core.Type{Kind: core.Named, Name: senderType, Args: e.Targs}, true)
}

// talk checks a call of a method of an end.
func (c *checker) talk(e *core.Expr) {
	r := e.Args[0]
	t := r.Type
	e.Kind = core.Builtin
	if e.Name == closes {
		arity(e, 1)
		if r.Kind != core.Var {
			core.Fail(e.Pos, "channel", "close gives up an end that a variable has; this one is a part of something, and goes with it")
		}
		if b := c.byID(r.Name); b.mode != core.Own || b.bound {
			core.Fail(e.Pos, "channel", "%s is only lent here, and its owner gives it up; write take before the parameter to own it", r.Name)
		}
		r.Move = true
		delete(c.live, r.Name)
		e.Type = nothing
		return
	}
	if e.Name == twins {
		arity(e, 1)
		e.Args[0] = &core.Expr{Kind: core.Borrow, Pos: r.Pos, Type: t, Args: []*core.Expr{r}}
		e.Type = t
		c.alive(r)
		return
	}
	args := 1
	if t.Kind == core.Sender {
		args = 2
	}
	switch {
	case e.Name != map[core.TypeKind]string{core.Sender: sends, core.Receiver: receives}[t.Kind]:
		core.Fail(e.Pos, "unknown-name", "a %s has no method %s; it has %s, twin and close", t, e.Name, map[core.TypeKind]string{core.Sender: sends, core.Receiver: receives}[t.Kind])
	case len(e.Args) != args && len(e.Args) != args+1:
		core.Fail(e.Pos, "type", "%s takes %s", e.Name, map[core.TypeKind]string{core.Sender: "a message, and at most how many milliseconds to wait", core.Receiver: "at most how many milliseconds to wait"}[t.Kind])
	}
	c.fnc.Talks = true
	e.Args[0] = &core.Expr{Kind: core.Borrow, Pos: r.Pos, Type: t, Args: []*core.Expr{r}}
	if t.Kind == core.Sender {
		e.Args[1] = c.value(e.Args[1], t.Elem)
	}
	timed := len(e.Args) > args
	if timed {
		e.Args[args] = c.value(e.Args[args], word64)
	}
	c.alive(r)

	// The arms have what comes back: what went well, that nobody is at the
	// other end, and that the time is over.
	made := &maker{c: c, pos: e.Pos}
	got := &core.Expr{Kind: core.Var, Pos: e.Pos, Name: core.Got, Type: t.Elem}
	var out []*core.Expr
	switch {
	case t.Kind == core.Sender:
		none := &core.Type{Kind: core.Named, Name: core.Nothing}
		made.t = c.library(e.Pos, resultType, none, c.problem())
		out = []*core.Expr{made.of("Ok", &core.Expr{Kind: core.Make, Pos: e.Pos, Type: none, Name: core.Nothing}), made.why("Closed")}
	case timed:
		made.t = c.library(e.Pos, resultType, t.Elem, c.problem())
		out = []*core.Expr{made.of("Ok", got), made.why("Closed")}
	default:
		made.t = c.library(e.Pos, optionType, t.Elem)
		out = []*core.Expr{made.of("Some", got), made.of("None")}
	}
	if timed {
		out = append(out, made.why("TimedOut"))
	}
	e.Type = made.t
	for _, x := range out {
		e.Arms = append(e.Arms, &core.Arm{Pos: e.Pos, Result: x})
	}
}

// maker makes values of a type that the language has, for what comes back from
// another coroutine.
type maker struct {
	c   *checker
	pos core.Pos
	t   *core.Type
}

func (m *maker) of(name string, fields ...*core.Expr) *core.Expr {
	return &core.Expr{Kind: core.Make, Pos: m.pos, Type: m.t, Name: name, Args: fields, Variant: m.c.variant(m.pos, m.t, name)}
}

// why makes an Err with this case of Problem.
func (m *maker) why(name string) *core.Expr {
	p := m.c.problem()
	return m.of("Err", &core.Expr{Kind: core.Make, Pos: m.pos, Type: p, Name: name, Variant: m.c.variant(m.pos, p, name)})
}

// problem gives the type that says why a message did not go out or come in, or
// why a coroutine has no result.
func (c *checker) problem() *core.Type {
	m := c.mods[errorsPath]
	return c.instance(core.Pos{}, c.types[m.full("Problem")], nil, true)
}

// library gives a type that the language has.
func (c *checker) library(pos core.Pos, name string, args ...*core.Type) *core.Type {
	return c.instance(pos, c.types[name], args, true)
}

// single refuses to copy, compare or hash what holds an end of a channel.
func (c *checker) single(pos core.Pos, t *core.Type, why string) {
	if c.prog.Ends(t) {
		core.Fail(pos, "channel", "an end of a channel has one owner and stands for no value, so nothing that holds one can be %s", why)
	}
	if c.prog.Latest(t) && (why == "compared" || why == "hashed") {
		core.Fail(pos, "share", "what a %s has changes from one moment to the next, so nothing that holds one can be %s", latestType, why)
	}
	if c.prog.Single(t) && c.prog.Latest(t) {
		core.Fail(pos, "share", "a %s has one owner, so nothing that holds one can be %s; several owners have it as a %s[%s[T]]", latestType, why, shareType, latestType)
	}
	if c.prog.Single(t) || c.prog.Closes(t) && (why == "compared" || why == "hashed") {
		core.Fail(pos, "owner", "a %s is closed when its owner gives it up, so there is only one, and nothing that holds one can be %s", t, why)
	}
}

// whole refuses to do with t what needs all that proofs know of its values.
func (c *checker) whole(pos core.Pos, t *core.Type, why string) {
	if c.prog.Partial(t) {
		core.Fail(pos, "ghost", "a %s has a field that exists only in proofs, so when the program runs it cannot be %s", t, why)
	}
}
