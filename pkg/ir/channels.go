package ir

import (
	"math"
	"slices"

	"github.com/saru-lang/saru/pkg/core"
)

// An end of a channel is the address of the channel, which counts how many have
// each end: the owner, and the coroutines that borrow it. The functions of the
// scheduler for it are part of a program only if that makes a channel.

// talking lists those that the compiler calls.
var talking = []string{"channel", "send", "receive", "lend", "giveUp", "leftover", "drain"}

// noteWords is how many words a note has before its message.
const noteWords = 16

// side is what the scheduler calls an end.
func (l *lowering) side(t *core.Type) *Value {
	if t.Kind == core.Sender {
		return l.num(1)
	}
	return l.num(2)
}

// opened gives the two ends of a new channel.
func (l *lowering) opened(e *core.Expr) []*Value {
	space := l.value(e.Args[0])[0]
	l.bounded(space)
	call := l.scheduler("channel", 0, space, l.num(int64(l.words(e.Type.Args[0].Elem))))
	channel := l.emit(Result, 0, call)
	return []*Value{channel, channel}
}

// bounded ends the program where so many elements are asked for that no memory
// could have them.
func (l *lowering) bounded(n *Value) {
	enough, over := l.block(), l.block()
	over.Cold = true
	l.branch(l.op(Le, n, l.num(1<<40)), enough, over)
	l.begin(over)
	if l.guards {
		l.risky(0, ".fail", l.num(0))
	} else {
		l.runtime("no memory", 0)
	}
	l.jump(enough)
	l.begin(enough)
}

// talk sends or receives. The message lies in the note that a coroutine leaves
// when it has to wait, and each arm of e has what one answer means.
func (l *lowering) talk(e *core.Expr) []*Value {
	t := e.Args[0].Type
	end := l.value(e.Args[0])[0]
	var given []*Value
	time, at, held := l.num(math.MinInt64), 1, 0
	if t.Kind == core.Sender {
		given = l.value(e.Args[1])
		held = l.keep(t.Elem, given)
		at++
	}
	if len(e.Args) > at {
		time = l.value(e.Args[at])[0]
	}
	l.let(held)
	note := l.emit(Slot, 0)
	for k, v := range given {
		l.store(8, v, note, int64(8*(noteWords+k)))
	}
	call := l.scheduler(e.Name, int64(8*(noteWords+l.words(t.Elem))), end, note, time)
	how := l.emit(Result, 0, call)
	out := l.fresh(l.words(e.Type))
	done := l.block()
	for i, a := range e.Arms {
		next := l.block()
		if i < len(e.Arms)-1 {
			arm := l.block()
			l.branch(l.op(Eq, how, l.num(int64(i))), arm, next)
			l.begin(arm)
		}
		switch {
		case t.Kind == core.Sender && i > 0:
			l.drop(t.Elem, given)
		case t.Kind == core.Receiver && i == 0:
			l.bind(core.Got, t.Elem, l.received(t.Elem, note, call))
		}
		l.writes(out, l.value(a.Result))
		l.jump(done)
		l.begin(next)
	}
	l.begin(done)
	return l.reads(out)
}

// received reads the message in a note.
func (l *lowering) received(t *core.Type, note, state *Value) []*Value {
	sizes := l.shape(t).sizes
	out := make([]*Value, len(sizes))
	for k, size := range sizes {
		out[k] = l.load(8, note, int64(8*(noteWords+k)), state)
		out[k].Half = size <= 4
	}
	return out
}

// giveUp counts one less who has an end. The last one who could receive frees
// what is still in the channel.
func (l *lowering) giveUp(t *core.Type, end *Value) {
	if t.Kind == core.Sender {
		l.scheduler("giveUp", 0, end, l.side(t))
		return
	}
	l.use(l.dropper(t, how{}), 0, end)
}

// leaves gives up an end that receives.
func (l *lowering) leaves(t *core.Type, channel *Value) {
	last, end := l.block(), l.block()
	is := l.emit(Result, 0, l.scheduler("giveUp", 0, channel, l.side(t)))
	l.branch(l.op(Eq, is, l.num(1)), last, end)
	l.begin(last)
	l.remains(t, channel)
	l.jump(end)
	l.begin(end)
}

// remains frees what is still in a channel that nobody receives from.
func (l *lowering) remains(t *core.Type, channel *Value) {
	if l.prog.Owns(t.Elem) {
		more, gone, loop := l.block(), l.block(), l.block()
		l.jump(loop)
		l.cur = loop
		note := l.emit(Slot, 0)
		call := l.scheduler("leftover", int64(8*(noteWords+l.words(t.Elem))), channel, note)
		l.branch(l.op(Eq, l.emit(Result, 0, call), l.num(1)), more, gone)
		l.begin(more)
		id := l.hold(hold{what: left, t: t, vals: []*Value{channel}})
		l.drop(t.Elem, l.received(t.Elem, note, call))
		l.let(id)
		back := l.block()
		l.jump(back)
		l.begin(back)
		l.jump(loop)
		l.seal(loop)
		l.begin(gone)
	}
	l.scheduler("drain", 0, channel)
}

// giveUpIn gives up the ends in a value of type t, but not those that its own
// drop needs. With lent it is a value that a coroutine borrowed, and the ends
// are all that it looks at.
func (l *lowering) giveUpIn(t *core.Type, v []*Value, h how) {
	switch {
	case t.Kind == core.Coroutine || !l.prog.Ends(t):
	case !h.lent && (t.IsView() || l.closes(t, h)):
	case t.Kind == core.Lent:
		l.giveUpIn(t.Elem, v, h)
	case t.IsEnd():
		l.giveUp(t, v[0])
	case t.IsSeq():
		l.giveUpInAll(t.Elem, v, h)
	case l.prog.Type(t.Name).Struct:
		l.giveUpInFields(t, 0, v, h)
	default:
		l.use(l.closer(t, h), 0, v...)
	}
}

func (l *lowering) giveUpInAll(t *core.Type, v []*Value, h how) {
	l.use(l.closerOf(all, t, h), 0, v[0], v[1])
}

func (l *lowering) giveUpInFields(t *core.Type, variant int, v []*Value, h how) {
	h.bare = false
	fields := l.prog.Type(t.Name).Machine[variant].Fields
	ids := make([]int, len(fields))
	mine := func(i int) bool { return h.lent || fields[i].Mode != core.Ref }
	for i := range slices.Backward(fields) {
		if of, words := l.piece(t, variant, i, v); mine(i) && l.prog.Ends(of) {
			ids[i] = l.hold(hold{what: ends, t: of, vals: words, how: h})
		}
	}
	for i := range fields {
		if mine(i) {
			l.let(ids[i])
			if f := fields[i]; f.Boxed {
				if l.prog.Ends(f.Type) {
					box := pick(v, l.shape(t).fields[variant][i])[0]
					l.giveUpIn(f.Type, l.at(box, f.Type), h)
				}
				continue
			}
			of, words := l.piece(t, variant, i, v)
			l.giveUpIn(of, words, h)
		}
	}
}

// lent does something to each end that a coroutine borrows.
func (l *lowering) lent(what string, f *core.Fn, given func(i int) []*Value, do func(l *lowering, t *core.Type, end *Value)) {
	for i, p := range f.Params {
		if p.Mode == core.Ref && l.prog.Ends(p.Type) {
			l.ends(what, p.Type, given(i), do)
		}
	}
}

// ends does something to each end that a value of type t holds or looks at. It
// never fails: without room on the stack the program ends.
func (l *lowering) ends(what string, t *core.Type, v []*Value, do func(l *lowering, t *core.Type, end *Value)) {
	inside := func(l *lowering, variant int, v []*Value) {
		for i := range l.prog.Type(t.Name).Machine[variant].Fields {
			of, words := l.piece(t, variant, i, v)
			l.ends(what, of, words, do)
		}
	}
	switch {
	case t.Kind == core.Coroutine || !l.prog.Ends(t):
	case t.Kind == core.Lent:
		l.ends(what, t.Elem, v, do)
	case t.IsEnd():
		do(l, t, v[0])
	case t.IsSeq():
		l.surely(what+" all", t.Elem, nothing, func(l *lowering, in []*Value) {
			l.each(in[0], in[1], t.Elem, func(at, _ *Value) { l.ends(what, t.Elem, l.at(at, t.Elem), do) })
		}, v[0], v[1])
	case l.prog.Type(t.Name).Struct:
		inside(l, 0, v)
	default:
		l.surely(what, t, nothing, func(l *lowering, in []*Value) {
			l.variants(t, in[0], func(k int) { inside(l, k, in) })
		}, v...)
	}
}

// lend counts a coroutine among those who have an end.
func (l *lowering) lend(t *core.Type, end *Value) {
	l.scheduler("lend", 0, end, l.side(t))
}

// apart frees the values of variables of which some are coroutines and others
// hold ends of channels. A coroutine may wait for a message that never comes
// while such an end is still there, so all ends go first. What holds them stays
// until the coroutines that may read it are done.
func (l *lowering) apart(names []string) bool {
	of := func(n string) *core.Type { t, _ := l.owner(n); return t }
	if !slices.ContainsFunc(names, func(n string) bool { return of(n).Coroutines() }) ||
		!slices.ContainsFunc(names, func(n string) bool { return l.prog.Ends(of(n)) }) {
		return false
	}
	for _, n := range names {
		t, vars := l.owner(n)
		if l.guards && l.prog.Owns(t) {
			l.moved(vars)
			l.hold(hold{t: t, vars: vars, how: how{given: true}})
		}
		l.giveUpIn(t, l.reads(vars), how{})
	}
	for _, n := range names {
		t, vars := l.owner(n)
		vs := l.reads(vars)
		l.moved(vars)
		l.dropped(t, vs, how{given: true})
	}
	return true
}
