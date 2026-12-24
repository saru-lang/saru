package ir

import (
	"slices"

	"github.com/saru-lang/saru/pkg/core"
)

// An end of a channel is the address of the channel, which counts how many have
// each end: the owner, and the tasks that borrow it. The functions of the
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

// opened gives an end of a new channel, or the other end of one.
func (l *lowering) opened(e *core.Expr) *Value {
	space := l.value(e.Args[0])[0]
	if e.Index == 1 {
		return space
	}
	l.bounded(space)
	call := l.scheduler("channel", 0, space, l.num(int64(l.words(e.Type.Elem))))
	return l.emit(Result, 0, call)
}

// bounded ends the program where so many elements are asked for that no memory
// could have them.
func (l *lowering) bounded(n *Value) {
	enough, over := l.block(), l.block()
	over.Cold = true
	l.branch(l.op(Le, n, l.num(1<<40)), enough, over)
	l.begin(over)
	l.runtime("exit", 0, l.num(ExitNoMemory))
	l.jump(enough)
	l.begin(enough)
}

// talk sends or receives. The message lies in the note that a task leaves when
// it has to wait, and each arm of e has what one answer means.
func (l *lowering) talk(e *core.Expr) []*Value {
	t := e.Args[0].Type
	end := l.value(e.Args[0])[0]
	var given []*Value
	time, at := l.num(-1), 1
	if t.Kind == core.Sender {
		given = l.value(e.Args[1])
		at++
	}
	if len(e.Args) > at {
		time = l.value(e.Args[at])[0]
	}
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
	l.helper("give up", t, 0, func(l *lowering, in []*Value) []*Value {
		last, more, gone, end := l.block(), l.block(), l.block(), l.block()
		is := l.emit(Result, 0, l.scheduler("giveUp", 0, in[0], l.side(t)))
		l.branch(l.op(Eq, is, l.num(1)), last, end)
		l.begin(last)
		if l.prog.Owns(t.Elem) {
			loop := l.block()
			l.jump(loop)
			l.cur = loop
			note := l.emit(Slot, 0)
			call := l.scheduler("leftover", int64(8*(noteWords+l.words(t.Elem))), in[0], note)
			l.branch(l.op(Eq, l.emit(Result, 0, call), l.num(1)), more, gone)
			l.begin(more)
			l.drop(t.Elem, l.received(t.Elem, note, call))
			back := l.block()
			l.jump(back)
			l.begin(back)
			l.jump(loop)
			l.seal(loop)
			l.begin(gone)
		}
		l.scheduler("drain", 0, in[0])
		l.jump(end)
		l.begin(end)
		return nil
	}, end)
}

// ends does something to each end that a value of type t holds. With all it
// also finds those that the value only looks at, and those that its drop needs.
func (l *lowering) ends(what string, all bool, t *core.Type, v []*Value, do func(l *lowering, t *core.Type, end *Value)) {
	inside := func(l *lowering, variant int, v []*Value) {
		for i, f := range l.prog.Type(t.Name).Machine[variant].Fields {
			if all || f.Mode != core.Ref {
				of, words := l.piece(t, variant, i, v)
				l.ends(what, all, of, words, do)
			}
		}
	}
	switch {
	case t.Kind == core.Task || !l.prog.Ends(t) || t.IsView() && !all, !all && l.hasDrop(t):
	case t.Kind == core.Lent:
		l.ends(what, all, t.Elem, v, do)
	case t.IsEnd():
		do(l, t, v[0])
	case t.IsSeq():
		l.helper(what+" all", t.Elem, 0, func(l *lowering, in []*Value) []*Value {
			l.each(in[0], in[1], t.Elem, func(at, _ *Value) { l.ends(what, all, t.Elem, l.at(at, t.Elem), do) })
			return nil
		}, v[0], v[1])
	case l.prog.Type(t.Name).Struct:
		inside(l, 0, v)
	default:
		l.helper(what, t, 0, func(l *lowering, in []*Value) []*Value {
			l.variants(t, in[0], func(k int) { inside(l, k, in) })
			return nil
		}, v...)
	}
}

// lent does something to each end that a task borrows.
func (l *lowering) lent(what string, f *core.Fn, given func(i int) []*Value, do func(l *lowering, t *core.Type, end *Value)) {
	for i, p := range f.Params {
		if p.Mode == core.Ref && l.prog.Ends(p.Type) {
			l.ends(what, true, p.Type, given(i), do)
		}
	}
}

// lend counts a task among those who have an end.
func (l *lowering) lend(t *core.Type, end *Value) {
	l.scheduler("lend", 0, end, l.side(t))
}

// apart frees the values of variables of which some are tasks and others hold
// ends of channels. A task may wait for a message that never comes while such
// an end is still there, so all ends go first. What holds them stays until the
// tasks that may read it are done.
func (l *lowering) apart(names []string) bool {
	of := func(n string) *core.Type { return l.fn.Locals[n].Type }
	if !slices.ContainsFunc(names, func(n string) bool { return of(n).Tasks() }) ||
		!slices.ContainsFunc(names, func(n string) bool { return l.prog.Ends(of(n)) }) {
		return false
	}
	for _, n := range names {
		l.ends("give up in", false, of(n), l.reads(l.frame.vars[n]), (*lowering).giveUp)
	}
	for _, n := range names {
		l.dropped(of(n), l.reads(l.frame.vars[n]), true)
	}
	return true
}
