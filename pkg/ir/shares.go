package ir

import (
	"github.com/saru-lang/saru/pkg/core"
)

// A Shared is the address of the value that it has. Behind the value is a word
// that counts the owners. What changes a value through a Shared first makes sure
// that this is the only one, or gets a copy.
//
// An Atomic is the address of a place with the address of such a word. The
// functions of the scheduler for it are part of a program only if that makes one.
// They also count the owners of all values that may be in a place, which is
// known by their type.

// publishing lists those that the compiler calls.
var publishing = []string{"newest", "join", "part", "publish", "supplant", "withdraw"}

// placeSize is how many bytes a place has, so that nothing else that changes is
// close to it.
const placeSize = 128

var aByte = &core.Type{Kind: core.U8} // takes one byte

func (l *lowering) isShared(t *core.Type) bool {
	return t.Kind == core.Named && l.prog.Type(t.Name).Shared
}

// owners is where the word that counts the owners of a value of type t lies.
func (l *lowering) owners(t *core.Type) int64 { return (l.spread(t).stride + 7) &^ 7 }

// onWord does something with the word at so many bytes from an address.
func (l *lowering) onWord(name string, base *Value, at int64, args ...*Value) *Value {
	v := l.emit(Machine, at, append([]*Value{base}, args...)...)
	v.Sym = name
	v.State = name == "put" || name == "count"
	return v
}

// shared puts a value of type t where several owners can have it.
func (l *lowering) shared(t *core.Type, vs []*Value) *Value {
	id := l.keep(t, vs)
	box := l.emit(Alloc, 0, l.num(l.owners(t)+8))
	l.let(id)
	l.fill(box, t, vs)
	l.onWord("put", box, l.owners(t), l.num(1))
	return box
}

// shares counts one more owner.
func (l *lowering) shares(t *core.Type, box *Value) {
	switch of := t.Args[0]; {
	case l.graph.published[of.String()]:
		l.scheduler("join", 0, l.op(Add, box, l.num(l.owners(of))))
	case l.graph.coroutines:
		l.onWord("add", box, l.owners(of), l.num(1))
	default:
		l.onWord("count", box, l.owners(of), l.num(1))
	}
}

// unshares counts one less, and frees the value if that was the last one.
func (l *lowering) unshares(t *core.Type, box *Value, h how) {
	of := t.Args[0]
	var last *Value
	switch {
	case l.graph.published[of.String()]:
		last = l.emit(Result, 0, l.scheduler("part", 0, l.op(Add, box, l.num(l.owners(of)))))
	case l.graph.coroutines:
		last = l.onWord("add", box, l.owners(of), l.num(-1))
	default:
		last = l.onWord("get", box, l.owners(of))
		l.onWord("put", box, l.owners(of), l.op(Sub, last, l.num(1)))
	}
	l.when(l.op(Eq, last, l.num(1)), func() { l.use(l.freer(of, h), 0, box) })
}

// when runs some code only if a condition holds.
func (l *lowering) when(c *Value, run func()) {
	yes, end := l.block(), l.block()
	l.branch(c, yes, end)
	l.begin(yes)
	run()
	l.jump(end)
	l.begin(end)
}

// freer frees a value of type t that nobody owns any more, given its address.
func (l *lowering) freer(t *core.Type, h how) string {
	owned := func(in []*Value) hold { return hold{what: orphan, t: t, vals: in, how: h} }
	return l.define(h.of("free shared")+" "+t.String(), 1, 0, owned, func(l *lowering, in []*Value) []*Value {
		size := l.num(l.owners(t) + 8)
		id := l.hold(hold{what: memory, t: aByte, vals: []*Value{in[0], size}})
		l.dropped(t, l.at(in[0], t), h)
		l.let(id)
		l.emit(Free, 0, in[0], size)
		return nil
	})
}

// alone makes the Shared of type t at p the only one of its value.
func (l *lowering) alone(p place, t *core.Type) {
	of := t.Args[0]
	p = l.inside(p, l.shape(t).fields[0][0], of)
	box := l.getWord(p, 0)
	l.when(l.op(Ne, l.onWord("observe", box, l.owners(of)), l.num(1)), func() {
		l.set(p, l.helper("copy shared", of, 1, func(l *lowering, in []*Value) []*Value {
			return []*Value{l.shared(of, l.clone(of, l.at(in[0], of), false))}
		}, box))
		l.unshares(t, box, how{})
	})
}

// parts says that a change of e reaches into what a Shared has.
func parts(e *core.Expr) bool {
	for ; e.Kind == core.Field || e.Kind == core.Index || e.Kind == core.Shown; e = e.Args[0] {
		if e.Apart {
			return true
		}
	}
	return false
}

// published makes a place that has a Shared.
func (l *lowering) published(e *core.Expr) *Value {
	share := e.Args[0].Type
	vs := l.value(e.Args[0])
	id := l.keep(share, vs)
	at := l.emit(Alloc, 0, l.num(placeSize))
	l.let(id)
	l.onWord("put", at, 0, l.publishes(e.Type.Elem, vs[0]))
	return at
}

// publishes makes an owner of a value of type t a place, and gives what that
// has then.
func (l *lowering) publishes(t *core.Type, box *Value) *Value {
	word := l.op(Add, box, l.num(l.owners(t)))
	l.scheduler("publish", 0, word)
	return word
}

// publish gives one more owner of what a place has, or puts another value there.
func (l *lowering) publish(e *core.Expr) []*Value {
	of := e.Args[0].Type.Elem
	at := l.value(e.Args[0])[0]
	if e.Name == "get" {
		word := l.emit(Result, 0, l.scheduler("newest", 0, at))
		return []*Value{l.op(Sub, word, l.num(l.owners(of)))}
	}
	word := l.publishes(of, l.value(e.Args[1])[0])
	l.orphaned(of, l.emit(Result, 0, l.scheduler("supplant", 0, at, word)))
	return nil
}

// orphaned frees a value whose last owner was a place. The word is 0 if there is
// none.
func (l *lowering) orphaned(t *core.Type, word *Value) {
	l.when(l.op(Ne, word, l.num(0)), func() {
		l.use(l.freer(t, how{}), 0, l.op(Sub, word, l.num(l.owners(t))))
	})
}

// closed ends a place.
func (l *lowering) closed(t *core.Type, at *Value) {
	word := l.emit(Result, 0, l.scheduler("withdraw", 0, at))
	l.emit(Free, 0, at, l.num(placeSize))
	l.orphaned(t.Elem, word)
}
