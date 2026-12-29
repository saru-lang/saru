package ir

import (
	"slices"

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
	return l.define(h.of("free shared")+" "+t.String(), 1, 0, l.graph.ending(t), owned, func(l *lowering, in []*Value) []*Value {
		size := l.num(l.owners(t) + 8)
		var v []*Value
		if l.prog.Owns(t) {
			v = l.at(in[0], t)
		}
		l.emit(Free, 0, in[0], size)
		if l.prog.Owns(t) {
			l.dropTail(t, v, h)
		}
		return nil
	})
}

// alone makes the Shared of type t at p the only one of its value.
func (l *lowering) alone(p place, t *core.Type) {
	of := t.Args[0]
	p = l.inside(p, l.shape(t).fields[0][0], of)
	box := l.getWord(p, 0)
	l.when(l.op(Ne, l.onWord("observe", box, l.owners(of)), l.num(1)), func() {
		l.copies.copied(l, of, box)
		l.set(p, l.helper("copy shared", of, 1, nothing, func(l *lowering, in []*Value) []*Value {
			return []*Value{l.shared(of, l.clone(of, l.at(in[0], of), false))}
		}, box))
		l.unshares(t, box, how{})
	})
}

// Copies has the places where a change of what a Shared has may copy it, as others own it too.
// A program where they are Counted has, for the one at i, two words that begin at CopiesAt +
// 16*i: how often it made a copy, and how many bytes the copies have.
type Copies struct {
	Counted bool
	Places  []Place
}

const (
	CopiesAt   = 0x210000000000 // an address that nothing else takes
	MostCopies = 1 << 14        // places that are counted
)

func (c *Copies) copied(l *lowering, t *core.Type, box *Value) {
	c.count(l, func() *Value { return l.op(Add, l.num(l.owners(t)+8), l.weight(t, l.at(box, t))) })
}

// count adds one to the copies that are made here, and what size gives to their bytes.
func (c *Copies) count(l *lowering, size func() *Value) {
	if l.here == nil {
		return
	}
	i := slices.Index(c.Places, *l.here)
	if i < 0 {
		i = len(c.Places)
		c.Places = append(c.Places, *l.here)
	}
	if !c.Counted || i >= MostCopies {
		return
	}
	at := l.num(CopiesAt + 16*int64(i))
	l.onWord("add", at, 0, l.num(1))
	l.onWord("add", l.num(CopiesAt+16*int64(i)+8), 0, size())
}

// weight gives how many bytes a clone of a value takes, besides the words of the value itself.
func (l *lowering) weight(t *core.Type, v []*Value) *Value {
	sum := func(l *lowering, k int, v []*Value) *Value {
		out := l.num(0)
		for i := range l.prog.Type(t.Name).Machine[k].Fields {
			of, words := l.piece(t, k, i, v)
			out = l.op(Add, out, l.weight(of, words))
		}
		return out
	}
	switch {
	case t.Kind == core.Vec:
		bytes := l.op(Mul, v[1], l.num(l.spread(t.Elem).stride))
		if !l.prog.Owns(t.Elem) {
			return bytes
		}
		return l.op(Add, bytes, l.helper("weigh all", t.Elem, 1, nothing, func(l *lowering, in []*Value) []*Value {
			out := l.fresh(1)[0]
			l.write(out, l.num(0))
			l.each(in[0], in[1], t.Elem, func(at, _ *Value) {
				l.write(out, l.op(Add, l.read(out), l.weight(t.Elem, l.at(at, t.Elem))))
			})
			return []*Value{l.read(out)}
		}, v[0], v[1])[0])
	case t.Kind != core.Named || !l.prog.Owns(t) || l.isShared(t):
		return l.num(0)
	case l.prog.Type(t.Name).Struct:
		return sum(l, 0, v)
	}
	return l.helper("weigh", t, 1, nothing, func(l *lowering, in []*Value) []*Value {
		out := l.fresh(1)[0]
		l.variants(t, in[0], func(k int) { l.write(out, sum(l, k, in)) })
		return []*Value{l.read(out)}
	}, v...)[0]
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
