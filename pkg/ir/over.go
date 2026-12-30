package ir

import "github.com/saru-lang/saru/pkg/core"

// goes runs a body for each element of a list, or for each number of a range,
// under the name that e gives it. The body goes to next when it is done with
// one. After the last one it goes to end. If there is any, first is told how many there are.
func (l *lowering) goes(e *core.Expr, end *Block, first func(n *Value), body func(next *Block)) {
	i := l.fresh(1)[0]
	t := l.fn.Locals[e.Name].Type
	var n, ptr, many *Value
	of := t
	if a := e.Args[0]; a.Type.IsSeq() {
		vs := l.value(a)
		ptr, n, of = vs[0], vs[1], a.Type.Elem
		many = n
		l.write(i, l.num(0))
	} else {
		from := l.value(a)[0]
		n = l.value(e.Args[1])[0]
		many = l.op(Sub, n, from)
		l.write(i, from)
	}
	before, loop, next := l.block(), l.block(), l.block()
	l.branch(l.op(Lt, l.read(i), n), before, end)
	l.begin(before)
	if first != nil {
		first(many)
	}
	l.jump(loop)
	l.cur = loop
	held := l.held
	if ptr == nil {
		l.bind(e.Name, t, []*Value{l.read(i)})
	} else {
		l.bind(e.Name, t, l.at(l.element(ptr, l.read(i), of), of)[:l.words(t)])
	}
	body(next)
	l.held = held
	l.begin(next)
	l.write(i, l.op(Add, l.read(i), l.num(1)))
	back := l.block()
	l.branch(l.op(Lt, l.read(i), n), back, end)
	l.begin(back)
	l.jump(loop)
	l.seal(loop)
}

// finds tells whether all or some of the elements are as asked, and stops at
// the first that decides it.
func (l *lowering) finds(e *core.Expr, yes, no *Block) {
	is := e.Args[len(e.Args)-1]
	if e.Kind == core.Any {
		l.goes(e, no, nil, func(next *Block) { l.cond(is, yes, next) })
	} else {
		l.goes(e, yes, nil, func(next *Block) { l.cond(is, next, no) })
	}
}

// makes gives a list made with for.
func (l *lowering) makes(e *core.Expr) []*Value {
	list, t := l.fresh(3), e.Type.Elem
	none := l.num(0)
	l.writes(list, []*Value{none, none, none})
	l.owns(e.Type, list, false)
	end := l.block()
	whole := place{t: e.Type, vars: list, at: upTo(3)}
	last := len(e.Args) - 1
	var first func(n *Value)
	if !e.Filters() && l.spread(t).stride > 8 { // for smaller elements induction.fill does it, with more room
		first = func(n *Value) { l.set(whole, l.room(l.reads(list), n, t)) }
	}
	l.goes(e, end, first, func(next *Block) {
		if e.Filters() {
			fits := l.block()
			l.cond(e.Args[last-1], fits, next)
			l.begin(fits)
		}
		vs := l.value(e.Args[last])
		id := l.keep(t, vs)
		v := l.reads(list)
		v = l.room(v, l.op(Add, v[1], l.num(1)), t)
		l.let(id)
		l.set(place{t: t, base: l.element(v[0], v[1], t), elem: t, at: upTo(l.words(t))}, vs)
		v[1] = l.op(Add, v[1], l.num(1))
		l.set(whole, v)
		l.jump(next)
	})
	l.begin(end)
	out := l.reads(list)
	l.moved(list)
	return out
}
