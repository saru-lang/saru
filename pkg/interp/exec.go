package interp

import (
	"math/big"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

func (m *machine) call(f *core.Fn, args []*Value) *Value {
	defer m.enter()()
	at := scope{}
	for i, p := range f.Params {
		if !p.Ghost {
			at[p.Name] = args[i]
		}
	}
	r, _ := m.block(f.Body, at)
	return r
}

func (m *machine) place(e *core.Expr, at scope) *Value {
	switch e.Kind {
	case core.Var:
		return at[e.Name]
	case core.Call, core.Make:
		return m.run(e, at)
	case core.Shown:
		return m.place(e.Args[0], at)
	case core.Field:
		return part(e, m.place(e.Args[0], at))
	}
	l := m.place(e.Args[0], at).Parts
	i := m.run(e.Args[1], at).I
	if i.Sign() < 0 || i.Cmp(big.NewInt(int64(len(l)))) >= 0 {
		fail(e.Pos, "index %s out of range for length %d", i, len(l))
	}
	return l[i.Int64()]
}

// run computes an expression that executes, with the machine's limits.
func (m *machine) run(e *core.Expr, at scope) *Value {
	m.tick()
	switch e.Kind {
	case core.Var, core.Field, core.Index:
		v := m.place(e, at)
		if e.Move {
			moved := *v
			return &moved
		}
		return m.copied(v)
	case core.Borrow, core.Shown:
		return m.run(e.Args[0], at)
	case core.Hash:
		if m.fixed {
			fail(e.Pos, "a hash is another number in each run")
		}
		return pure(e, []*Value{m.told(m.look(e.Args[0], at), e.Args[0].Type)})
	case core.Eq, core.Ne, core.Len, core.Is:
		args := make([]*Value, len(e.Args))
		for i, a := range e.Args {
			if args[i] = m.look(a, at); e.Kind == core.Eq || e.Kind == core.Ne {
				args[i] = m.told(args[i], a.Type)
			}
		}
		return pure(e, args)
	case core.SliceOf:
		l := m.look(e.Args[0], at).Parts
		from, to := m.run(e.Args[1], at).I, m.run(e.Args[2], at).I
		if from.Sign() < 0 || from.Cmp(to) > 0 || to.Cmp(big.NewInt(int64(len(l)))) > 0 {
			fail(e.Pos, "bounds %s:%s out of range for length %d", from, to, len(l))
		}
		return m.copied(&Value{Kind: core.List, Parts: l[from.Int64():to.Int64()]})
	case core.And:
		return BoolValue(m.run(e.Args[0], at).B && m.run(e.Args[1], at).B)
	case core.Or:
		return BoolValue(m.run(e.Args[0], at).B || m.run(e.Args[1], at).B)
	case core.Cond:
		if m.run(e.Args[0], at).B {
			return m.run(e.Args[1], at)
		}
		return m.run(e.Args[2], at)
	case core.Builtin:
		if e.Name == "wait" {
			return m.run(e.Args[0], at)
		}
		if t := e.Args[0].Type; t != nil && t.Kind == core.Coroutine && e.Name == "result" {
			at[core.Got] = m.run(e.Args[0], at)
			return m.run(e.Arms[0].Result, at)
		}
		if e.Args[0].Type != nil && e.Args[0].Type.IsEnd() && e.Name != "replace" {
			unknowable(e, "what comes through a channel is up to other coroutines")
		}
		if t := e.Args[0].Type; t != nil && t.Kind == core.Atomic && e.Name != "replace" {
			unknowable(e, "what an Atomic has is up to other coroutines")
		}
		return m.builtin(e, at)
	case core.Channel, core.Publish:
		unknowable(e, "channels and an Atomic are there only when the program runs")
	case core.Start: // when a coroutine runs makes no difference to what it gives
		return m.run(e.Args[0], at)
	case core.Call:
		f := m.prog.Fn(e.Name)
		if f.Extern {
			unknowable(e, "what %s gives is known only when the program runs", core.Plain(f.Name))
		}
		if f.Constant {
			return m.constant(f.Name, func() *Value { return m.call(f, nil) })
		}
		args := make([]*Value, len(e.Args))
		for i, a := range e.Args {
			if f.Params[i].Ghost {
				continue // no code reads it
			}
			if a.Kind == core.Borrow {
				args[i] = m.look(a.Args[0], at)
			} else {
				args[i] = m.run(a, at)
			}
		}
		if m.asks && m.depth == 1 && refuses(m.prog, f, args) {
			fail(e.Pos, "%s requires more", core.PlainName(f.Name))
		}
		if m.free != nil && f != m.free.at && m.free.free(f) {
			if i := changes(f); i >= 0 {
				return m.free.change(f, args, i, func() *Value { return m.call(f, args) })
			}
			return m.free.answer(f, args, func() *Value {
				own := make([]*Value, len(args))
				for i, a := range args {
					own[i] = a.copy()
				}
				return m.call(f, own)
			})
		}
		if m.free == nil || core.Foreign(f.Pos.File) {
			return m.call(f, args)
		}
		before := make([]*Value, len(args))
		for i, a := range args {
			if a != nil {
				before[i] = a.copy()
			}
		}
		out := m.call(f, args)
		m.free.calls = append(m.free.calls, called{f, before, args, out})
		return out
	}
	switch e.Kind {
	case core.All, core.Any, core.Each:
		return m.goesOver(e, at)
	}
	// The library may go by such a value, as json does by its cursors, and leave it behind.
	if e.Kind == core.Make && m.prog.Partial(e.Type) && !core.Foreign(e.Pos.File) {
		unknowable(e, "%s has a field that only proofs know", e.Type.Shown())
	}
	if e.Kind == core.Make && m.fixed && isMap(e.Type) && core.Foreign(e.Pos.File) {
		// A small one takes no hash, but nobody should learn that from the entry that is too many.
		fail(e.Pos, "a Map or Set finds its keys by a hash, which is another number in each run; write a list, or make it in a function")
	}
	args := make([]*Value, len(e.Args))
	for i, a := range e.Args {
		if m.prog.Unseen(e, i) {
			args[i] = &Value{Hidden: true}
			continue
		}
		args[i] = m.run(a, at)
	}
	if e.Kind == core.Fit {
		if n := args[0].I; !e.Type.Has(n) {
			fail(e.Pos, "%s does not fit in %s", n, e.Type)
		}
		return args[0]
	}
	v := pure(e, args)
	if v.Kind == core.Int && !e.Wraps && !e.Type.Has(v.I) {
		fail(e.Pos, "%s overflow", e.Type.Shown())
	}
	return v
}

func isMap(t *core.Type) bool { return strings.HasPrefix(t.Name, "Map"+core.Stored) }

// goesOver runs all, any and a list made with for.
func (m *machine) goesOver(e *core.Expr, at scope) *Value {
	out := &Value{Kind: core.List}
	last := e.Args[len(e.Args)-1]
	// round says whether to stop.
	round := func(x *Value) bool {
		m.tick()
		at[e.Name] = x
		if e.Kind != core.Each {
			return m.run(last, at).B == (e.Kind == core.Any)
		}
		if !e.Filters() || m.run(e.Args[len(e.Args)-2], at).B {
			out.Parts = append(out.Parts, m.run(last, at))
		}
		return false
	}
	stopped := false
	if e.Args[0].Type.IsSeq() {
		for _, x := range m.run(e.Args[0], at).Parts {
			if stopped = round(x); stopped {
				break
			}
		}
	} else {
		to := m.run(e.Args[1], at).I
		for i := m.run(e.Args[0], at).I; i.Cmp(to) < 0 && !stopped; i = new(big.Int).Add(i, big.NewInt(1)) {
			stopped = round(number(i))
		}
	}
	if e.Kind == core.Each {
		return out
	}
	return BoolValue(stopped == (e.Kind == core.Any))
}

func (m *machine) builtin(e *core.Expr, at scope) *Value {
	var v *Value
	if len(e.Args) > 1 {
		v = m.run(e.Args[1], at)
	}
	if e.Name == "swap" {
		w := m.run(e.Args[2], at)
		p := m.look(e.Args[0].Args[0], at)
		for _, i := range []*Value{v, w} {
			if i.I.Sign() < 0 || i.I.Cmp(big.NewInt(int64(len(p.Parts)))) >= 0 {
				fail(e.Pos, "index out of range")
			}
		}
		i, j := v.I.Int64(), w.I.Int64()
		p.Parts[i], p.Parts[j] = p.Parts[j], p.Parts[i]
		return &Value{}
	}
	p := m.look(e.Args[0].Args[0], at)
	switch e.Name {
	case core.Turned:
		return &Value{}
	case core.Taken:
		return m.copied(p.Parts[v.I.Int64()])
	case "append":
		for _, x := range v.Parts {
			p.Parts = append(p.Parts, m.copied(x))
		}
		return &Value{}
	case "clear":
		p.Parts = nil
		return &Value{}
	case "truncate":
		if v.I.Sign() < 0 || v.I.Cmp(big.NewInt(int64(len(p.Parts)))) > 0 {
			fail(e.Pos, "truncated to more elements than there are")
		}
		n := v.I.Int64()
		p.Parts = p.Parts[:n:n]
		return &Value{}
	case "reserve":
		return &Value{}
	case "push":
		p.Parts = append(p.Parts, v)
		return &Value{}
	case "pop":
		n := len(p.Parts) - 1
		if n < 0 {
			fail(e.Pos, "pop from an empty Vec")
		}
		out := p.Parts[n]
		p.Parts = p.Parts[:n:n]
		return out
	case "replace":
		old := *p
		*p = *v
		return &old
	}
	return m.copied(p)
}

// look gives a value that is only read, without copying it.
func (m *machine) look(e *core.Expr, at scope) *Value {
	switch e.Kind {
	case core.Var, core.Field, core.Index:
		return m.place(e, at)
	case core.Borrow, core.Shown:
		return m.look(e.Args[0], at)
	}
	return m.run(e, at)
}

// flow says how a block ended.
type flow uint8

const (
	onward flow = iota
	stopped
	again
	led // to the Else that has the name in machine.lead
	returned
)

func (m *machine) block(b []*core.Stmt, at scope) (*Value, flow) {
	for _, s := range b {
		m.tick()
		if s.Ghost {
			continue
		}
		switch s.Kind {
		case core.Let:
			v := Value{}
			if !s.Later {
				v = *m.run(s.Expr, at)
			}
			at[s.Name] = &v
		case core.Assign:
			v := *m.run(s.Expr, at)
			*m.place(s.Place, at) = v
		case core.Do:
			m.run(s.Expr, at)
		case core.Block:
			if r, done := m.block(s.Then, at); done != onward {
				return r, done
			}
		case core.If:
			branch := s.Else
			if m.run(s.Expr, at).B {
				branch = s.Then
			}
			r, done := m.block(branch, at)
			if done == led && s.Leads && m.lead == s.Name {
				r, done = m.block(s.Else, at)
			}
			if done != onward {
				return r, done
			}
		case core.While:
			for m.run(s.Expr, at).B {
				r, done := m.block(s.Then, at)
				if done == returned {
					return r, done
				}
				if done == stopped {
					break
				}
			}
		case core.Match:
			v := m.look(s.Expr, at)
			for _, a := range s.Arms {
				if a.Variant != v.Variant {
					continue
				}
				for i, n := range a.Binds {
					if n != "_" {
						at[n] = v.Parts[i]
					}
				}
				if r, done := m.block(a.Body, at); done != onward {
					return r, done
				}
				break
			}
		case core.Return:
			if s.Expr == nil {
				return &Value{}, returned
			}
			return m.run(s.Expr, at), returned
		case core.Lead:
			m.lead = s.Name
			return nil, led
		case core.Break:
			return nil, stopped
		case core.Continue:
			return nil, again
		}
	}
	return &Value{}, onward
}

// told gives what the program looks at to compare or hash a value of type t: of one that has
// fields beside those that say what it stands for, only these.
func (m *machine) told(v *Value, t *core.Type) *Value {
	for t.Kind == core.Lent {
		t = t.Elem
	}
	if v == nil || !m.prog.Tells(t) {
		return v
	}
	m.tick()
	out := *v
	out.Parts = make([]*Value, len(v.Parts))
	if t.IsSeq() {
		for i, p := range v.Parts {
			out.Parts[i] = m.told(p, t.Elem)
		}
		return &out
	}
	d := m.prog.Type(t.Name)
	if parts, how := m.prog.Telling(d); how == core.ByParts {
		out.Parts = nil
		for _, x := range parts {
			p, of := follow(m.prog, v, t, x.Path)
			if x.Each == nil {
				out.Parts = append(out.Parts, m.told(p, of))
				continue
			}
			list := &Value{Kind: core.List}
			for _, q := range p.Parts {
				q, of := follow(m.prog, q, of.Elem, x.Each)
				list.Parts = append(list.Parts, m.told(q, of))
			}
			out.Parts = append(out.Parts, list)
		}
		return &out
	}
	if d.Machine == nil {
		return v
	}
	for i, p := range v.Parts {
		out.Parts[i] = m.told(p, d.Machine[v.Variant].Fields[i].Type)
	}
	return &out
}

func follow(prog *core.Program, v *Value, t *core.Type, path []int) (*Value, *core.Type) {
	for _, i := range path {
		v, t = v.Parts[i], prog.Type(t.Name).Machine[0].Fields[i].Type
	}
	return v, t
}
