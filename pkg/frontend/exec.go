package frontend

import (
	"sort"

	"github.com/saltbo/attest/pkg/core"
)

func sortNames(ns []string) { sort.Strings(ns) }

// outermost checks an expression that is a whole statement or its right-hand
// side, the only place where a call may change its arguments.
func (c *checker) outermost(e *core.Expr, want *core.Type) *core.Expr {
	c.top = true
	return c.value(e, want)
}

// place checks an expression that names a location without taking its value.
func (c *checker) place(e *core.Expr) *core.Expr {
	switch e.Kind {
	case core.Var:
		b := c.lookup(e)
		if b.ghost {
			core.Fail(e.Pos, "ghost", "%s exists only in proofs", e.Name)
		}
		if b.mode == core.Own && c.prog.Owns(b.typ) && !c.live[b.id] {
			core.Fail(e.Pos, "moved", "%s was moved", e.Name)
		}
		e.Name, e.Type = b.id, b.typ
	case core.Field:
		e.Args[0] = c.place(e.Args[0])
		c.field(e, true)
	case core.Index:
		e.Args[0] = c.place(e.Args[0])
		if !e.Args[0].Type.IsSeq() {
			core.Fail(e.Pos, "type", "%s has no elements", e.Args[0].Type)
		}
		e.Args[1] = c.value(e.Args[1], machine)
		e.Type = e.Args[0].Type.Elem
	default:
		core.Fail(e.Pos, "type", "expected a variable, a field or an element; bind the value with let first")
	}
	return e
}

func (c *checker) field(e *core.Expr, stored bool) {
	t := e.Args[0].Type
	var d *core.TypeDecl
	if t.Kind == core.Named {
		d = c.prog.Type(t.Name)
	}
	if d == nil || !d.Struct {
		core.Fail(e.Pos, "type", "%s has no fields; use match on an enum", t)
	}
	fields := d.Logic[0].Fields
	if stored {
		fields = d.Machine[0].Fields
	}
	for i, f := range fields {
		if f.Name == e.Name {
			e.Index, e.Type = i, f.Type
			return
		}
	}
	core.Fail(e.Pos, "type", "%s has no field %s", t, e.Name)
}

// value checks an expression that runs and yields a value of type want. A nil
// want accepts any type.
func (c *checker) value(e *core.Expr, want *core.Type) *core.Expr {
	top := c.top
	c.top = false
	c.constant(e)
	c.nullary(e)
	ints := func(t *core.Type) {
		e.Args[0], e.Args[1] = c.value(e.Args[0], machine), c.value(e.Args[1], machine)
		e.Type = t
	}
	switch e.Kind {
	case core.Num:
		fits(e)
		e.Type = machine
	case core.Truth:
		e.Type = boolean
	case core.Text:
		e.Type = ownBytes
	case core.Var, core.Field, core.Index:
		e = c.place(e)
		if c.prog.Owns(e.Type) {
			if e.Kind != core.Var {
				core.Fail(e.Pos, "moved", "a part cannot be moved out of its owner; use replace, pop or clone")
			}
			b := c.byID(e.Name)
			if b.mode != core.Own || b.bound {
				core.Fail(e.Pos, "moved", "%s is borrowed, so it cannot be moved; use clone", e.Name)
			}
			if b.frozen {
				core.Fail(e.Pos, "borrowed", "%s cannot move while a match looks inside it", e.Name)
			}
			e.Move = true
			delete(c.live, b.id)
		}
		if e.Type.Kind == core.Slice {
			core.Fail(e.Pos, "reference", "a slice is passed with &, never stored")
		}
	case core.Neg:
		e.Args[0] = c.value(e.Args[0], machine)
		e.Type = machine
	case core.Not:
		e.Args[0] = c.value(e.Args[0], boolean)
		e.Type = boolean
	case core.Add, core.Sub, core.Mul:
		ints(machine)
	case core.Div, core.Mod:
		ints(machine)
		divisor(e)
	case core.Lt, core.Le:
		ints(boolean)
	case core.Eq, core.Ne:
		e.Args[0] = c.value(e.Args[0], nil)
		t := e.Args[0].Type
		if !t.IsInt() && t.Kind != core.Bool {
			core.Fail(e.Pos, "unsupported", "code that runs compares only integers and bools")
		}
		if t.IsInt() {
			t = machine
		}
		e.Args[1] = c.value(e.Args[1], t)
		e.Type = boolean
	case core.And, core.Or:
		e.Args[0] = c.value(e.Args[0], boolean)
		before := len(c.live)
		e.Args[1] = c.value(e.Args[1], boolean)
		if len(c.live) != before {
			core.Fail(e.Pos, "moved", "the right side of and/or may not run, so it cannot move a value")
		}
		e.Type = boolean
	case core.Len:
		arity(e, 1)
		e.Args[0] = c.place(e.Args[0])
		if !e.Args[0].Type.IsSeq() {
			core.Fail(e.Pos, "type", "%s has no length", e.Args[0].Type)
		}
		e.Type = machine
	case core.Is:
		e.Args[0] = c.place(e.Args[0])
		c.test(e)
	case core.Make:
		d := c.prog.Type(e.Type.Name)
		if d.Machine == nil {
			core.Fail(e.Pos, "unknown-type", "%s has no struct or enum in the implementation", d.Name)
		}
		fields := d.Machine[e.Variant].Fields
		arity(e, len(fields))
		for i, f := range fields {
			e.Args[i] = c.value(e.Args[i], f.Type)
		}
	case core.ListOf:
		if want == nil || want.Kind != core.Vec {
			core.Fail(e.Pos, "type", "a list literal needs a Vec type here")
		}
		e.Type = want
		for i := range e.Args {
			e.Args[i] = c.value(e.Args[i], want.Elem)
		}
	case core.Call:
		c.call(e, top)
	case core.Builtin:
		c.builtin(e, top)
	case core.Borrow:
		core.Fail(e.Pos, "reference", "a reference exists only as an argument; it cannot be stored or returned")
	default:
		core.Fail(e.Pos, "ghost", "this expression belongs in specs and proofs, not in code that runs")
	}
	if want == nil || core.Same(e.Type, want) || want.Kind == core.I64 && e.Type.Kind == core.U8 {
		return e
	}
	if want.Kind == core.U8 && e.Type.Kind == core.I64 {
		return &core.Expr{Kind: core.Fit, Pos: e.Pos, Type: octet, Args: []*core.Expr{e}}
	}
	core.Fail(e.Pos, "type", "expected %s, found %s", want, e.Type)
	return nil
}

func arity(e *core.Expr, n int) {
	if len(e.Args) != n {
		core.Fail(e.Pos, "type", "expected %d arguments, found %d", n, len(e.Args))
	}
}

func divisor(e *core.Expr) {
	if e.Args[1].Kind != core.Num || e.Args[1].Num.Sign() == 0 {
		core.Fail(e.Args[1].Pos, "unsupported", "the divisor must be a positive literal")
	}
}

func (c *checker) test(e *core.Expr) {
	v, ok := c.variants[e.Name]
	if !ok || e.Args[0].Type.Kind != core.Named || v.decl.Name != e.Args[0].Type.Name {
		core.Fail(e.Pos, "type", "%s is not a constructor of %s", e.Name, e.Args[0].Type)
	}
	e.Variant, e.Type = v.at, boolean
}

func (c *checker) call(e *core.Expr, top bool) {
	f := c.prog.Fn(e.Name)
	if f == nil || f.Proof {
		core.Fail(e.Pos, "unknown-name", "there is no fn named %s that runs", e.Name)
	}
	c.called = append(c.called, f.Name)
	arity(e, len(f.Params))
	shared, changed := map[string]bool{}, map[string]bool{}
	for i, p := range f.Params {
		a := e.Args[i]
		if p.Mode == core.Own {
			e.Args[i] = c.value(a, p.Type)
			continue
		}
		if a.Kind == core.Text && p.Mode == core.Ref && p.Type.Kind == core.Slice && p.Type.Elem.Kind == core.U8 {
			a.Type = p.Type
			continue
		}
		root := c.borrow(a, p.Mode == core.MutRef, p.Type)
		if p.Mode == core.Ref {
			shared[root] = true
			continue
		}
		if !top {
			core.Fail(e.Pos, "nested-call", "a call that changes an argument stands alone, as in let x: T = %s(...)", f.Name)
		}
		if changed[root] {
			core.Fail(a.Pos, "aliasing", "%s is passed as &mut twice", root)
		}
		changed[root] = true
	}
	for i, p := range f.Params {
		if p.Mode == core.Own {
			continue
		}
		if e.Args[i].Kind != core.Borrow {
			continue
		}
		root := core.Root(e.Args[i].Args[0]).Name
		if changed[root] && shared[root] {
			core.Fail(e.Pos, "aliasing", "%s is passed both as &mut and shared", root)
		}
		c.alive(e.Args[i])
	}
	e.Type = f.Result
}

// borrow checks &place or &mut place against a parameter type and returns the
// variable it starts from.
func (c *checker) borrow(a *core.Expr, mut bool, want *core.Type) string {
	if a.Kind != core.Borrow || a.Mut != mut {
		form := "&"
		if mut {
			form = "&mut "
		}
		core.Fail(a.Pos, "reference", "this argument is written %splace", form)
	}
	a.Args[0] = c.place(a.Args[0])
	t := a.Args[0].Type
	if want != nil {
		ok := core.Same(t, want)
		if want.Kind == core.Slice {
			ok = (t.Kind == core.Vec || t.Kind == core.Slice) && core.Same(t.Elem, want.Elem)
		}
		if !ok {
			core.Fail(a.Pos, "type", "expected a reference to %s, found %s", want, t)
		}
		a.Type = want
	} else {
		a.Type = t
	}
	root := core.Root(a.Args[0])
	if mut {
		c.writable(root, c.byID(root.Name))
	}
	return root.Name
}

func (c *checker) builtin(e *core.Expr, top bool) {
	if !top && e.Name != "clone" {
		core.Fail(e.Pos, "nested-call", "%s stands alone, as in let x: T = %s(...)", e.Name, e.Name)
	}
	vec := func() *core.Type {
		c.borrow(e.Args[0], true, nil)
		t := e.Args[0].Type
		if t.Kind != core.Vec {
			core.Fail(e.Pos, "type", "%s changes the length, so it needs a Vec, found %s", e.Name, t)
		}
		return t
	}
	switch e.Name {
	case "push":
		arity(e, 2)
		t := vec()
		e.Args[1] = c.value(e.Args[1], t.Elem)
		e.Type = nothing
	case "pop":
		arity(e, 1)
		e.Type = vec().Elem
	case "replace":
		arity(e, 2)
		c.borrow(e.Args[0], true, nil)
		if e.Args[0].Type.Kind == core.Slice {
			core.Fail(e.Pos, "reference", "a slice cannot be replaced")
		}
		e.Type = e.Args[0].Type
		e.Args[1] = c.value(e.Args[1], e.Type)
	case "clone":
		arity(e, 1)
		c.borrow(e.Args[0], false, nil)
		e.Type = e.Args[0].Type
		if e.Type.Kind == core.Slice {
			e.Type = &core.Type{Kind: core.Vec, Elem: e.Type.Elem}
		}
	}
	c.alive(e.Args[0])
}
