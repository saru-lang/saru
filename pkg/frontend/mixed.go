package frontend

import (
	"maps"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// An interface can be the type of a value. What such a value is depends on the
// whole program: one case for each type that is ever given where the interface
// is wanted. Its methods choose by the case, so there are no tables of
// functions, and code that has such values is not touched when a type is added.
//
// Proofs must not depend on which types there are either. To them the interface
// is a type of which nothing is known but what it promises, and that a value
// made from another one is that one.
type mixed struct {
	of    *interfaceDecl
	t     *core.Type
	decl  *core.TypeDecl
	cases []*mixedCase
	codes []*mixedCode
	defs  []*mixedDef
	fns   []*mixedFn
	tag   *core.Def
	// means is what proofs take the type for. Only for one whose values are
	// functions is that another one, as fn(int) is for fn(u8).
	means *mixed
}

// mixedCase is what proofs know of the values that were made from those of one
// type.
type mixedCase struct {
	t *core.Type // that of specifications
	// from is the def that makes the value of the interface, and back the one
	// that gives the value in it.
	from, back *core.Def
}

// mixedCode is a case as it is stored.
type mixedCode struct {
	t    *core.Type
	of   *mixedCase
	made *core.Fn // what code calls to make the value
}

type mixedDef struct {
	d     *core.Def
	name  string
	rest  *core.Def // what is left open
	cases []*core.Def
}

type mixedFn struct {
	f     *core.Fn
	name  string
	cases []*core.Fn
}

// mixed gives the type whose values are those of all types that implement an
// interface.
func (c *checker) mixed(pos core.Pos, of *interfaceDecl) *core.Type {
	name := of.mod.full(of.name)
	if m := c.mixes[name]; m != nil {
		return m.t
	}
	if len(of.params) > 0 {
		core.Fail(pos, "type", "%s has type parameters, so it cannot be the type of a value", of.name)
	}
	single := func(name string, ps []core.Param, result *core.Type) {
		if len(ps) == 0 || ps[0].Name != "self" {
			core.Fail(pos, "type", "%s cannot be the type of a value, because %s has no self; write a type parameter, as in [T: %s]", of.name, name, of.name)
		}
		if speaks(result, selfType) || slices.ContainsFunc(ps[1:], func(p core.Param) bool { return speaks(p.Type, selfType) }) {
			core.Fail(pos, "type", "%s cannot be the type of a value, because %s is about two values of one type; write a type parameter, as in [T: %s]", of.name, name, of.name)
		}
	}
	for _, d := range of.defs {
		single(d.Name, d.Params, d.Result)
	}
	for _, f := range of.fns {
		single(f.Name, f.Params, f.Result)
	}
	m := &mixed{of: of, t: named(name), decl: &core.TypeDecl{Pos: of.pos, Name: name, Opaque: true, Owned: true, Mixed: true}}
	m.means = m
	c.mixes[name] = m
	c.enlist(m)
	return m.t
}

// enlist makes a type known that has the values of several others.
func (c *checker) enlist(m *mixed) {
	c.prog.AddType(m.decl)
	c.opaque[m.t.Name] = m.of
	c.promisedFn(m.t, core.GivenUp)
	c.mixing = append(c.mixing, m)
	if m.means == m {
		m.tag = c.open(m, "which", []core.Param{{Name: "self", Type: m.t}}, integer)
	}
}

// open declares a def of which proofs know no more than its checks.
func (c *checker) open(m *mixed, name string, ps []core.Param, result *core.Type) *core.Def {
	d := &core.Def{Pos: m.of.pos, Name: m.t.Name + "." + name, Module: m.of.mod.path, Params: ps, Result: result, ResultName: "result", Instance: true}
	c.prog.AddDef(d)
	return d
}

// fulfils says whether a type implements an interface.
func (c *checker) fulfils(t *core.Type, want *interfaceDecl) (ok bool) {
	if e := c.entry(t); e != nil {
		c.promises(e, func(of *interfaceDecl) { ok = ok || of == want })
	}
	return ok
}

// among gives the case of a type, which may be new, and how it is stored. It
// gives nil if the type does not implement the interface. Proofs can speak of a
// type that code stores as another one, and then there is only the case.
func (c *checker) among(pos core.Pos, m *mixed, t *core.Type, machine bool) (*mixedCase, *mixedCode) {
	if !machine {
		t = keeping(t)
	}
	if t.Kind == core.Slice || t.Kind == core.Named && c.prog.Type(t.Name).Opaque || !c.fulfils(t, m.of) {
		return nil, nil
	}
	logic := t.Logic()
	for _, x := range m.codes {
		if core.Same(x.of.t, logic) {
			if !core.Same(x.t, t) {
				core.Fail(pos, "type", "%s and %s cannot both be given for %s, because promises do not tell them apart", x.t, t, m.of.name)
			}
			return x.of, x
		}
	}
	var of *mixedCase
	if i := slices.IndexFunc(m.cases, func(x *mixedCase) bool { return core.Same(x.t, logic) }); i >= 0 {
		of = m.cases[i]
	} else {
		of = c.caseOf(m, logic)
	}
	if e := c.made[t.Name].of; t.Kind == core.Named && e.machine == nil {
		return of, nil
	}
	if len(t.Args) > 0 {
		c.instance(pos, c.made[t.Name].of, t.Args, true)
	}
	return of, c.stores(m, of, t)
}

// nameOf gives the name of the case for the values of a type.
func nameOf(t *core.Type) string {
	if t.Kind == core.Named {
		return t.Name
	}
	return t.String()
}

// caseOf adds a case to what proofs know of m.
func (c *checker) caseOf(m *mixed, t *core.Type) *mixedCase {
	k, name := len(m.cases), nameOf(t)
	x := &mixedCase{t: t}
	m.cases = append(m.cases, x)
	at := &core.Expr{Pos: m.of.pos}
	self, it, result := variable(at, "self", m.t), variable(at, "it", t), variable(at, "result", m.t)
	x.back = c.open(m, "as "+name, []core.Param{{Name: "self", Type: m.t}}, t)
	x.from = c.open(m, "of "+name, []core.Param{{Name: "it", Type: t}}, m.t)
	if m.of.sig == nil { // the cases of a function are stored in another order
		x.back.Sense = built(core.Field, at, t, self)
		x.back.Sense.Variant = k
		x.from.Sense = built(core.Make, at, m.t, it)
		x.from.Sense.Name, x.from.Sense.Variant = name, k
	}
	x.from.Checks = []*core.Expr{
		built(core.Eq, at, boolean, calling(at, m.tag, result), whole(at, int64(k))),
		built(core.Eq, at, boolean, calling(at, x.back, result), it),
	}
	c.calls[x.from.Name] = []string{m.tag.Name, x.back.Name}
	c.promised[x.from.Name] = c.calls[x.from.Name]
	return x
}

// stores adds the way in which the values of a case are stored as t, and the
// function that makes one.
func (c *checker) stores(m *mixed, of *mixedCase, t *core.Type) *mixedCode {
	k, name, at := len(m.codes), nameOf(t), &core.Expr{Pos: m.of.pos}
	m.decl.Machine = append(m.decl.Machine, core.Variant{Name: name, Fields: []core.Param{{Name: "it", Type: t}}})
	stored := variable(at, "it", t)
	stored.Move = c.owns(t)
	value := built(core.Make, at, m.t, stored)
	value.Name, value.Variant = name, k
	it := variable(at, "it", t.Logic())
	if !core.Same(it.Type, of.t) {
		it = c.abstract(it)
	}
	x := &mixedCode{t: t, of: of}
	x.made = &core.Fn{Pos: m.of.pos, Name: m.t.Name + ".of " + name, Module: m.of.mod.path, Params: []core.Param{{Name: "it", Type: t}}, Result: m.t, Instance: true,
		Ensures: []*core.Expr{built(core.Eq, at, boolean, variable(at, "result", m.means.t), calling(at, of.from, it))},
		Body:    []*core.Stmt{{Kind: core.Return, Pos: m.of.pos, Expr: value}}}
	x.made.Locals = map[string]core.Param{"it": x.made.Params[0]}
	c.prog.AddFn(x.made)
	m.codes = append(m.codes, x)
	return x
}

// keeping gives the type that a value has in memory unless something else is
// said.
func keeping(t *core.Type) *core.Type {
	switch {
	case t.Kind == core.Int:
		return word64
	case core.Same(t, text):
		return ownBytes
	case t.Kind == core.List:
		return &core.Type{Kind: core.Vec, Elem: keeping(t.Elem)}
	}
	return t
}

func calling(like *core.Expr, d *core.Def, args ...*core.Expr) *core.Expr {
	e := built(core.Call, like, d.Result, args...)
	e.Name = d.Name
	return e
}

// given makes a value of an interface from one of a type that implements it.
// It gives nil if that is not what is asked for.
func (c *checker) given(e *core.Expr, want *core.Type, machine bool) *core.Expr {
	if want == nil || want.Kind != core.Named || c.mixes[want.Name] == nil || core.Same(e.Type, want) {
		return nil
	}
	m := c.mixes[want.Name]
	var made *core.Fn
	var of *mixedCase
	if m.of.sig != nil {
		made, of = c.keeps(m, e.Type, machine)
	} else if is, x := c.among(e.Pos, m, e.Type, machine); x != nil {
		made, of = x.made, is
	} else {
		of = is
	}
	if of == nil {
		return nil
	}
	if machine {
		out := built(core.Call, e, want, e)
		out.Name = made.Name
		c.called = append(c.called, out.Name)
		return out
	}
	if c.fnc == nil {
		c.called = append(c.called, of.from.Name)
	}
	return calling(e, of.from, e)
}

// chooses takes note of a method of an interface that is called on a value of
// it.
func (c *checker) chooses(self *core.Type, f *core.Fn, d *core.Def, name string) {
	m := c.mixes[self.Name]
	switch {
	case m == nil:
	case d != nil:
		if !slices.ContainsFunc(m.defs, func(x *mixedDef) bool { return x.d == d }) {
			m.defs = append(m.defs, &mixedDef{d: d, name: name})
		}
	default:
		// A law stays without a body: that of each case is its proof.
		f.Extern, f.Instance = f.Proof, true
		m.fns = append(m.fns, &mixedFn{f: f, name: name})
	}
}

// findCases finds the methods of all cases, which may lead to more of them.
func (c *checker) findCases() {
	for again := true; again; {
		c.work()
		again = false
		for i := 0; i < len(c.mixing); i++ {
			m := c.mixing[i]
			if m.of.sig == nil && c.lacks(m) && c.possible(m) {
				again = true
			}
			for _, d := range m.defs {
				for len(d.cases) < len(m.cases) {
					d.cases = append(d.cases, c.defOf(m.cases[len(d.cases)].t, d.name))
					again = true
				}
			}
			for _, f := range m.fns {
				for len(f.cases) < len(m.codes) {
					f.cases = append(f.cases, c.fnOf(m.codes[len(f.cases)].t, f.name))
					again = true
				}
			}
		}
	}
}

// mix writes the code that chooses between the cases that were found.
func (c *checker) mix() {
	for _, m := range c.mixing {
		for _, d := range m.defs {
			c.meansCase(m, d)
		}
		for _, f := range m.fns {
			if f.f.Proof {
				for _, x := range f.cases {
					c.calls["fn "+f.f.Name] = append(c.calls["fn "+f.f.Name], x.Name)
				}
				continue
			}
			c.runsCase(m, f)
		}
	}
}

// lacks says that nothing shows yet that a value keeps what an interface promises.
func (c *checker) lacks(m *mixed) bool {
	if len(m.cases) == 0 {
		return m.of.asks(func(*core.Expr) bool { return true })
	}
	return !c.hasFirst(m, c.firsts())
}

// hasFirst says whether an interface has a first value among its cases. Where it promises something,
// one that generic code makes from a value of any type is none, since that code may have no type to
// run with.
func (c *checker) hasFirst(m *mixed, made map[*core.TypeDecl]bool) bool {
	binds := m.of.asks(func(e *core.Expr) bool { return e.Kind != core.Eq || !e.Args[1].Echo })
	return slices.ContainsFunc(m.cases, func(x *mixedCase) bool { return c.isIn(x.t, made) && !(binds && c.prog.Generic(x.t)) })
}

// asks says whether an interface has a law, or a promise of a method that counts. One that nobody
// wrote is an echo, which says that code gives what proofs take the method to give.
func (of *interfaceDecl) asks(counts func(e *core.Expr) bool) bool {
	return slices.ContainsFunc(of.defs, func(d *defDecl) bool { return len(d.Checks) > 0 }) ||
		slices.ContainsFunc(of.fns, func(f *fnDecl) bool { return f.Proof || slices.ContainsFunc(f.Ensures, counts) })
}

// possible looks for one more type that keeps what an interface promises. Proofs
// take a value of it to keep that, and they can speak of one where there is
// none, as of the first of an empty list, so a promise that no type can keep
// would prove anything.
func (c *checker) possible(m *mixed) bool {
	for _, name := range slices.Sorted(maps.Keys(c.types)) {
		e := c.types[name]
		if e.machine == nil || len(e.params) > 0 {
			continue
		}
		t := builtinTypes[name]
		if t == nil {
			t = c.instance(m.of.pos, e, nil, true)
		}
		were := len(m.cases)
		if c.among(m.of.pos, m, t, true); len(m.cases) > were {
			return true
		}
	}
	if len(m.cases) == 0 {
		core.Fail(m.of.pos, "type", "%s is the type of a value, but no type implements it, so nothing shows that what it promises is possible", m.of.name)
	}
	if !slices.ContainsFunc(m.cases, func(x *mixedCase) bool { return !c.prog.Generic(x.t) }) {
		core.Fail(m.of.pos, "type", "%s is the type of a value, but only types with a type parameter implement it, such as %s, and these need another one first, so nothing shows that what it promises is possible; one type without a type parameter that implements %s shows it", m.of.name, m.cases[0].t, m.of.name)
	}
	return false // each type of it always contains another one, which layouts tells
}

// method gives the full name of a method of a type, and the type arguments.
func (c *checker) methodName(t *core.Type, name string, machine bool) (string, []*core.Type) {
	if t.Kind == core.Named {
		return c.made[t.Name].of.name + "." + name, c.made[t.Name].args
	}
	return methodsOf(t, machine) + "." + name, nil
}

func (c *checker) defOf(t *core.Type, name string) *core.Def {
	full, args := c.methodName(t, name, false)
	return c.def(c.defs[full], args)
}

func (c *checker) fnOf(t *core.Type, name string) *core.Fn {
	full, args := c.methodName(t, name, true)
	f := c.fns[full]
	if e := c.entry(t); f == nil && e != nil {
		f = c.methodOf(e, name)
	}
	if f == nil { // a law that spec.sa promises is one of the type as promises see it
		f = c.fns[strings.Replace(full, stored, "", 1)]
	}
	return c.fn(f, args)
}

// meansCase says what a method of an interface gives: what that of the case
// does, and for others something of which only the promises are known.
func (c *checker) meansCase(m *mixed, d *mixedDef) {
	at := &core.Expr{Pos: d.d.Pos}
	var args []*core.Expr
	for _, p := range d.d.Params {
		args = append(args, variable(at, p.Name, p.Type))
	}
	d.rest = c.open(m, "other "+d.name, d.d.Params, d.d.Result)
	out := calling(at, d.rest, args...)
	calls := []string{m.tag.Name, d.rest.Name}
	for k := len(m.cases) - 1; k >= 0; k-- {
		x := m.cases[k]
		is := built(core.Eq, at, boolean, calling(at, m.tag, args[0]), whole(at, int64(k)))
		of := calling(at, d.cases[k], append([]*core.Expr{calling(at, x.back, args[0])}, args[1:]...)...)
		out = built(core.Cond, at, d.d.Result, is, of, out)
		calls = append(calls, d.cases[k].Name, x.back.Name)
	}
	d.d.Body, d.d.Instance = out, true
	c.calls[d.d.Name] = append(c.calls[d.d.Name], calls...)
}

// runsCase writes the code of a method of an interface.
func (c *checker) runsCase(m *mixed, f *mixedFn) {
	pos := f.f.Pos
	at := &core.Expr{Pos: pos}
	f.f.Locals = map[string]core.Param{}
	for _, p := range f.f.Params {
		f.f.Locals[p.Name] = p
	}
	choice := &core.Stmt{Kind: core.Match, Pos: pos, Expr: variable(at, "self", m.t)}
	for k, x := range m.codes {
		call := built(core.Call, at, f.f.Result)
		call.Name = f.cases[k].Name
		c.calls["fn "+f.f.Name] = append(c.calls["fn "+f.f.Name], call.Name)
		for i, p := range f.cases[k].Params {
			a := variable(at, f.f.Params[i].Name, f.f.Params[i].Type)
			if i == 0 {
				a = built(core.Field, at, x.t, a)
				a.Name, a.Variant = "it", k
			}
			switch {
			case p.Ghost, p.Mode == core.Own && !c.owns(p.Type), p.Type.Kind == core.Slice && p.Mode != core.MutRef:
			case p.Mode == core.Own:
				a.Move = true
			default:
				a = built(core.Borrow, at, p.Type, a)
				a.Mut = p.Mode == core.MutRef
			}
			call.Args = append(call.Args, a)
		}
		s := &core.Stmt{Kind: core.Return, Pos: pos, Expr: call}
		if f.f.Result.Kind == core.Unit {
			s.Kind = core.Do
		}
		choice.Arms = append(choice.Arms, &core.Arm{Pos: pos, Name: x.t.Name, Variant: k, Binds: []string{"_"}, Body: []*core.Stmt{s}})
	}
	if f.f.Body = []*core.Stmt{choice}; len(m.codes) == 0 {
		// There is no value to call it on.
		forever := built(core.Truth, at, boolean)
		forever.Name = "True"
		f.f.Body = []*core.Stmt{{Kind: core.While, Pos: pos, Expr: forever}}
	}
}
