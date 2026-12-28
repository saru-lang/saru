package frontend

import (
	"slices"

	"github.com/saru-lang/saru/pkg/core"
)

// A function can also be a value to keep: in a variable, a field or a list, or as
// a result. Its type, fn(int) -> int, is an interface with one method that no
// program declares. As with any interface that is the type of a value, there is
// one case for each function that is ever kept as one, and a call is a branch on
// the case. A case has what its function reads from around it, which it owns.
//
// Functions are data for proofs too: which one it is, and the values that it has.
// So a type can hold functions that take the type itself, and that proves nothing
// wrong. Only a call that never ends would, and terms.go looks after these.

// functionWord is the name that the type of functions has until its meaning is
// known. Its arguments are the types that they take, and then the one they give.
const functionWord = "fn"

// applies is the method in the text of a call such as fs[0](x), where no name
// says what is called.
const applies = "call'"

// kept gives the type of the functions with this signature that are values.
func (s *signature) kept() *core.Type {
	return &core.Type{Kind: core.Named, Name: functionWord, Args: append(slices.Clone(s.takes), s.gives)}
}

// signatureOf is the other way around.
func signatureOf(args []*core.Type) *signature {
	last := len(args) - 1
	return &signature{takes: args[:last:last], gives: args[last]}
}

// serves says that a function with one signature does where another one is
// wanted. One of them may have the types of specifications.
func (c *checker) serves(s, want *signature) bool {
	same := func(a, b *core.Type) bool {
		return core.Same(a, b) || core.Same(a.Logic(), b) || core.Same(a, b.Logic()) || core.Same(c.stands(a), b) || core.Same(a, c.stands(b))
	}
	return slices.EqualFunc(s.takes, want.takes, same) && same(s.gives, want.gives)
}

// functional says whether t is a type of functions that are kept.
func (c *checker) functional(t *core.Type) bool {
	return t != nil && t.Kind == core.Named && c.mixes[t.Name] != nil && c.mixes[t.Name].of.sig != nil
}

// functionType gives a type such as fn(int) -> int its meaning.
func (c *checker) functionType(pos core.Pos, t *core.Type, machine bool) *core.Type {
	args, means := make([]*core.Type, len(t.Args)), make([]*core.Type, len(t.Args))
	for i, a := range t.Args {
		a = c.resolve(pos, a, machine)
		if i < len(t.Args)-1 { // a function only looks at what it is given
			switch a.Kind {
			case core.Slice:
				a = &core.Type{Kind: core.Vec, Elem: a.Elem}
			case core.Lent:
				a = a.Elem
			}
		}
		args[i], means[i] = a, c.stands(a)
	}
	noCoroutines(pos, args)
	if gives := args[len(args)-1]; machine {
		c.later(func() {
			if c.prog.Views(gives) && !c.prog.Generic(gives) {
				core.Fail(pos, "reference", "a function that is a value cannot give a view")
			}
		})
	}
	logic := c.functionsOf(pos, means, nil)
	if name := signatureOf(args).String(); !machine || name == logic.t.Name {
		return logic.t
	}
	return c.functionsOf(pos, args, logic).t
}

// functionsOf gives the type for one signature. For code that stores numbers or
// other values in a way of its own, means is the one that proofs take it for.
func (c *checker) functionsOf(pos core.Pos, args []*core.Type, means *mixed) *mixed {
	s := signatureOf(args)
	name := s.String()
	if m := c.mixes[name]; m != nil {
		return m
	}
	of := calledBy(name, s, c.at.mod)
	of.pos = pos
	args = slices.Clone(args)
	for i, a := range args {
		if a.Octet { // the name says int, so the next one may have no mark
			args[i] = integer
		}
	}
	m := &mixed{of: of, t: &core.Type{Kind: core.Named, Name: name, Args: args}, means: means,
		decl: &core.TypeDecl{Pos: pos, Name: name, Opaque: true, Owned: true, Mixed: true, Speaks: args}}
	if means == nil {
		m.means = m
	} else {
		m.t.Spec = means.t.Name
	}
	c.mixes[name] = m
	c.enlist(m)
	return m
}

// keeps gives the case of m for a function of type t, and for code what makes
// the value. It gives nil if t is no such function.
func (c *checker) keeps(m *mixed, t *core.Type, machine bool) (*core.Fn, *mixedCase) {
	of := c.made[t.Name].of
	if t.Kind != core.Named || of == nil || !of.nameless || machine && !of.kept || !c.serves(c.function(t), m.of.sig) {
		return nil, nil
	}
	is := c.stands(t)
	var x *mixedCase
	if i := slices.IndexFunc(m.means.cases, func(x *mixedCase) bool { return core.Same(x.t, is) }); i >= 0 {
		x = m.means.cases[i]
	} else {
		x = c.caseOf(m.means, is)
	}
	if !machine {
		return nil, x
	}
	for _, y := range m.codes {
		if core.Same(y.t, t) {
			return y.made, x
		}
	}
	return c.stores(m, x, t).made, x
}

// keepable refuses functions that would own what has one owner, or changes from
// one moment to the next. No function can use these, because proofs know what it
// gives. Then a function is a value like any other: it can be copied, shared
// and sent.
func (c *checker) keepable() {
	for _, m := range c.mixing {
		if m.of.sig == nil {
			continue
		}
		for _, x := range m.codes {
			of := c.made[x.t.Name]
			for i, f := range c.prog.Type(x.t.Name).Machine[0].Fields {
				why := ""
				switch t := f.Type; {
				case c.prog.Generic(t):
				case c.prog.Views(t):
					why = "looks into memory that somebody else owns"
				case c.prog.Ends(t):
					why = "has an end of a channel"
				case c.prog.Atomic(t):
					why = "has an Atomic"
				case c.prog.Single(t):
					why = "is closed when its owner gives it up"
				}
				if why != "" {
					core.Fail(of.of.machine.Pos, "type", "a function that is kept cannot have the %s that it uses, which %s; take what it needs from that before", c.prog.Type(x.t.Name).Machine[0].Fields[i].Type, why)
				}
			}
		}
	}
	c.prog.Tell()
	for _, x := range c.compared {
		if c.holdsFunction(x.t) {
			core.Fail(x.pos, "type", "a %s has a function in it, and functions cannot be compared or hashed", x.t)
		}
		if x.any && c.meansNothing(x.t) {
			core.Fail(x.pos, "compared", "a %s has something in it that is stored in another way than promises see it, and no promise can name a %s, as spec.sa does not declare it, so code for any type cannot compare or hash it; compare what it has, in a function for this type", x.t.Shown(), x.t.Shown())
		}
		if of := c.prog.Unclear(x.t); of != nil && x.any {
			core.Fail(x.pos, "compared", "%s", c.unclear(x.t, of))
		}
	}
}

// meansNothing says that a value has one in it that stands for something else, while nothing
// says what the whole stands for. That is so of a type that only code has.
func (c *checker) meansNothing(t *core.Type) bool {
	return c.prog.Meaning(t) == nil && c.prog.Holds(t, func(t *core.Type) bool { return t.Kind == core.Named && c.prog.Type(t.Name).Model != nil })
}

// unclear says why code for any type cannot compare or hash a t, which is or has an of. That
// code is proved once, and there two values are equal if what they stand for is. The program
// compares what is stored, which may differ then.
func (c *checker) unclear(t, of *core.Type) string {
	has := ""
	if !core.Same(t, of) {
		has = "has a " + of.Shown() + " in it, which "
	}
	return "a " + t.Shown() + " " + has + "is stored in another way than promises see it, and what represents says is computed, so code for any type cannot compare or hash it; compare what its methods give, in a function for this type"
}

// comparison is a place where code looks at the whole of a value.
type comparison struct {
	pos core.Pos
	t   *core.Type
	any bool // in code that is written for any type
}

// holdsFunction says whether a value of type t is a function or has one in it.
func (c *checker) holdsFunction(t *core.Type) bool {
	return c.prog.Holds(t, c.functional)
}

// functionField finds the field with a function that a call such as r.handle(x) names,
// if there is no method with that name.
func (c *checker) functionField(t *core.Type, name string, stored bool) bool {
	m := c.made[t.Name].of
	if t.Kind != core.Named || m == nil || c.methodOf(m, name) != nil || c.defs[m.name+"."+name] != nil {
		return false
	}
	d := c.prog.Type(t.Name)
	cases := d.Logic
	if stored {
		cases = d.Machine
	}
	return slices.ContainsFunc(cases, func(v core.Variant) bool {
		return slices.ContainsFunc(v.Fields, func(f core.Param) bool { return f.Name == name && c.function(f.Type) != nil })
	})
}

// calledHere requires that a call without a name is one of a function.
func (c *checker) calledHere(e *core.Expr, t *core.Type) {
	if e.Name != applies {
		return
	}
	s := c.function(t)
	if s == nil {
		core.Fail(e.Pos, "type", "%s is no function, so it cannot be called", t)
	}
	e.Name = apply
	c.takes(e, s, "this function")
}

// takes requires as many arguments as a function has parameters.
func (c *checker) takes(e *core.Expr, s *signature, name string) {
	unnamed(e)
	if len(s.takes) != len(e.Args)-1 {
		core.Fail(e.Pos, "type", "%s takes %d arguments, found %d", name, len(s.takes), len(e.Args)-1)
	}
}

// lentFunction gives the contract of a method the types of an impl that takes a
// function to keep it. The promise speaks of a function that is read, for it says
// nothing of memory.
func (f *fnDecl) lentFunction(of *fnDecl) *fnDecl {
	out := of
	for i, p := range of.Params {
		k := slices.IndexFunc(of.params, func(q typeParam) bool { return q.sig != nil && q.name == p.Type.Name })
		if k < 0 || i >= len(f.Params) || f.Params[i].Type.Name != functionWord {
			continue
		}
		if out == of {
			fn, decl := *of.Fn, *of
			fn.Params, decl.Fn = slices.Clone(of.Params), &fn
			out = &decl
		}
		out.Params[i].Type = of.params[k].sig.kept()
		out.params = slices.DeleteFunc(slices.Clone(out.params), func(q typeParam) bool { return q.name == p.Type.Name })
	}
	return out
}
