package frontend

import (
	"maps"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// A constant that is no plain number or text is a function without parameters: a
// def for promises and proofs, and for code an fn that gives a view of the value.
// So all that is claimed of its value is proved once, and a proof knows as much of
// it as of any def. The value is worked out when the program is built, and lies in
// it.

type constant struct {
	mod   *module
	name  string
	is    *core.Expr
	typed *core.Type // that the text gives it, or nil
	means *core.Type // what promises take it for
	runs  *core.Type // as code stores it
	def   *core.Def
	fn    *core.Fn
	busy  bool // while its type is looked for
}

// kindOf names the type of a constant in its declaration, which may be one that the
// text does not say.
const kindOf = "const'"

func (k *constant) decl(t *core.Type) decl {
	return decl{mod: k.mod, pos: k.is.Pos, with: map[string]*core.Type{kindOf: t}}
}

func (k *constant) full() string { return k.mod.full(k.name) }

// apartFromConstants refuses a constant with the name of something that is called.
func (c *checker) apartFromConstants(m *module) {
	for _, n := range slices.Sorted(maps.Keys(m.made)) {
		if full := m.full(n); c.defs[full] != nil || c.specs[full] != nil || c.fns[full] != nil {
			core.Fail(m.consts[n].Pos, "duplicate", "%s is declared twice, as a constant and as a function", n)
		}
	}
}

// typeOfConstant finds the type of a constant from its value, if the text does not
// say it.
func (c *checker) typeOfConstant(k *constant, machine bool) *core.Type {
	if k.busy {
		core.Fail(k.is.Pos, "constant", "%s is made from itself", core.ConstantNamed(k.name))
	}
	k.busy = true
	defer func() { k.busy = false }()
	var t *core.Type
	c.in(context{mod: k.mod}, func() {
		if k.typed != nil {
			if t = k.typed; !machine {
				t = meant(t)
			}
			t = c.resolve(k.is.Pos, t, machine)
			return
		}
		c.shadow(func() {
			c.begin(nil, k.is.Pos)
			if machine {
				c.fnc = &core.Fn{Result: nothing, Locals: map[string]core.Param{}, Constant: true}
			}
			t = c.kind(k.is, machine)
		})
	})
	if machine {
		t = c.owning(k.is.Pos, t)
	}
	return t
}

// owning gives the type of a value that has what t only looks at.
func (c *checker) owning(pos core.Pos, t *core.Type) *core.Type {
	m := c.made[t.Name]
	switch {
	case t.IsSeq():
		return &core.Type{Kind: core.Vec, Elem: c.owning(pos, t.Elem)}
	case t.Kind == core.Lent:
		return c.owning(pos, t.Elem)
	case t.Kind == core.Named && m.of != nil && !m.of.nameless && len(m.args) > 0:
		args := make([]*core.Type, len(m.args))
		for i, a := range m.args {
			args[i] = c.owning(pos, a)
		}
		return c.instance(pos, m.of, args, true)
	}
	return t
}

// meaningOf gives the def of a constant.
func (c *checker) meaningOf(k *constant) *core.Def {
	if k.def != nil {
		return k.def
	}
	k.means = c.typeOfConstant(k, false)
	d := &defDecl{decl: k.decl(k.means), Def: &core.Def{Pos: k.is.Pos, Name: k.name, Result: named(kindOf), ResultName: "result", Body: k.is, Ghost: !promising(k.is.Pos)}}
	k.def = c.def(d, nil)
	k.def.Constant = true
	return k.def
}

// codeOf gives the function that code reads a constant with.
func (c *checker) codeOf(k *constant) *core.Fn {
	if k.fn != nil {
		return k.fn
	}
	k.runs = c.typeOfConstant(k, true)
	c.lies(k.is.Pos, k.name, k.runs)
	means := node(core.Call, k.is.Pos)
	means.Name, means.Index, means.Echo = c.meaningOf(k).Name, resolved, true
	f := &fnDecl{decl: k.decl(c.lent(k.runs, true)), Fn: &core.Fn{Pos: k.is.Pos, Name: k.name, Result: named(kindOf)}}
	if !c.prog.Owns(k.runs) {
		f.with[kindOf] = k.runs // it is copied as fast as looked at
	}
	f.Ensures = []*core.Expr{node(core.Eq, k.is.Pos, variableAt(k.is.Pos, "result"), means)}
	f.Body = []*core.Stmt{{Kind: core.Return, Pos: k.is.Pos, Expr: k.is}}
	k.fn = c.fn(f, nil)
	k.fn.Constant, k.fn.Result = true, f.with[kindOf] // which is no type parameter
	return k.fn
}

// gives puts the value of a constant in the place of its name.
func (c *checker) gives(e *core.Expr, k *constant, machine bool) {
	call := core.Expr{Kind: core.Call, Pos: e.Pos, Index: resolved}
	if !machine {
		call.Name = c.meaningOf(k).Name
		*e = call
		return
	}
	f := c.reads(e, k)
	if f.Result.IsView() && c.fnc != nil && c.fnc.Constant {
		// One constant holds a copy of what is in another one.
		call = *e
		*e = *node(core.Method, e.Pos, &call)
		e.Name = "clone"
	}
}

// reads makes e the call that code reads a constant with.
func (c *checker) reads(e *core.Expr, k *constant) *core.Fn {
	f := c.codeOf(k)
	*e = core.Expr{Kind: core.Call, Pos: e.Pos, Index: resolved, Name: f.Name}
	return f
}

// constant says that e is the value of a constant, which is always there.
func (c *checker) constant(e *core.Expr) bool {
	f := c.prog.Fn(e.Name)
	return e.Kind == core.Call && f != nil && f.Constant
}

// lasting checks the value of a constant, which has the type of what gives.
func (c *checker) lasting(e *core.Expr, gives *core.Type) *core.Expr {
	t := gives
	switch gives.Kind {
	case core.Slice:
		t = &core.Type{Kind: core.Vec, Elem: gives.Elem}
	case core.Lent:
		t = gives.Elem
	}
	if t != gives {
		e = c.ownPart(e)
	}
	e = c.outermost(e, t)
	if t == gives {
		return e
	}
	return &core.Expr{Kind: core.Borrow, Pos: e.Pos, Type: gives, Args: []*core.Expr{e}}
}

// ownPart copies what is only a part of another constant.
func (c *checker) ownPart(e *core.Expr) *core.Expr {
	c.named(e, true)
	switch e.Kind {
	case core.Field, core.Index, core.SliceOf:
		return own(e)
	case core.Cond:
		e.Args[1], e.Args[2] = c.ownPart(e.Args[1]), c.ownPart(e.Args[2])
	}
	return e
}

// lies requires that values of a type can lie in a program, where nobody changes them
// or gives them up. What they hold is known once all types are.
func (c *checker) lies(pos core.Pos, name string, t *core.Type) {
	c.later(func() {
		why := ""
		switch {
		case c.prog.Views(t):
			why = "looks into memory that something else owns"
		case c.prog.Ends(t):
			why = "has an end of a channel"
		case c.prog.Atomic(t):
			why = "has an Atomic, whose value changes"
		case c.prog.Single(t):
			why = "is closed when its owner gives it up"
		case c.prog.Holds(t, func(t *core.Type) bool { return t.Kind == core.Named && c.prog.Type(t.Name).Shared }):
			why = "has a Shared, which counts its owners"
		case c.prog.Partial(t):
			why = "has a field that only proofs know"
		}
		if why != "" {
			core.Fail(pos, "constant", "%s cannot be a %s, which %s", core.ConstantNamed(name), t, why)
		}
	})
}

// unusedConstants makes the constants of the module at hand that nothing uses. One
// that promises or proofs use, or with a number that no code can store, may be for
// these alone.
func (c *checker) unusedConstants(m *module) {
	for _, n := range slices.Sorted(maps.Keys(m.made)) {
		k := m.made[n]
		c.at = context{mod: m}
		spoken := k.def != nil
		if !spoken && k.fn == nil {
			c.seek(c.meaningOf(k).Name)
		}
		if k.fn != nil {
			continue
		}
		var bad *core.Diagnostic
		func() {
			defer core.Catch(&bad)
			c.shadow(func() { c.typeOfConstant(k, true) })
		}()
		if bad == nil {
			c.codeOf(k)
		} else if !spoken && bad.Code != "overflow" {
			panic(bad)
		}
	}
}

// fixed requires that constants only compute.
func (c *checker) fixed() {
	for _, f := range c.prog.Fns {
		if f.Constant && (!c.prog.Sure(f) || c.prog.Varies(f) || f.Acts != core.Quiet) {
			core.Fail(f.Pos, "effect", "%s is worked out when the program is built, so it cannot use the system, a channel, a coroutine or an Atomic", core.ConstantNamed(f.Name))
		}
	}
}

// fromItself refuses a constant that a function which it calls needs.
func fromItself(pos core.Pos, name string, group map[string]int, calls map[string][]string) {
	for _, n := range calls[name] {
		if g, ok := group[n]; ok && g == group[name] {
			if n == name {
				core.Fail(pos, "constant", "%s is made from itself", core.ConstantNamed(name))
			}
			core.Fail(pos, "constant", "%s is made from itself, by way of %s", core.ConstantNamed(name), strings.TrimPrefix(core.ConstantNamed(n), "the constant "))
		}
	}
}
