package frontend

import (
	"maps"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// receiver is a type as a module writes it. Its zero value stands for one that is not known.
type receiver struct {
	mod *module
	typ *core.Type
}

// receivers has the types of the names in a function that are known before its code is
// checked: those of its parameters, and of what they give.
type receivers map[string]receiver

func receiversOf(m *module, f *fnDecl) receivers {
	out := receivers{}
	for _, p := range f.Params {
		out[p.Name] = receiver{m, p.Type}
	}
	return out
}

// within gives the names that hold in the ith argument of e, where others may be bound.
func (s receivers) within(c *checker, m *module, e *core.Expr, i int) receivers {
	bound := 0
	switch e.Kind {
	case core.LetIn, core.All, core.Any, core.Total, core.Each:
		if bound = 1; e.Index == core.Filtered && (e.Kind == core.Total || e.Kind == core.Each) {
			bound = 2
		}
	}
	if i < len(e.Args)-bound {
		return s
	}
	in := s.without(e.Name)
	if e.Kind == core.LetIn && e.Index == 0 {
		in[e.Name] = c.typeAhead(m, s, e.Args[0])
	} else if e.Kind != core.LetIn && len(e.Args) == bound+1 { // it goes over a list
		in[e.Name] = c.typeAhead(m, s, e.Args[0]).element()
	}
	return in
}

// inArm gives the names that hold in an arm of e. Those of a case have the types of its fields.
func (s receivers) inArm(c *checker, m *module, e *core.Expr, a *core.Arm) receivers {
	if a.Pattern != nil {
		return nil
	}
	in := s.without(a.Binds...)
	if e.Kind != core.Case {
		return in
	}
	of := c.typeAhead(m, s, e.Args[0])
	for i, name := range a.Binds {
		in[name] = c.partAhead(of, a.Name, i)
	}
	return in
}

// partAhead gives the type of the nth field that a value of a type has in a case.
func (c *checker) partAhead(of receiver, name string, n int) receiver {
	if part := of.outcome(name); part != nil {
		return receiver{of.mod, part}
	}
	e := c.simple(of)
	if e == nil || e.logic == nil || len(e.params) > 0 {
		return receiver{}
	}
	for _, v := range e.logic.Logic {
		if v.Name == name[strings.LastIndexByte(name, '.')+1:] && n < len(v.Fields) {
			return receiver{e.logic.mod, v.Fields[n].Type}
		}
	}
	return receiver{}
}

// outcome gives the type of what an Option or a Result has in a case or in a field.
func (s receiver) outcome(name string) *core.Type {
	if s.typ == nil || s.typ.Kind != core.Named || !owned[s.typ.Name] {
		return nil
	}
	switch args := s.typ.Args; {
	case s.typ.Name == optionType && len(args) == 1 && slices.Contains([]string{"Some", passes, "value"}, name):
		return args[0]
	case s.typ.Name == resultType && len(args) == 2 && slices.Contains([]string{"Ok", passes, "value"}, name):
		return args[0]
	case s.typ.Name == resultType && len(args) == 2 && slices.Contains([]string{"Err", replaces, fails, "why"}, name):
		return args[1]
	}
	return nil
}

// element is the type of what a list holds.
func (s receiver) element() receiver {
	if s.typ == nil || s.typ == anyList || !s.typ.IsSeq() {
		return receiver{}
	}
	return receiver{s.mod, s.typ.Elem}
}

func (s receivers) without(names ...string) receivers {
	out := receivers{}
	maps.Copy(out, s)
	for _, n := range names {
		delete(out, n)
	}
	return out
}

// simple finds the declaration of a type that has no type arguments.
func (c *checker) simple(s receiver) *typeEntry {
	if s.typ == nil || s.typ.Kind != core.Named || len(s.typ.Args) > 0 || builtinTypes[s.typ.Name] != nil {
		return nil
	}
	return c.types[strings.TrimSuffix(s.mod.full(s.typ.Name), stored)]
}

// typeAhead gives the type of an expression, as far as the declarations alone tell it.
func (c *checker) typeAhead(m *module, in receivers, e *core.Expr) receiver {
	switch e.Kind {
	case core.Var:
		return in[e.Name]
	case core.SliceOf, core.ListOf, core.Each:
		return receiver{m, anyList}
	case core.Index:
		return c.typeAhead(m, in, e.Args[0]).element()
	case core.Add:
		return c.typeAhead(m, in, e.Args[0])
	case core.Cond:
		return c.typeAhead(m, in, e.Args[1])
	case core.Field:
		t := c.typeAhead(m, in, e.Args[0])
		if isString(t.typ) && e.Name == "bytes" {
			return receiver{m, anyList}
		}
		if part := t.outcome(e.Name); part != nil {
			return receiver{t.mod, part}
		}
		of := c.simple(t)
		if of == nil || of.logic == nil || len(of.params) > 0 || len(of.logic.Logic) != 1 {
			return receiver{}
		}
		fields := of.logic.Logic[0].Fields
		if i := slices.IndexFunc(fields, func(p core.Param) bool { return p.Name == e.Name }); i >= 0 {
			return receiver{of.logic.mod, fields[i].Type}
		}
	case core.Call:
		if in[e.Name].typ == nil {
			return c.resultOf(m.full(e.Name))
		}
	case core.Method:
		if d := c.homeAhead(c.typeAhead(m, in, e.Args[0]).typ, e.Name); d != nil {
			return receiver{m, d.Result}
		}
		if of := c.simple(c.typeAhead(m, in, e.Args[0])); of != nil {
			return c.resultOf(of.name + "." + e.Name)
		}
	}
	return receiver{}
}

// resultOf is the type of what a function without type parameters gives.
func (c *checker) resultOf(full string) receiver {
	if f := c.fns[full]; f != nil && len(f.params) == 0 {
		return receiver{f.mod, f.Result}
	}
	return receiver{}
}

// anyList stands for a list of which the elements do not matter here.
var anyList = &core.Type{Kind: core.List, Elem: &core.Type{Kind: core.Int, Octet: true}}

// ofTypeAhead finds what TYPE.NAME(...) calls, as int.parse(s), whatever has a method of
// that name.
func (c *checker) ofTypeAhead(in receivers, e *core.Expr) (*module, *offer) {
	of := e.Args[0]
	if of.Kind != core.Var || in[of.Name].typ != nil {
		return nil, nil
	}
	if m, o := c.atHomeOf(of.Name, e.Name); o != nil && !o.method(of.Name) {
		return m, o
	}
	return nil, nil
}

// homeAhead finds what promises know of a method that a list or a string has.
func (c *checker) homeAhead(t *core.Type, name string) *core.Def {
	word := ""
	switch {
	case t == nil:
	case isString(t):
		word = stringType + "." + name
	case t.IsSeq():
		for _, of := range []string{core.EffectsName, bytesWord, listWord} {
			if m, o := c.atHomeOf(of, name); o != nil && word == "" {
				word = m.full(name)
			}
		}
	}
	if d := c.defs[word]; d != nil {
		return d.Def
	}
	return nil
}

// meets gives the modules whose types a value in m can have. What a type of the language
// can do speaks of no type of the modules that its home uses, so nobody meets those by it.
// Only the effects are files too.
func (m *module) meets() map[*module]bool {
	out := map[*module]bool{m: true}
	for next := []*module{m}; len(next) > 0; next = next[1:] {
		if of := next[0]; of == m || of.path == effectsPath || TypeAt(of.path) == "" {
			for _, used := range of.seen {
				if !out[used] {
					out[used] = true
					next = append(next, used)
				}
			}
		}
	}
	return out
}
