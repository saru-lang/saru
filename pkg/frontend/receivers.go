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
	}
	return in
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
	case core.Field:
		of := c.simple(c.typeAhead(m, in, e.Args[0]))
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
