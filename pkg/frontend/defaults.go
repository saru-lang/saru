package frontend

import (
	"slices"
	"strconv"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// A parameter can have a value for calls that do not give one. It is a constant of
// the module whose promise says it, and a call without the argument has it put in its
// place. So callers read it where they read what they have to give, and nothing after
// the frontend knows that it was left out.

// otherwise reads the value of a parameter of the function with a name.
func (p *parser) otherwise(of string, q *core.Param) {
	at := p.expect("=")
	e := p.expr()
	switch {
	case q.Mode == core.MutRef:
		core.Fail(at.pos, "syntax", "a call changes %s, so each call has to give one", q.Name)
	case q.Ghost:
		core.Fail(at.pos, "syntax", "%s is for proofs, so each call has to give one", q.Name)
	case strings.HasPrefix(q.Type.Name, hidden("")):
		core.Fail(at.pos, "syntax", "%s is a function, which each call has to give", q.Name)
	}
	if p.self != nil {
		of = p.self.Name + "." + of
	}
	name := of + core.OfParameter + q.Name
	if p.promises { // interfaces can ask for functions of one name
		name += "'" + strconv.Itoa(at.pos.Line)
	}
	generic := func(t *core.Type) bool {
		return slices.ContainsFunc(p.owner, func(g typeParam) bool { return speaks(t, g.name) }) || speaks(t, selfType)
	}
	if q.Default = e; !generic(q.Type) {
		p.src.consts[name], p.src.typed[name] = e, q.Type
	}
	if large := e.Kind == core.ListOf || e.Kind == core.Call; closed(e) && (generic(q.Type) || !large) {
		return
	}
	if generic(q.Type) {
		core.Fail(at.pos, "syntax", "the type of %s is known only when it is called, so its value can be a number, a text or a case such as None", q.Name)
	}
	q.Default = variableAt(e.Pos, p.src.path+apartBy+name)
	q.Default.Index = spelled
}

// apartBy stands between a module and the name of one of its constants.
const apartBy = "#"

// closed says that an expression means the same in every module.
func closed(e *core.Expr) bool {
	switch e.Kind {
	case core.Num, core.Real, core.Text, core.Neg, core.ListOf:
	case core.Truth:
		return !e.Settled()
	case core.Var, core.Call:
		if !owned[e.Name] || len(e.Targs) > 0 || len(e.Arms) > 0 {
			return false
		}
	default:
		return false
	}
	return !slices.ContainsFunc(e.Args, func(a *core.Expr) bool { return !closed(a) })
}

// inOrder requires that what a call may leave out stands behind all others, and that
// nobody but the one who promises a function says what it is.
func (f *fnDecl) inOrder() {
	first := slices.IndexFunc(f.Params, func(q core.Param) bool { return q.Default != nil })
	if first < 0 {
		return
	}
	q := f.Params[first]
	switch {
	case f.carries:
		core.Fail(q.Default.Pos, "syntax", "callers read in the promise what %s is if they do not give it, so its value stands there", q.Name)
	case f.lemma || f.Proof:
		core.Fail(q.Default.Pos, "syntax", "a proof is given all that it speaks of, so %s has no value of its own", q.Name)
	}
	for _, r := range f.Params[first:] {
		if r.Default == nil {
			core.Fail(f.Pos, "syntax", "a call can leave out %s, so it stands behind %s, which has to be given", q.Name, r.Name)
		}
	}
}

// leftOut puts the values of parameters in the place of arguments that a call does not
// give. It gives the name of one that has to be given.
func leftOut(e *core.Expr, out []*core.Expr, params []core.Param) (missing string) {
	for i, x := range out {
		if x != nil {
			continue
		}
		if params[i].Default == nil {
			return params[i].Name
		}
		if out[i] = placed(e, params[i]); out[i] != nil {
			continue
		}
		out[i] = duplicate(params[i].Default)
		visit(out[i], func(x *core.Expr) { x.Pos = e.Pos })
	}
	return ""
}

// valued gives the parameters of a method the values that an interface says for
// them. Whoever calls it may know no more than the interface.
func (c *checker) valued(m *module, name string, params []core.Param) []core.Param {
	of, method, ok := cutLast(name)
	if !ok {
		return params
	}
	e := c.types[m.full(of)]
	if e == nil {
		return params
	}
	out := params
	c.promises(e, func(i *interfaceDecl) {
		for _, f := range i.fns {
			if f.Name != method || f.Proof || len(f.Params) != len(params) {
				continue
			}
			for k, q := range f.Params {
				if q.Default == nil && params[k].Default == nil {
					continue
				}
				if params[k].Default != nil {
					core.Fail(params[k].Default.Pos, "signature", "%s asks for %s, so it says what %s is if a call does not give it", i.name, method, params[k].Name)
				}
				out = slices.Clone(out)
				out[k].Default = q.Default
			}
		}
	})
	return out
}
