package frontend

import (
	"slices"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/std"
)

// What makes an operator or f"{x}" work for a type of a program, and min and max, belong to the
// language, so they are written without a use line. The module that has them is used by
// each one that writes such a name.
//
// What such a name means is settled for a module as a whole, by its declarations alone: if
// it declares a function, a type or an interface of that name, its own is meant
// everywhere, and else that of the language. No type has a say in it, so code for any T
// means the same for each T. And an interface is its declaration and not its name, so what
// was proved with one never counts for another.
const (
	operatorsPath = "std/builtin/operators"
	operatorsUse  = homeUse + operatorsPath
)

// operatorNames has what programs can write of it.
var operatorNames = map[string]bool{
	"Ordered": true, "Plus": true, "Minus": true, "Times": true, "Divide": true, "FloorDivide": true, "Remainder": true, "Negative": true, "Written": true,
	"min": true, "max": true,
}

// mayMean notes a name that may be one of the language.
func (p *parser) mayMean(t token) {
	if operatorNames[t.text] && !p.src.is(operatorsPath) {
		p.src.uses[operatorsUse] = token{text: operatorsPath, pos: t.pos}
	}
}

// interfacePath reads a name where only an interface can stand.
func (p *parser) interfacePath() token {
	t := p.path()
	p.mayMean(t)
	if of, name, ok := cutLast(t.text); ok {
		if was, gone := p.src.former[of]; gone {
			if now, known := std.Now(was.text, name); known {
				core.Fail(t.pos, "unknown-name", "%s is %s now, which needs no use line; saru fmt changes it by itself", t.text, now.New)
			}
		}
	}
	return t
}

// ofLanguage gives the module that has a name of the language, if m means that by it. The
// case of a type, as in type Token = Plus | Minus, is a value and never stands where an
// interface does, so it takes nothing away.
func (m *module) ofLanguage(name string) *module {
	own := m.seen[operatorsUse]
	if own == nil || !operatorNames[name] || m.hasOfItsOwn(name) {
		return nil
	}
	return own
}

// hasOfItsOwn says that m declares a name of the language itself. Once all of its files are
// joined, the answer stays, and much asks for it.
func (m *module) hasOfItsOwn(name string) bool {
	has, known := m.ownNames[name]
	if !known {
		has = m.declares(name) || slices.ContainsFunc(m.defs, func(d *defDecl) bool { return d.Name == name }) || slices.ContainsFunc(m.specs, func(s *specDecl) bool { return s.Name == name })
		if m.ownNames != nil {
			m.ownNames[name] = has
		}
	}
	return has
}
