package frontend

import (
	"cmp"
	"maps"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// What a type of the language offers has the name of the type ahead of it, as Map.Entry(k, v), or
// stands behind a value, as m.has(k). Whoever leaves the type out is told how to write it, and
// where only one can be meant, reading goes on with that.

// isBare says that e names something of which this module knows nothing.
func (c *checker) isBare(e *core.Expr) bool {
	if e.Kind != core.Call && !(e.Kind == core.Var && capital(e.Name)) || e.Index != 0 || e.Pos.Made != 0 || strings.ContainsAny(e.Name, ".'[") || c.scope[e.Name] != nil {
		return false
	}
	if c.at.mod.pkg == nil || c.at.mod.ofLanguage(e.Name) != nil || compiled[e.Name] != "" {
		return false
	}
	full := c.at.mod.full(e.Name)
	return c.defs[full] == nil && c.specs[full] == nil && c.fns[full] == nil && c.types[full] == nil &&
		c.variants[full] == (variantRef{}) && c.variants[full+stored] == (variantRef{}) &&
		c.at.mod.consts[e.Name] == nil && c.at.mod.made[e.Name] == nil &&
		!slices.ContainsFunc(c.leftOut(), func(l lost) bool { return l.name == e.Name })
}

// homesWith finds the types whose homes offer a name to everybody, and of these the ones on whose
// values it is called.
func (c *checker) homesWith(name string) (words []string, methods map[string]bool) {
	methods = map[string]bool{}
	for _, word := range slices.Sorted(maps.Keys(homes)) {
		if word == core.EffectsName {
			continue
		}
		for _, m := range c.home(word) {
			if m.open[name] || m.cases[name] != "" && m.open[m.cases[name]] {
				if words = append(words, word); m.offers(name) != nil {
					methods[word] = m.offers(name).method(word)
				}
				break
			}
		}
	}
	for _, word := range slices.Sorted(maps.Keys(tables)) {
		m := c.mods[tables[word]]
		if m == nil || c.at.mod.hasOwn(word) {
			continue
		}
		if _, method := m.open[word+"."+name]; method {
			words = append(words, word)
			methods[word] = true
		} else if m.open[name] {
			words = append(words, word)
		}
	}
	return words, methods
}

// withType puts what a type offers in the place of a name without the type.
func (c *checker) withType(e *core.Expr) {
	if !c.isBare(e) {
		return
	}
	words, methods := c.homesWith(e.Name)
	if e.Kind == core.Var || len(e.Args) == 0 { // there is no value to call it on
		words = slices.DeleteFunc(words, func(w string) bool { return methods[w] })
	}
	if len(words) == 0 {
		return
	}
	text := c.at.mod.textAt(e.Pos)
	var ways []string
	for _, word := range words {
		way := word + "." + cmp.Or(text, e.Name+"(...)")
		if methods[word] {
			way = cmp.Or(c.at.mod.behindFirst(e.Pos), "x."+e.Name+"(...)")
		}
		if !slices.Contains(ways, way) {
			ways = append(ways, way)
		}
	}
	what := "fn"
	if capital(e.Name) {
		what = "constructor"
	}
	const says = "there is no %s named %s; write %s"
	if len(ways) > 1 {
		core.Fail(e.Pos, "unknown-name", says, what, e.Name, strings.Join(ways, " or "))
	}
	c.notes(e.Pos, "unknown-name", says, what, e.Name, ways[0])
	switch {
	case e.Kind == core.Var:
		e.Kind, e.Args = core.Field, []*core.Expr{variableAt(e.Pos, words[0])}
	case methods[words[0]]:
		e.Kind = core.Method
	default:
		e.Kind, e.Args = core.Method, append([]*core.Expr{variableAt(e.Pos, words[0])}, e.Args...)
	}
}

// ofItsType says how to write a type or a value that a home offers.
func (c *checker) ofItsType(name string) string {
	if !capital(name) || strings.ContainsAny(name, ".'[") || c.at.mod.pkg == nil {
		return ""
	}
	words, _ := c.homesWith(name)
	for i := range words {
		words[i] += "." + name
	}
	if len(words) == 0 {
		return ""
	}
	return "; write " + strings.Join(words, " or ")
}

// behindFirst writes a call such as has(m, k) as m.has(k), or gives "" if it cannot tell.
func (m *module) behindFirst(pos core.Pos) string {
	toks, at := m.words(pos)
	if toks == nil || toks[at+1].text != "(" {
		return ""
	}
	end := bracketEnd(toks, at+1)
	if end < 0 {
		return ""
	}
	args := parted(toks[at+2 : end])
	if len(args) == 0 {
		return ""
	}
	return on(args[0]) + "." + toks[at].text + "(" + strings.Join(args[1:], ", ") + ")"
}

// mayLackType has the homes read that offer such a name, where somebody looks for all mistakes.
func (p *parser) mayLackType(t token) {
	if p.src.mistakes != nil && !strings.Contains(t.text, ".") {
		p.mayAsk(t)
	}
}

// leftOut has the names of what the package declares and what a mistake keeps from being there.
func (c *checker) leftOut() []lost {
	if c.mistakes != nil {
		return c.mistakes.lost
	}
	return c.absent
}
