package frontend

import (
	"cmp"
	"maps"
	"slices"
	"strings"
	"sync"

	"github.com/saru-lang/saru/pkg/core"
)

// What a type of the language can do is in a module of the library, its home. Nobody
// writes a use line for it:
//
//	xs.sort()               a method: a function of the home that takes a list first
//	List.sortIsSorted(xs)   anything else that the home offers, such as a law
//
// Both are calls of a function with one full name, so nothing after the checker knows
// of this, and a claim that was proved for every T is one about that function.
//
// Which function a name means must not depend on what T is. Code for any T is proved
// once, but its text is looked at again for each T that it is used with, and there a
// List[T] may be bytes, or the entries of a Map. So a name that List and one of these
// have both is refused in the library, unless T can never be that. apartHomes shows it.

// homeUse stands, with a path behind it, for a home.
const homeUse = "}"

const bytesWord = "bytes"

// homes has the modules that say what the types of the language can do. A home can have
// several, and only those are loaded of which the program names something. So what few
// programs use and needs much, as coroutines, costs nobody else anything.
var homes = map[string][]string{
	listWord:  {"std/builtin/list", "std/builtin/list/parallel"},
	bytesWord: {"std/builtin/bytes", "std/builtin/bytes/utf8", "std/builtin/bytes/quote"},
	"int":     {formatPath},
	"f64":     {"std/builtin/f64"},
	"bool":    {"std/builtin/bool"},
	// To promises, what a function did outside is a list of what this module describes.
	core.EffectsName: {effectsPath},
	// The module that declares the two has what goes with every program. These have the
	// tables of Unicode.
	stringType: {"std/builtin/string/letters"},
	charType:   {"std/builtin/char"},
}

// HomeAt gives the type of the language whose home is the module at a path, or "".
func HomeAt(path string) string {
	for word, parts := range homes {
		if slices.Contains(parts, path) {
			return word
		}
	}
	return ""
}

// TypeAt gives the type of the language that has what the module at a path declares, or "".
// It is HomeAt but for the module that declares string and char, which goes with every
// program.
func TypeAt(path string) string {
	if path == stringPath {
		return stringType
	}
	for word, at := range tables {
		if path == at {
			return word
		}
	}
	if word := compiledAt(path); word != "" {
		return word
	}
	return HomeAt(path)
}

// home gives the modules of a type of the language that the program has a use for.
func (c *checker) home(word string) (out []*module) {
	for _, path := range homes[word] {
		if m := c.mods[path]; m != nil {
			out = append(out, m)
		}
	}
	return out
}

// atHomeOf finds what the home of a type has under a name.
func (c *checker) atHomeOf(word, name string) (*module, *offer) {
	for _, m := range c.home(word) {
		if o := m.offers(name); o != nil {
			return m, o
		}
	}
	return nil, nil
}

// homeWith finds the module of a home that declares a name of any kind.
func (c *checker) homeWith(word, name string) *module {
	for _, m := range c.home(word) {
		if _, ok := m.open[name]; ok || m.cases[name] != "" {
			return m
		}
	}
	return nil
}

// declaredFor says that the module of a type of the language offers a name for its values.
func (c *checker) declaredFor(word, name string) bool {
	if m := c.mods[tables[word]]; m != nil && tables[word] != "" {
		return m.open[name]
	}
	return homes[word] != nil && c.homeWith(word, name) != nil
}

// atHome says that m is a home of the library. It is there for one name, or for none if the
// name was a method of another type, so not even its types are looked at before one is used.
func (m *module) atHome() bool { return m.shown && HomeAt(m.path) != "" }

// sparing says that only what the program uses of the functions and promises of a module is
// looked at, as the library was checked and proved as a whole before.
func (c *checker) sparing(m *module) bool { return m.shown && !m.whole() }

// whole says that operators and steps mean what m has, so that nothing names it.
func (m *module) whole() bool { return m.path == bitsPath || m.path == coroutinesPath }

// mayAsk notes a word behind a dot that may be what a home offers.
func (p *parser) mayAsk(t token) {
	if _, ok := p.src.asked[t.text]; !ok {
		p.src.asked[t.text] = t.pos
	}
}

// needsHomes has a module use the homes of which it may name something. Nothing is known
// of types yet, so it goes by the name alone, and reading a home for nothing is no harm.
func (m *module) needsHomes(lib Library) {
	if len(m.asked) == 0 {
		return
	}
	for _, name := range []string{"before", "oneWay", "leadsOn", "decides"} { // methods of an order
		if pos, ok := m.asked[name]; ok {
			m.uses[operatorsUse] = token{text: operatorsPath, pos: pos}
		}
	}
	for _, parts := range homes {
		for _, path := range parts {
			if m.is(path) || path == effectsPath { // which the word itself asks for
				continue
			}
			for _, name := range declaredBy(lib(path)[path+"/"+specFile]) {
				if pos, ok := m.asked[name]; ok {
					m.uses[homeUse+path] = token{text: path, pos: pos}
				}
			}
		}
	}
}

// everDeclared has what declaredBy found, by the text of a spec.sa. A process asks for that of
// each home once for each module that it loads.
var everDeclared sync.Map // of string to []string

// declaredBy gives the names that a spec.sa of a home declares, in the order of the text.
// Every program gets the same list, so nobody may change it.
func declaredBy(spec string) []string {
	if found, ok := everDeclared.Load(spec); ok {
		return found.([]string)
	}
	found, _ := everDeclared.LoadOrStore(spec, namesIn(spec))
	return found.([]string)
}

func namesIn(spec string) (out []string) {
	for line := range strings.Lines(spec) {
		out = append(out, declaredIn(line)...)
	}
	return out
}

// declaredIn gives the names that a line of spec.sa declares, with the cases of a type.
func declaredIn(line string) []string {
	words := strings.Fields(line)
	for len(words) > 1 && (words[0] == "pub" || words[0] == opaque) {
		words = words[1:]
	}
	if len(words) < 2 || line[0] == ' ' || !slices.Contains([]string{"fn", "law", "type", "const"}, words[0]) {
		return nil
	}
	out := []string{words[1][:strings.IndexAny(words[1]+"(", "[(:=")]}
	if _, cases, ok := strings.Cut(line, "="); ok && words[0] == "type" {
		for c := range strings.SplitSeq(cases, "|") {
			c, _, _ = strings.Cut(strings.TrimSpace(c), "(")
			out = append(out, c)
		}
	}
	return out
}

// offer is a function or a law of a home.
type offer struct {
	first  *core.Type // what it takes first, as it is written
	takes  int
	params []typeParam
	pos    core.Pos
	law    bool
}

// offers finds a function or a law that a home declares, also one without pub.
func (m *module) offers(name string) *offer {
	of := func(d decl, ps []core.Param, law bool) *offer {
		o := &offer{takes: len(ps), params: d.params, pos: d.pos, law: law}
		if len(ps) > 0 {
			o.first = ps[0].Type
		}
		return o
	}
	for _, s := range m.specs {
		if s.Name == name {
			return of(s.decl, s.Params, s.Law)
		}
	}
	for _, f := range slices.Concat(m.contracts, m.fns) {
		if f.Name == name {
			return of(f.decl, f.Params, f.Proof)
		}
	}
	for _, d := range m.defs {
		if d.Name == name {
			return of(d.decl, d.Params, false)
		}
	}
	return nil
}

// method says that a value of the type word is what the function is called on.
func (o *offer) method(word string) bool {
	if t := o.first; o.law || t == nil {
		return false
	} else if word == bytesWord {
		return isBytes(t) || t.Name == bytesWord
	} else if word == listWord {
		return t.IsSeq()
	} else if word == core.EffectsName {
		return t.IsSeq() && t.Elem.Kind == core.Named && t.Elem.Name == effectType
	} else {
		return slices.Contains(homesOf(t), word) || t.Name == word
	}
}

// homesOf gives the types whose methods a value of type t has: bytes can do all that a
// list can.
func homesOf(t *core.Type) []string {
	switch {
	case isBytes(t):
		return []string{bytesWord, listWord}
	case t.IsSeq() && t.Elem.Kind == core.Named && t.Elem.Name == core.EffectsName+"."+effectType:
		return []string{core.EffectsName, listWord}
	case t.IsSeq():
		return []string{listWord}
	case t.IsInt():
		return []string{"int"}
	case t.Kind == core.Float:
		return []string{"f64"}
	case t.Kind == core.Bool:
		return []string{"bool"}
	case isString(t):
		return []string{stringType}
	case isChar(t):
		return []string{charType}
	}
	return nil
}

// atHome finds the function that a call of a method on a value of type t is, and gives
// its full name, or "".
func (c *checker) atHome(e *core.Expr, t *core.Type, code bool) string {
	if commonly(e) {
		return ""
	}
	words := homesOf(t)
	if m := c.mods[effectsPath]; m != nil && t.IsSeq() && t.Elem.Kind == core.Named && t.Elem.Name == m.full(effectType) {
		words = []string{core.EffectsName, listWord} // the name is another one while effects itself is looked at
	}
	for _, word := range words {
		m, o := c.atHomeOf(word, e.Name)
		if o == nil {
			continue
		}
		c.here = e.Pos
		if c.shown(m, e.Name); !o.method(word) {
			what := "a function"
			if o.law {
				what = "a law"
			}
			c.aheadOfHome(e)
			proposed := cmp.Or(c.at.mod.aheadOf(e.Pos, word), word+"."+e.Name+"(...)")
			if o.law {
				core.Fail(e.Pos, "unknown-name", "%s is %s of %s and no method: write %s", e.Name, what, word, proposed)
			}
			c.notes(e.Pos, "unknown-name", "%s is %s of %s and no method: write %s", e.Name, what, word, proposed)
		}
		if code {
			c.callable(m, e.Name)
		}
		return m.full(e.Name)
	}
	return ""
}

// ofHome finds what TYPE.NAME(...) means, if the home of the type has it. What is a
// method is called on a value, so that there is one way to write it.
func (c *checker) ofHome(e *core.Expr, word string) (string, bool) {
	_, o := c.atHomeOf(word, e.Name)
	if o == nil {
		return word + "." + e.Name, c.homeWith(word, e.Name) != nil
	}
	if o.method(word) && word == core.EffectsName {
		return "", false // it is called on the list, which has this name
	}
	return word + "." + e.Name, true
}

// meansAtHome turns a call of a method in promises and proofs into one of the function.
func (c *checker) meansAtHome(e *core.Expr, t *core.Type) bool {
	name := c.atHome(e, t, false)
	if name != "" {
		e.Kind, e.Name, e.Index = core.Call, name, spelled
	}
	return name != ""
}

// obscures refuses a method of what a value stands for if the type of the value has one with
// this name, which promises do not know: a reader would take the one for the other.
func (c *checker) obscures(e *core.Expr, t *core.Type) {
	m := c.made[t.Name].of
	if t.Kind != core.Named || m == nil || m.nameless || textTypes[t.Name] || c.methodOf(m, e.Name) == nil {
		return
	}
	if to := c.stands(t); len(homesOf(to)) > 0 && c.offeredAtHome(to, e.Name) {
		core.Fail(e.Pos, "unknown-name", "to promises and proofs, a %s is a %s, whose %s is another one than that of %s; to use it, name the value first, as in xs: %s = ...", t, to, e.Name, t, to)
	}
}

func (c *checker) offeredAtHome(t *core.Type, name string) bool {
	return slices.ContainsFunc(homesOf(t), func(word string) bool {
		_, o := c.atHomeOf(word, name)
		return o != nil
	})
}

// noText says that a string has no method because it is no list. Its bytes have one, and
// whoever wants that one says so: to turn round the bytes of a text gives no text.
func (c *checker) noText(e *core.Expr, t *core.Type) {
	open := slices.ContainsFunc(append(c.home(bytesWord), c.home(listWord)...), func(m *module) bool { return m.open[e.Name] })
	if open && isString(t) && c.offeredAtHome(text, e.Name) {
		core.Fail(e.Pos, "unknown-name", "a string has no method %s; its bytes have, as in s.bytes.%s(...)", e.Name, e.Name)
	}
}

// Homes gives the modules of the library that say what a type of the language can do, or
// none if there is no such type.
func Homes(word string) []string {
	switch {
	case textTypes[word]:
		return append([]string{stringPath}, homes[word]...)
	case operatorNames[word]:
		return []string{operatorsPath}
	case tables[word] != "":
		return []string{tables[word]}
	case compiled[word] != "":
		return []string{compiled[word]}
	}
	return homes[word]
}

// apartHomes refuses a method in the home of a type if a value that has it could have
// another one with the same name.
func (c *checker) apartHomes() {
	for _, word := range slices.Sorted(maps.Keys(homes)) {
		for _, m := range c.home(word) {
			for _, name := range slices.Sorted(maps.Keys(m.open)) {
				if o := m.offers(name); o != nil && o.method(word) {
					c.apartAtHome(word, m, name, o)
				}
			}
		}
	}
}

func (c *checker) apartAtHome(word string, m *module, name string, o *offer) {
	twice := func(who string) {
		core.Fail(o.pos, "duplicate", "%s cannot be a method of %s, because %s has one of this name: what it means would depend on the type at hand", name, word, who)
	}
	if n, every := everyValue[name]; builtins[name] && !(every && o.takes != n) {
		twice("every list")
	}
	if c.lentBy(word+"."+name, m) {
		twice("another module says that " + word)
	}
	if word != listWord {
		return
	}
	if _, own := c.atHomeOf(bytesWord, name); (own != nil || c.lentBy(bytesWord+"."+name, m)) && c.reaches(o, m) {
		twice("bytes, which is a List[u8],")
	}
	if own, _ := c.atHomeOf(core.EffectsName, name); own != nil {
		twice("the list of effects")
	}
	if (tableMeans[name] || c.lentBy(mapType+"."+name, m)) && c.isAnyList(o) {
		twice("a Map, which promises see as the list of its entries,")
	}
}

// isAnyList says that a method of lists asks nothing of the elements. An entry of a Map
// implements no interface, as apartFromTexts shows.
func (c *checker) isAnyList(o *offer) bool {
	return slices.ContainsFunc(o.params, func(q typeParam) bool {
		return q.bound == nil && o.first.Elem.Kind == core.Named && q.name == o.first.Elem.Name
	})
}

// lentBy says that another module than m gives a type of the language a method.
func (c *checker) lentBy(name string, m *module) bool {
	f, d := c.fns[name], c.defs[name]
	return f != nil && f.mod != m || d != nil && d.mod != m
}

// awayFromHome says that a type of the language has a method from somewhere else than its home.
// b.replace(part, new) of the home of bytes and b.replace(new), which every value has,
// are told apart by it.
func (c *checker) awayFromHome(name string) bool {
	f := c.fns[name]
	return f != nil && (f.mod == nil || HomeAt(f.mod.path) == "")
}

// reaches says that bytes can be what a method of lists is called on.
func (c *checker) reaches(o *offer, m *module) bool {
	elem := o.first.Elem
	i := slices.IndexFunc(o.params, func(q typeParam) bool { return elem.Kind == core.Named && q.name == elem.Name })
	if i < 0 {
		return elem.Kind == core.U8 || elem.Octet
	}
	return o.params[i].bound == nil || c.meetsBound(m, o.params[i], octet)
}

// meetsBound says that a type implements what a type parameter asks for.
func (c *checker) meetsBound(m *module, q typeParam, t *core.Type) bool {
	bad := func() (bad *core.Diagnostic) {
		defer core.Catch(&bad)
		c.bounds(q.bound.pos, []typeParam{q}, []*core.Type{t}, context{mod: m})
		return nil
	}()
	return bad == nil
}
