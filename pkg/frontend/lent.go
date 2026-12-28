package frontend

import (
	"slices"

	"github.com/saru-lang/saru/pkg/core"
)

// The library can give a type of the language, and one of another module, what an
// interface asks for:
//
//	impl int implements Coded:
//	impl List[T: Coded] implements Coded:
//	impl time.Time implements Coded:
//
// The methods are functions with the full name of the type ahead, as those of a
// declared type are, so nothing after the checker knows of this.
//
// A claim of a List[T] is proved once for all T. So these methods must be those of
// the list for every T that is ever given, and u8 cannot be one, as octets.go shows.

const listWord = "List"

// lends says that "impl" is followed by a type that the file does not declare and
// that may have type parameters.
func (p *parser) lends() bool {
	t := p.peek().text
	return textTypes[t] && !p.src.declaresText() || !p.src.mayDeclare(t) || t == listWord || t == optionType || p.ahead(1).text == "." ||
		p.src.form && tables[t] != "" && p.saysImplements()
}

// saysImplements says that "implements" stands behind the type parameters of an impl.
// Who only looks at the form of a file does not know which module it is of.
func (p *parser) saysImplements() bool {
	depth := 0
	for _, t := range p.toks[p.at:] {
		switch {
		case t.kind == 's' && t.text == "[":
			depth++
		case t.kind == 's' && t.text == "]":
			depth--
		case depth == 0 && t.text == "implements":
			return true
		case depth == 0 && (t.kind == 's' || t.newline):
			return false
		}
	}
	return false
}

func (p *parser) lend(at token) {
	t := p.next()
	if !p.src.std() {
		core.Fail(at.pos, "syntax", "only the standard library gives %s methods", t.text)
	}
	if p.accept(".") {
		t.text += "." + p.name().text
	}
	d := &typeDecl{decl: decl{mod: p.src, pos: t.pos}, TypeDecl: &core.TypeDecl{Pos: t.pos, Name: t.text}}
	d.params = p.typeParams()
	p.expect("implements")
	d.implements = []token{p.interfacePath()}
	p.inside(d.Name, d.params, func() {
		p.self = lentSelf(d.Name, d.params)
		p.block(at.col, func() {
			f := p.function()
			f.Self, f.Name = d.Name, d.Name+"."+f.Name
			p.src.fns = append(p.src.fns, f)
		})
	})
	p.src.extended = append(p.src.extended, d)
}

func lentSelf(name string, params []typeParam) *core.Type {
	self := named(name)
	for _, q := range params {
		self.Args = append(self.Args, named(q.name))
	}
	if name == listWord && len(self.Args) == 1 {
		return &core.Type{Kind: core.Vec, Elem: self.Args[0]}
	}
	return self
}

// extend notes what the library gives types beside their declarations.
func (c *checker) extend(mods []*module) {
	for _, m := range mods {
		for _, d := range m.extended {
			name := m.full(d.Name)
			if d.Name == mapType+".Entry" {
				core.Fail(d.Pos, "type", "an Entry of a Map cannot have these methods, because promises see a list of entries as the Map, which has its own")
			}
			e := c.types[name]
			if e == nil && (builtinTypes[d.Name] != nil || d.Name == listWord) {
				c.types[name] = &typeEntry{name: name, params: d.params, machine: d}
				continue
			}
			if e == nil {
				core.Fail(d.Pos, "unknown-type", "there is no type named %s", d.Name)
			}
			if len(d.params) != len(e.params) {
				core.Fail(d.Pos, "type", "%s takes %d type arguments, found %d", e.name, len(e.params), len(d.params))
			}
			e.also = append(e.also, d)
			if s := c.types[name+stored]; s != nil {
				s.also = e.also
			}
		}
	}
}

// promisesOfAll lists the interfaces of a type with those that the library gives it.
func (c *checker) promisesOfAll(e *typeEntry, visit func(of *interfaceDecl)) {
	c.promises(e, visit)
	if e == nil {
		return
	}
	for _, d := range e.also {
		for _, n := range d.implements {
			c.in(context{mod: d.mod}, func() { visit(c.interfaceOf(&n)) })
		}
	}
}

// lends finds what gives a type an interface beside its declaration, and the type
// arguments of that.
func (c *checker) lends(t *core.Type, want *interfaceDecl) (*typeDecl, []*core.Type) {
	name, args := "", []*core.Type(nil)
	switch {
	case t.Kind == core.Named:
		if m := c.made[t.Name]; m.of != nil {
			if name, args = m.of.name, m.args; tableOf(name) == mapType {
				name = mapType
			}
		}
	case t.IsSeq():
		if of := c.entriesOf(t); of != nil && t.Kind == core.List {
			name, args = mapType, of
		} else if name = methodsOf(t, t.Kind != core.List); name == "" {
			name, args = listWord, []*core.Type{t.Elem}
		}
	default:
		if name = methodsOf(t, true); name == "int" {
			name = "i64"
		}
	}
	e := c.types[name]
	if e == nil || !c.known(t) {
		return nil, nil
	}
	for _, d := range slices.Concat([]*typeDecl{e.machine}, e.also) {
		if d == nil || !slices.Contains(d.mod.extended, d) {
			continue
		}
		for _, n := range d.implements {
			ok := false
			c.in(context{mod: d.mod}, func() { ok = c.interfaceOf(&n) == want })
			if ok {
				return d, args
			}
		}
	}
	return nil, nil
}

// known says that promises find the methods of a type that has none in a declaration.
// A type that stands for another one is that one there, with its methods. Only the
// list of its entries still tells a Map.
func (c *checker) known(t *core.Type) bool { return core.Same(c.stands(t), c.withMaps(t.Logic())) }

// withMaps gives a type with what promises have for each Map in it. A type that is
// stored in another way only because it holds one is the declared type.
func (c *checker) withMaps(t *core.Type) *core.Type {
	if t.IsSeq() {
		return &core.Type{Kind: t.Kind, Elem: c.withMaps(t.Elem)}
	}
	m := c.made[t.Name]
	if t.Kind != core.Named || m.of == nil || len(m.args) == 0 && !m.of.twins() {
		return t
	}
	args := make([]*core.Type, len(m.args))
	for i, a := range m.args {
		args[i] = c.withMaps(a.Logic())
	}
	switch {
	case tableOf(m.of.name) == mapType:
		return c.mapOf(c.here, args)
	case m.of.twins():
		return c.instance(c.here, m.of.machine.twin, args, false)
	}
	return c.instance(c.here, m.of, args, false)
}

// meantBy gives the type arguments of a promise, with the Map of each that has to
// implement an interface as the promise finds its methods.
func (c *checker) meantBy(params []typeParam, args []*core.Type) []*core.Type {
	out := args
	for i, p := range params {
		if p.bound == nil || i >= len(args) {
			continue
		}
		if t := c.withMaps(args[i]); !core.Same(t, args[i]) {
			if &out[0] == &args[0] {
				out = slices.Clone(args)
			}
			out[i] = t
		}
	}
	return out
}

// ownerOf gives the name that a method of a type without a declaration goes by, and
// the type arguments.
func (c *checker) ownerOf(t *core.Type, method string, machine bool) (string, []*core.Type) {
	if n := methodsOf(t, machine); n != "" || !t.IsSeq() {
		return n, nil
	}
	has := func(of string) bool { return c.fns[of+"."+method] != nil || c.defs[of+"."+method] != nil }
	if args := c.entriesOf(t); args != nil && t.Kind == core.List && has(mapType) {
		return mapType, args
	}
	if !has(listWord) || !c.known(t) {
		return "", nil
	}
	return listWord, []*core.Type{t.Elem}
}
