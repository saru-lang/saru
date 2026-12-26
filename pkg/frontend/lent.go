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
	return textTypes[t] && !p.src.declaresText() || !p.src.mayDeclare(t) || t == listWord || t == optionType || p.ahead(1).text == "."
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
	d.implements = []token{p.path()}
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
			c.in(context{d.mod, nil}, func() { visit(c.interfaceOf(&n)) })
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
			name, args = m.of.name, m.args
		}
	case t.IsSeq():
		if name = methodsOf(t, t.Kind != core.List); name == "" {
			name, args = listWord, []*core.Type{t.Elem}
		}
	default:
		if name = methodsOf(t, true); name == "int" {
			name = "i64"
		}
	}
	e := c.types[name]
	// A type that stands for another one is that one in promises.
	if e == nil || !core.Same(c.stands(t), t.Logic()) {
		return nil, nil
	}
	for _, d := range slices.Concat([]*typeDecl{e.machine}, e.also) {
		if d == nil || !slices.Contains(d.mod.extended, d) {
			continue
		}
		for _, n := range d.implements {
			ok := false
			c.in(context{d.mod, nil}, func() { ok = c.interfaceOf(&n) == want })
			if ok {
				return d, args
			}
		}
	}
	return nil, nil
}

// ownerOf gives the name that a method of a type without a declaration goes by, and
// the type arguments.
func (c *checker) ownerOf(t *core.Type, method string, machine bool) (string, []*core.Type) {
	if n := methodsOf(t, machine); n != "" || !t.IsSeq() {
		return n, nil
	}
	// A type that stands for another one is that one in promises.
	if full := listWord + "." + method; c.fns[full] == nil && c.defs[full] == nil || !core.Same(c.stands(t), t.Logic()) {
		return "", nil
	}
	return listWord, []*core.Type{t.Elem}
}
