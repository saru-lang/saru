package frontend

import (
	"math"
	"math/big"
	"strconv"
	"strings"

	"github.com/saltbo/attest/pkg/core"
)

type parser struct {
	toks []token
	at   int
	src  *module
	// self is the type whose body is being read, with its type parameters.
	self  *core.Type
	owner []typeParam
	// promises says that an interface is being read, which gives no bodies.
	promises bool
	// extends says that the methods of a type of the language itself are read.
	extends bool
}

// typeParam is a type parameter and the interface it must implement, if any.
type typeParam struct {
	name  string
	bound *token
}

// decl is what every declaration carries before names are resolved.
type decl struct {
	mod    *module
	params []typeParam
	pos    core.Pos
	// self is what Self means in a method that an interface promises.
	self *core.Type
}

func (d decl) context(args []*core.Type) context {
	at := context{d.mod, bindings(d.params, args)}
	if d.self != nil {
		at.args[selfType] = d.self
	}
	return at
}

type typeDecl struct {
	decl
	*core.TypeDecl
	implements []token
	// alias is the type that this is another name for.
	alias *core.Type
}

type defDecl struct {
	decl
	*core.Def
}

type specDecl struct {
	promised []*core.Expr // checks of an answer that the spec computes
	decl
	*core.Spec
	about *token // the def that a law is for
}

type fnDecl struct {
	decl
	*core.Fn
	implements *token
}

type interfaceDecl struct {
	decl
	name string
	// owned says that a value of the type looks into no memory but its own.
	owned bool
	defs  []*defDecl
	fns   []*fnDecl
}

// module is one namespace: what a directory of source files declares.
type module struct {
	pkg        *Package // nil for the standard library
	path       string   // "" for the package at hand
	prefix     string   // what its names begin with in the whole program
	logic      []*typeDecl
	machine    []*typeDecl
	defs       []*defDecl
	specs      []*specDecl
	fns        []*fnDecl
	interfaces []*interfaceDecl
	extended   []*typeDecl // what types of the language itself implement
	consts     map[string]*core.Expr
	hidden     map[string]bool    // the names that other modules cannot use
	uses       map[string]token   // short name to module path
	seen       map[string]*module // what uses names
	meant      map[string]bool    // the short names that specs use
	services   []*service
}

var reserved = map[string]bool{}

// Reserved says that a word cannot be a name.
func Reserved(word string) bool { return reserved[word] }

func init() {
	for _, w := range strings.Fields(`
		def spec law type struct enum interface fn proof let mut take view ghost private if else while for in range
		return break require requires ensures check invariant decreases implements assert always model and or not
		all any old len int bool float i64 u8 u16 u32 list bytes True False result match case is const use service owned extern parallel`) {
		reserved[w] = true
	}
}

// builtin has the functions of the language whose names can also be given to
// variables, fields and methods, because only a call with "(" means them.
var builtin = map[string]bool{"set": true, "size": true, "hash": true}

// callable refuses the name of such a function for another one, which nobody
// could call.
func callable(pos core.Pos, name string) {
	if builtin[name] {
		core.Fail(pos, "syntax", "%s is a function of the language, so nothing else that is called can have this name", name)
	}
}

func (p *parser) peek() token { return p.toks[p.at] }

func (p *parser) next() token {
	t := p.toks[p.at]
	if t.kind != 'e' {
		p.at++
	}
	return t
}

func (p *parser) is(text string) bool {
	t := p.peek()
	return (t.kind == 'n' || t.kind == 's') && t.text == text
}

func (p *parser) accept(text string) bool {
	if p.is(text) {
		p.at++
		return true
	}
	return false
}

func (p *parser) expect(text string) token {
	if !p.is(text) {
		core.Fail(p.peek().pos, "syntax", "expected %q, found %q%s", text, p.peek().text, foreign[p.peek().text])
	}
	return p.next()
}

// foreign tells those who know other languages what to write here.
var foreign = map[string]string{
	"implies": "; write not (a) or b for a implies b",
	"elif":    "; write else if in code, and if again in a def",
	"forall":  "; write all(p(x) for x in xs)",
	"exists":  "; write any(p(x) for x in xs)",
	"true":    "; write True", "false": "; write False",
	"null": "; there is no null: declare a type with a case for nothing", "None": "; there is no None: declare a type with a case for nothing",
}

func (p *parser) name() token {
	t := p.next()
	if t.kind != 'n' || reserved[t.text] {
		core.Fail(t.pos, "syntax", "expected a name, found %q", t.text)
	}
	return t
}

// path parses a name that may start with the name of a module.
func (p *parser) path() token {
	t := p.peek()
	if builtinTypes[t.text] != nil && p.toks[p.at+1].text == "." {
		p.next()
	} else {
		t = p.name()
	}
	if p.is(".") {
		p.next()
		t.text += "." + p.name().text
	}
	return t
}

// ends requires that a statement or field is over at the end of its line.
func (p *parser) ends() {
	if t := p.peek(); !t.newline && !p.is("}") {
		if t.text == ";" {
			core.Fail(t.pos, "syntax", "a line ends without a semicolon")
		}
		core.Fail(t.pos, "syntax", "expected the end of the line, found %q%s", t.text, foreign[t.text])
	}
}

func kind(k core.TypeKind) *core.Type { return &core.Type{Kind: k} }

// typ parses a type of the implementation language, or of the specification
// language when machine is false. Names in it are not resolved yet.
func (p *parser) typ(machine bool) *core.Type {
	t := p.next()
	switch {
	case t.kind == 's' && t.text == "[" && machine:
		e := p.typ(machine)
		p.expect("]")
		return &core.Type{Kind: core.Vec, Elem: e}
	case t.kind != 'n':
	case t.text == "bool":
		return kind(core.Bool)
	case t.text == "float":
		return float
	case t.text == "bytes" && machine:
		return ownBytes
	case t.text == "bytes":
		return text
	case t.text == "view" && machine:
		v := p.typ(machine)
		if v.Kind != core.Vec {
			core.Fail(t.pos, "reference", "view takes a sequence, as in view [i64]")
		}
		return &core.Type{Kind: core.Slice, Elem: v.Elem}
	case t.text == "i64" && machine:
		return word64
	case t.text == "u8" && machine:
		return octet
	case t.text == "u16" && machine:
		return &core.Type{Kind: core.U16}
	case t.text == "u32" && machine:
		return &core.Type{Kind: core.U32}
	case t.text == "u64" && machine:
		return long
	case t.text == "int" && !machine:
		return integer
	case t.text == "list" && !machine:
		p.expect("[")
		e := p.typ(machine)
		p.expect("]")
		return &core.Type{Kind: core.List, Elem: e}
	case t.text == selfType && p.extends:
		return p.self
	case !reserved[t.text]:
		p.at--
		out := &core.Type{Kind: core.Named, Name: p.path().text}
		if p.is("[") && !p.peek().newline {
			p.list("[", "]", func() { out.Args = append(out.Args, p.typ(machine)) })
		}
		return out
	}
	forms := "int, bool, float, bytes, list[...] or a declared type"
	if machine {
		forms = "i64, u8, u16, u32, bool, float, bytes, [...], view [...] or a declared type"
	}
	core.Fail(t.pos, "syntax", "expected %s, found %q", forms, t.text)
	return nil
}

func (p *parser) list(open, close string, item func()) {
	p.expect(open)
	for !p.is(close) {
		item()
		if !p.accept(",") {
			break
		}
	}
	p.expect(close)
}

// typeParams parses [T, U: Interface] after a name.
func (p *parser) typeParams() []typeParam {
	out := p.owner[:len(p.owner):len(p.owner)]
	if !p.is("[") {
		return out
	}
	p.list("[", "]", func() {
		q := typeParam{name: p.name().text}
		if p.accept(":") {
			b := p.path()
			q.bound = &b
		}
		out = append(out, q)
	})
	return out
}

// unsettled marks a parameter that is only read, until its type is known.
const unsettled core.Mode = 255

func (p *parser) params(machine bool) []core.Param {
	var out []core.Param
	p.list("(", ")", func() {
		q := core.Param{Mode: core.Own}
		if machine {
			q.Mode = unsettled
			if p.is("ghost") && p.toks[p.at+1].text != ":" {
				p.next()
				q.Mode, q.Ghost = core.Own, true
			} else if p.accept("mut") {
				q.Mode = core.MutRef
			} else if p.accept("take") {
				q.Mode = core.Own
			}
		}
		n := p.name()
		q.Name = n.text
		if q.Name == "self" {
			if p.self == nil || len(out) > 0 {
				core.Fail(n.pos, "syntax", "self is the first parameter of a method")
			}
			q.Type = p.self
		} else {
			p.expect(":")
			if t := p.peek(); machine && (p.is("mut") || p.is("&")) {
				core.Fail(t.pos, "syntax", "write mut or take before the name of the parameter")
			}
			q.Type = p.typ(machine && !q.Ghost)
		}
		out = append(out, q)
	})
	return out
}

func (p *parser) variant(name string, machine bool) core.Variant {
	v := core.Variant{Name: name}
	if p.is("(") {
		p.list("(", ")", func() {
			q := core.Param{Name: p.name().text}
			p.expect(":")
			q.Type = p.typ(machine)
			v.Fields = append(v.Fields, q)
		})
	}
	return v
}

func (p *parser) constant() {
	n := p.name()
	p.expect("=")
	e := p.unary()
	neg := false
	if e.Kind == core.Neg {
		neg, e = true, e.Args[0]
	}
	if e.Kind != core.Num && e.Kind != core.Real && (neg || e.Kind != core.Text) || p.src.consts[n.text] != nil {
		core.Fail(n.pos, "constant", "a constant is declared once, as a literal number or text")
	}
	switch {
	case neg && e.Kind == core.Real:
		e.Num.SetBit(e.Num, 63, 1)
		e.Name = "-" + e.Name
	case neg:
		e.Num.Neg(e.Num)
	}
	p.src.consts[n.text] = e
}

// use parses "use std.map", after which map names the module.
func (p *parser) use() string {
	t := p.name()
	short := t.text
	for p.accept(".") {
		short = p.name().text
		t.text += "/" + short
	}
	if old, ok := p.src.uses[short]; ok && old.text != t.text {
		core.Fail(t.pos, "duplicate", "two modules are called %s", short)
	}
	p.src.uses[short] = t
	return short
}

// def parses a function of the specification language. In a spec file a
// method is written as def Type.name(self, ...).
func (p *parser) def(pos core.Pos, ghost bool) *defDecl {
	d := &defDecl{decl: decl{mod: p.src, pos: pos}, Def: &core.Def{Pos: pos, Ghost: ghost}}
	d.Name = p.path().text
	self := p.self
	if of, _, ok := strings.Cut(d.Name, "."); ok {
		if builtinTypes[of] != nil && !p.src.std() {
			core.Fail(pos, "syntax", "only the standard library gives %s methods", of)
		}
		if self != nil {
			core.Fail(pos, "syntax", "a method inside a type is written without the type's name")
		}
		self = &core.Type{Kind: core.Named, Name: of}
	}
	d.params = p.typeParams()
	if self != p.self {
		for _, q := range d.params {
			self.Args = append(self.Args, &core.Type{Kind: core.Named, Name: q.name})
		}
	}
	outer := p.self
	p.self = self
	d.Params = p.params(false)
	p.self = outer
	r := p.result(p.promises)
	d.Result, d.ResultName = r.Type, r.Name
	return d
}

func (p *parser) defBody(d *defDecl) {
	if p.accept("decreases") {
		d.Decreases = p.exprs()
	}
	if p.is("require") {
		core.Fail(p.peek().pos, "syntax", "a def has no require: it needs a value for every input, so give one for those it is not meant for")
	}
	for p.accept("check") {
		d.Checks = append(d.Checks, p.expr())
	}
	d.Body = p.returns()
}

// result parses "-> TYPE:" or "-> NAME: TYPE:". Nothing follows the type when
// bare is set.
func (p *parser) result(bare bool) core.Param {
	p.expect("->")
	r := core.Param{Name: "result"}
	if t := p.peek().text; p.toks[p.at+1].text == ":" && !p.toks[p.at+2].newline && t != "int" && t != "bool" && t != "float" && t != "bytes" && !capital(t) {
		r.Name = p.name().text
		p.expect(":")
	}
	r.Type = p.typ(false)
	if !bare {
		p.expect(":")
	}
	return r
}

func (p *parser) exprs() []*core.Expr {
	out := []*core.Expr{p.expr()}
	for p.accept(",") {
		out = append(out, p.expr())
	}
	return out
}

// hide takes note of a declaration that is marked private. The mark comes
// before the words that every declaration starts with.
func (p *parser) hide() {
	t := p.peek()
	if !p.accept("private") {
		return
	}
	at := p.at
	for p.is("owned") || p.is("proof") {
		p.next()
	}
	switch w := p.next(); w.text {
	case "def", "type", "const", "fn", "struct", "enum", "interface":
		p.src.hidden[p.name().text] = true
	default:
		core.Fail(t.pos, "syntax", "private comes before def, type, const, fn, struct, enum or interface")
	}
	p.at = at
}

func (p *parser) specFile() {
	for p.peek().kind != 'e' {
		p.hide()
		switch t := p.next(); t.text {
		case "use":
			p.src.meant[p.use()] = true
		case "const":
			p.constant()
		case "type":
			d := &typeDecl{decl: decl{mod: p.src, pos: t.pos}, TypeDecl: &core.TypeDecl{Pos: t.pos}}
			d.Name = p.name().text
			d.params = p.typeParams()
			if p.is("(") {
				d.Struct, d.Logic = true, []core.Variant{p.variant(d.Name, false)}
			} else {
				p.expect("=")
				t, after := p.peek(), p.toks[p.at+1].text
				if t.text == "int" || t.text == "bool" || t.text == "float" || t.text == "bytes" || t.text == "list" || after == "." || after == "[" {
					d.alias = p.typ(false)
					p.src.logic = append(p.src.logic, d)
					continue
				}
				d.Logic = append(d.Logic, p.variant(p.name().text, false))
				for p.accept("|") {
					d.Logic = append(d.Logic, p.variant(p.name().text, false))
				}
			}
			p.src.logic = append(p.src.logic, d)
		case "def":
			d := p.def(t.pos, false)
			p.defBody(d)
			callable(d.Pos, d.Name)
			p.src.defs = append(p.src.defs, d)
		case "interface":
			p.at--
			p.interfaceSpec()
		case "service", "program":
			p.service(t.pos, t.text)
		case "spec", "law":
			s := &specDecl{decl: decl{mod: p.src, pos: t.pos}, Spec: &core.Spec{Pos: t.pos, Law: t.text == "law"}}
			s.Name = p.name().text
			s.params = p.typeParams()
			s.Params = p.params(false)
			if s.Law && p.accept("for") {
				of := p.path()
				s.about = &of
			}
			if s.Law {
				s.Result = core.Param{Name: "result", Type: nothing}
				p.expect(":")
			} else {
				s.Result = p.result(false)
			}
			for p.accept("require") {
				s.Requires = append(s.Requires, p.expr())
			}
			if !s.Law && p.accept("decreases") {
				s.Decreases = p.exprs()
			}
			// Names given to values hold for all that follows them.
			var named []*core.Expr
			within := func(e *core.Expr) *core.Expr {
				for i := len(named) - 1; i >= 0; i-- {
					in := duplicate(named[i])
					in.Args = append(in.Args, e)
					e = in
				}
				return e
			}
			for p.peek().kind == 'n' && !reserved[p.peek().text] && p.toks[p.at+1].text == "=" {
				n := p.name()
				p.expect("=")
				named = append(named, node(core.LetIn, n.pos, p.expr()))
				named[len(named)-1].Name = n.text
			}
			if s.Law && !p.is("check") {
				p.expect("check")
			}
			if p.is("check") {
				for p.accept("check") {
					s.Checks = append(s.Checks, within(p.expr()))
				}
			}
			if t := p.peek(); !s.Law && (len(s.Checks) == 0 || p.is("return") || p.is("if") || p.is("match") ||
				t.kind == 'n' && !reserved[t.text] && p.toks[p.at+1].text == "=") {
				s.Returns = within(p.returns())
				s.promised, s.Checks = s.Checks, nil
			}
			callable(s.Pos, s.Name)
			p.src.specs = append(p.src.specs, s)
		default:
			core.Fail(t.pos, "syntax", "expected use, const, type, def, spec, law, interface, service or program, found %q", t.text)
		}
	}
}

// returns parses the body of a def: bindings, early returns and matches that
// end in a return.
func (p *parser) returns() *core.Expr {
	t := p.peek()
	switch {
	case p.accept("if"):
		c := p.expr()
		p.expect(":")
		a := p.returns()
		p.accept("else")
		p.accept(":")
		return node(core.Cond, t.pos, c, a, p.returns())
	case p.accept("match"):
		e := node(core.Case, t.pos, p.expr())
		p.expect(":")
		col := p.peek().pos.Col
		for p.is("case") && p.peek().pos.Col == col {
			p.next()
			a := p.pattern()
			p.expect(":")
			a.Result = p.returns()
			e.Arms = append(e.Arms, a)
		}
		return e
	case p.accept("return"):
		return p.expr()
	}
	n := p.name()
	p.expect("=")
	e := node(core.LetIn, n.pos, p.expr())
	e.Name = n.text
	e.Args = append(e.Args, p.returns())
	return e
}

func (p *parser) pattern() *core.Arm {
	n := p.path()
	a := &core.Arm{Pos: n.pos, Name: n.text}
	if p.is("(") {
		p.list("(", ")", func() { a.Binds = append(a.Binds, p.name().text) })
	}
	return a
}

func (p *parser) implFile() {
	for p.peek().kind != 'e' {
		p.hide()
		t := p.peek()
		switch {
		case p.accept("use"):
			p.use()
			p.ends()
		case p.accept("const"):
			p.constant()
			p.ends()
		case p.accept("def"):
			d := p.def(t.pos, true)
			p.defBody(d)
			callable(d.Pos, d.Name)
			p.src.defs = append(p.src.defs, d)
		case p.accept("struct"):
			p.structure(t.pos)
		case p.accept("interface"):
			p.interfaces(t.pos, false)
		case p.accept("owned"):
			p.expect("interface")
			p.interfaces(t.pos, true)
		case p.accept("enum"):
			d := &typeDecl{decl: decl{mod: p.src, pos: t.pos}, TypeDecl: &core.TypeDecl{Pos: t.pos}}
			d.Name = p.name().text
			d.params = p.typeParams()
			p.lines(func() {
				d.Machine = append(d.Machine, p.variant(p.name().text, true))
			})
			p.src.machine = append(p.src.machine, d)
		case p.accept("extern"):
			if p.src.path != "std/syscall" && (p.src.pkg == nil || !p.src.pkg.Std) {
				core.Fail(t.pos, "extern", "only std.syscall reaches the operating system")
			}
			p.promises = true
			f := p.fn()
			f.Extern, p.promises = true, false
			p.src.fns = append(p.src.fns, f)
		case builtinTypes[t.text] != nil:
			p.extend()
		default:
			f := p.fn()
			callable(f.Pos, f.Name)
			p.src.fns = append(p.src.fns, f)
		}
	}
}

// lines parses items in braces, parted by commas or line ends.
func (p *parser) lines(item func()) {
	p.expect("{")
	for !p.accept("}") {
		item()
		if !p.accept(",") {
			p.ends()
		}
	}
}

// inside reads the body of a type, where self and its type parameters are known.
func (p *parser) inside(name string, params []typeParam, run func()) {
	self := &core.Type{Kind: core.Named, Name: name}
	for _, q := range params {
		self.Args = append(self.Args, &core.Type{Kind: core.Named, Name: q.name})
	}
	p.self, p.owner = self, params
	run()
	p.self, p.owner = nil, nil
}

// extend reads "i64, u8 implements NAME { ... }", which gives types that the
// language has by itself what an interface asks for.
func (p *parser) extend() {
	from := p.at
	var names []string
	for {
		names = append(names, p.next().text)
		if !p.accept(",") {
			break
		}
	}
	if t := p.peek(); !p.src.std() || !p.accept("implements") {
		core.Fail(t.pos, "syntax", "expected fn or another declaration; only the standard library gives %s methods", p.toks[from].text)
	}
	of, at := p.path(), p.at
	for _, n := range names {
		p.at = at
		if builtinTypes[n] == nil || n == "int" {
			core.Fail(p.toks[from].pos, "type", "%s is no type of code that runs", n)
		}
		d := &typeDecl{decl: decl{mod: p.src, pos: p.toks[from].pos}, TypeDecl: &core.TypeDecl{Pos: p.toks[from].pos, Name: n}, implements: []token{of}}
		p.extends = true
		p.inside(n, nil, func() {
			p.lines(func() {
				f := p.fn()
				f.Self, f.Name = n, n+"."+f.Name
				p.src.fns = append(p.src.fns, f)
			})
		})
		p.extends = false
		p.src.extended = append(p.src.extended, d)
	}
}

// interfaceSpec reads an interface in a spec file. What it asks for is indented:
// a spec, which is a def and a fn that computes the same, a def or a law.
func (p *parser) interfaceSpec() {
	pos := p.next().pos
	d := &interfaceDecl{decl: decl{mod: p.src, pos: pos}, name: p.name().text, owned: true}
	p.expect(":")
	p.promises = true
	p.inside(selfType, nil, func() {
		for p.peek().kind != 'e' && p.peek().pos.Col > pos.Col {
			t := p.next()
			switch t.text {
			case "def", "spec":
				f := p.def(t.pos, false)
				d.defs = append(d.defs, f)
				if t.text == "spec" {
					d.fns = append(d.fns, computes(f))
				}
			case "law":
				d.fns = append(d.fns, p.promisedLaw(t.pos))
			default:
				core.Fail(t.pos, "syntax", "an interface has specs, defs and laws, found %q", t.text)
			}
		}
	})
	p.promises = false
	p.src.interfaces = append(p.src.interfaces, d)
}

// computes gives the fn that has to exist for a def of an interface.
func computes(d *defDecl) *fnDecl {
	f := &fnDecl{decl: decl{mod: d.mod, pos: d.Pos}, Fn: &core.Fn{Pos: d.Pos, Name: d.Name, Result: runs(d.Result)}}
	call := node(core.Method, d.Pos)
	for _, q := range d.Params {
		f.Params = append(f.Params, core.Param{Name: q.Name, Type: runs(q.Type), Mode: unsettled})
		v := node(core.Var, d.Pos)
		v.Name = q.Name
		call.Args = append(call.Args, v)
	}
	call.Name = d.Name
	v := node(core.Var, d.Pos)
	v.Name = "result"
	f.Ensures = []*core.Expr{node(core.Eq, d.Pos, v, call)}
	return f
}

// runs gives the type that code which runs has for one of specifications.
func runs(t *core.Type) *core.Type {
	switch {
	case t.Kind == core.Int:
		return word64
	case core.Same(t, text):
		return ownBytes
	case t.Kind == core.List:
		return &core.Type{Kind: core.Vec, Elem: runs(t.Elem)}
	}
	return t
}

func (p *parser) promisedLaw(pos core.Pos) *fnDecl {
	f := &fnDecl{decl: decl{mod: p.src, pos: pos}, Fn: &core.Fn{Pos: pos, Proof: true, Result: nothing}}
	f.Name = p.name().text
	f.Params = p.params(false)
	p.expect(":")
	for p.accept("require") {
		f.Requires = append(f.Requires, p.expr())
	}
	p.expect("check")
	f.Ensures = append(f.Ensures, p.expr())
	for p.accept("check") {
		f.Ensures = append(f.Ensures, p.expr())
	}
	return f
}

func (p *parser) structure(pos core.Pos) {
	d := &typeDecl{decl: decl{mod: p.src, pos: pos}, TypeDecl: &core.TypeDecl{Pos: pos, Struct: true}}
	d.Name = p.name().text
	d.params = p.typeParams()
	if p.accept("implements") {
		d.implements = append(d.implements, p.path())
		for p.accept(",") {
			d.implements = append(d.implements, p.path())
		}
	}
	v := core.Variant{Name: d.Name}
	p.inside(d.Name, d.params, func() {
		p.lines(func() {
			t := p.peek()
			private := p.accept("private")
			switch {
			case p.is("fn") || p.is("proof"):
				f := p.fn()
				f.Self, f.Private, f.Name = d.Name, private, d.Name+"."+f.Name
				p.src.fns = append(p.src.fns, f)
			case p.accept("def"):
				f := p.def(t.pos, true)
				f.Name = d.Name + "." + f.Name
				p.defBody(f)
				p.src.defs = append(p.src.defs, f)
			case p.accept("always"):
				d.Always = append(d.Always, p.expr())
			case p.accept("model"):
				if d.Model != nil {
					core.Fail(t.pos, "duplicate", "%s has two models", d.Name)
				}
				d.Model = p.expr()
			default:
				q := core.Param{Name: p.name().text, Private: private}
				p.expect(":")
				q.Type = p.typ(true)
				v.Fields = append(v.Fields, q)
			}
		})
	})
	d.Machine = []core.Variant{v}
	p.src.machine = append(p.src.machine, d)
}

func (p *parser) interfaces(pos core.Pos, owned bool) {
	d := &interfaceDecl{decl: decl{mod: p.src, pos: pos}, name: p.name().text, owned: owned}
	d.params = p.typeParams()
	p.promises = true
	p.inside(selfType, d.params, func() {
		p.lines(func() {
			t := p.peek()
			if p.accept("def") {
				f := p.def(t.pos, true)
				for p.accept("check") {
					f.Checks = append(f.Checks, p.expr())
				}
				d.defs = append(d.defs, f)
				return
			}
			if p.accept("law") {
				d.fns = append(d.fns, p.promisedLaw(t.pos))
				return
			}
			if p.is("proof") {
				core.Fail(t.pos, "syntax", "an interface states a law; the type that implements it has the proof fn")
			}
			d.fns = append(d.fns, p.fn())
		})
	})
	p.promises = false
	p.src.interfaces = append(p.src.interfaces, d)
}

// selfType names, within an interface, the type that implements it.
const selfType = "Self"

func (p *parser) fn() *fnDecl {
	f := &fnDecl{decl: decl{mod: p.src, pos: p.peek().pos}, Fn: &core.Fn{Pos: p.peek().pos}}
	f.Proof = p.accept("proof")
	f.Result = nothing
	p.expect("fn")
	if p.self != nil && p.accept("len") {
		f.Name = "len" // x.len() cannot be mistaken for len(x)
	} else {
		f.Name = p.name().text
	}
	f.params = p.typeParams()
	f.Params = p.params(!f.Proof)
	if p.accept("->") {
		f.Result = p.typ(true)
	}
	for !p.is("{") {
		if p.promises && p.peek().newline && !p.is("requires") && !p.is("ensures") {
			return f
		}
		switch t := p.next(); t.text {
		case "from":
			f.From = append(f.From, p.parameter())
			for p.accept(",") {
				f.From = append(f.From, p.parameter())
			}
		case "implements":
			n := p.path()
			f.implements = &n
		case "requires":
			f.Requires = append(f.Requires, p.expr())
		case "ensures":
			f.Ensures = append(f.Ensures, p.expr())
		case "decreases":
			f.Decreases = p.exprs()
		default:
			core.Fail(t.pos, "syntax", "expected a contract or {, found %q", t.text)
		}
	}
	if p.promises {
		core.Fail(p.peek().pos, "syntax", "an interface says what a function does, not how")
	}
	f.Body = p.block()
	return f
}

func (p *parser) parameter() string { return p.name().text }

func (p *parser) block() []*core.Stmt {
	p.expect("{")
	var out []*core.Stmt
	for !p.accept("}") {
		out = append(out, p.stmt()...)
		p.ends()
	}
	return out
}

func (p *parser) stmt() []*core.Stmt {
	t := p.peek()
	s := &core.Stmt{Pos: t.pos}
	one := []*core.Stmt{s}
	switch {
	case p.accept("ghost"):
		s.Ghost = true
		if !p.accept("let") {
			// A new value for a variable that exists only in proofs.
			s.Kind, s.Place = core.Assign, node(core.Var, t.pos)
			s.Place.Name = p.name().text
			p.expect("=")
			s.Expr = p.expr()
			break
		}
		s.Kind, s.Mut = core.Let, p.accept("mut")
		s.Name = p.name().text
		if p.accept(":") {
			s.Type = p.typ(false)
		}
		p.expect("=")
		s.Expr = p.expr()
	case p.accept("let"):
		s.Kind, s.Mut = core.Let, p.accept("mut")
		s.Name = p.name().text
		if p.accept(":") {
			s.Type = p.typ(true)
		}
		p.expect("=")
		s.Expr = p.expr()
	case p.accept("proof"):
		s.Kind, s.Ghost, s.Expr = core.Do, true, p.expr()
	case p.accept("assert"):
		s.Kind, s.Ghost, s.Expr = core.Assert, true, p.expr()
		if p.is("{") {
			s.Then = p.block()
		}
	case p.accept("break"):
		s.Kind = core.Break
	case p.accept("return"):
		s.Kind = core.Return
		if n := p.peek(); !n.newline && !p.is("}") {
			s.Expr = p.expr()
		}
	case p.accept("if"):
		s.Kind, s.Expr = core.If, p.expr()
		s.Then = p.block()
		if p.accept("else") {
			if p.is("if") {
				s.Else = p.stmt()
			} else {
				s.Else = p.block()
			}
		}
	case p.accept("match"):
		s.Kind, s.Take, s.Expr = core.Match, p.accept("take"), p.expr()
		p.expect("{")
		for !p.accept("}") {
			a := p.pattern()
			p.expect("=>")
			a.Body = p.block()
			s.Arms = append(s.Arms, a)
		}
	case p.accept("while"):
		s.Kind, s.Expr = core.While, p.expr()
		p.loop(s)
	case p.accept("for"):
		return p.counted(s)
	default:
		e := p.expr()
		s.Kind, s.Expr = core.Do, e
		op := p.peek()
		for text, k := range map[string]core.Kind{"=": core.Eq, "+=": core.Add, "-=": core.Sub, "*=": core.Mul} {
			if !p.accept(text) {
				continue
			}
			s.Kind, s.Place, s.Expr = core.Assign, e, p.expr()
			if text != "=" {
				s.Expr = node(k, op.pos, duplicate(e), s.Expr)
			}
			break
		}
	}
	return one
}

func (p *parser) loop(s *core.Stmt) {
	for !p.is("{") {
		if p.accept("invariant") {
			s.Invariants = append(s.Invariants, p.expr())
		} else {
			p.expect("decreases")
			s.Decreases = p.exprs()
		}
	}
	s.Then = p.block()
}

// counted rewrites a for loop as a while loop that knows its own bounds.
func (p *parser) counted(s *core.Stmt) []*core.Stmt {
	i := p.name()
	p.expect("in")
	p.expect("range")
	args := p.args()
	if len(args) == 1 {
		args = append([]*core.Expr{number(i.pos, 0)}, args...)
	}
	if len(args) != 2 {
		core.Fail(i.pos, "syntax", "range takes one or two bounds")
	}
	v := func(name string) *core.Expr {
		e := node(core.Var, i.pos)
		e.Name = name
		return e
	}
	end := "." + i.text
	from, to := ".from"+i.text, v(end)
	s.Kind = core.While
	s.Expr = node(core.Lt, i.pos, v(i.text), to)
	s.Invariants = []*core.Expr{
		node(core.Le, i.pos, v(from), v(i.text)),
		node(core.Or, i.pos, node(core.Le, i.pos, v(i.text), v(end)), node(core.Eq, i.pos, v(i.text), v(from))),
	}
	p.loop(s)
	if s.Decreases != nil {
		core.Fail(s.Pos, "syntax", "a for loop always ends, so it takes no decreases clause")
	}
	s.Decreases = []*core.Expr{node(core.Sub, i.pos, v(end), v(i.text))}
	s.Then = append(s.Then, &core.Stmt{Kind: core.Assign, Pos: i.pos, Place: v(i.text),
		Expr: node(core.Add, i.pos, v(i.text), number(i.pos, 1))})
	let := func(name string, mut bool, e *core.Expr) *core.Stmt {
		return &core.Stmt{Kind: core.Let, Pos: i.pos, Name: name, Mut: mut, Type: kind(core.I64), Expr: e}
	}
	body := []*core.Stmt{let(from, false, args[0]), let(i.text, true, v(from)), let(end, false, args[1]), s}
	return []*core.Stmt{{Kind: core.Block, Pos: s.Pos, Then: body}}
}

func number(pos core.Pos, n int64) *core.Expr {
	e := node(core.Num, pos)
	e.Num = big.NewInt(n)
	return e
}

func (p *parser) args() []*core.Expr {
	var out []*core.Expr
	p.list("(", ")", func() { out = append(out, p.expr()) })
	return out
}

func node(k core.Kind, pos core.Pos, args ...*core.Expr) *core.Expr {
	return &core.Expr{Kind: k, Pos: pos, Args: args}
}

func duplicates(es []*core.Expr) []*core.Expr {
	if es == nil {
		return nil
	}
	out := make([]*core.Expr, len(es))
	for i, e := range es {
		out[i] = duplicate(e)
	}
	return out
}

// repeated copies the statements of generic code for one instance of it.
func repeated(b []*core.Stmt) []*core.Stmt {
	if b == nil {
		return nil
	}
	out := make([]*core.Stmt, len(b))
	for i, s := range b {
		c := *s
		c.Place, c.Expr = duplicate(s.Place), duplicate(s.Expr)
		c.Then, c.Else = repeated(s.Then), repeated(s.Else)
		c.Invariants, c.Decreases = duplicates(s.Invariants), duplicates(s.Decreases)
		c.Arms = nil
		for _, a := range s.Arms {
			arm := *a
			arm.Binds = append([]string{}, a.Binds...)
			arm.Body = repeated(a.Body)
			c.Arms = append(c.Arms, &arm)
		}
		out[i] = &c
	}
	return out
}

// duplicate gives an expression that is written once and used twice a node for
// each use, because checking rewrites nodes in place.
func duplicate(e *core.Expr) *core.Expr {
	if e == nil {
		return nil
	}
	c := *e
	c.Args = duplicates(e.Args)
	c.Arms = make([]*core.Arm, len(e.Arms))
	for i, a := range e.Arms {
		arm := *a
		arm.Binds = append([]string{}, a.Binds...)
		arm.Result = duplicate(a.Result)
		c.Arms[i] = &arm
	}
	return &c
}

func (p *parser) expr() *core.Expr {
	e := p.or()
	if t := p.peek(); p.is("if") && !t.newline {
		p.next()
		c := p.or()
		p.expect("else")
		return node(core.Cond, t.pos, c, e, p.expr())
	}
	return e
}

func (p *parser) or() *core.Expr {
	e := p.and()
	for t := p.peek(); p.accept("or"); t = p.peek() {
		e = node(core.Or, t.pos, e, p.and())
	}
	return e
}

func (p *parser) and() *core.Expr {
	e := p.not()
	for t := p.peek(); p.accept("and"); t = p.peek() {
		e = node(core.And, t.pos, e, p.not())
	}
	return e
}

func (p *parser) not() *core.Expr {
	if t := p.peek(); p.accept("not") {
		return node(core.Not, t.pos, p.not())
	}
	left := p.bits()
	var out *core.Expr
	for {
		t := p.peek()
		if t.kind != 's' && t.text != "is" && t.text != "in" && !(t.text == "not" && p.toks[p.at+1].text == "in") {
			break
		}
		var kind core.Kind
		swap := false
		switch t.text {
		case "is":
			p.next()
			e := node(core.Is, t.pos, left)
			e.Name = p.path().text
			return e
		case "in", "not":
			// x in xs says that some element of xs is x.
			p.next()
			some := node(core.Any, t.pos)
			some.Name = "each'0"
			if t.text == "not" {
				p.next()
			}
			it := node(core.Var, t.pos)
			it.Name = some.Name
			some.Args = []*core.Expr{p.bits(), node(core.Eq, t.pos, it, left)}
			if t.text == "not" {
				return node(core.Not, t.pos, some)
			}
			return some
		case "==":
			kind = core.Eq
		case "!=":
			kind = core.Ne
		case "<":
			kind = core.Lt
		case "<=":
			kind = core.Le
		case ">":
			kind, swap = core.Lt, true
		case ">=":
			kind, swap = core.Le, true
		default:
			if out == nil {
				return left
			}
			return out
		}
		p.next()
		right := p.bits()
		a, b := left, right
		if swap {
			a, b = b, a
		}
		if c := node(kind, t.pos, a, b); out == nil {
			out = c
		} else {
			out = node(core.And, t.pos, out, c)
		}
		left = duplicate(right)
	}
	if out == nil {
		return left
	}
	return out
}

// bits parses | and what binds closer: ^, & and shifts.
func (p *parser) bits() *core.Expr {
	level := func(text string, k core.Kind, next func() *core.Expr) func() *core.Expr {
		return func() *core.Expr {
			e := next()
			for t := p.peek(); p.accept(text); t = p.peek() {
				e = p.operation(k, t.pos, e, next())
			}
			return e
		}
	}
	return level("|", core.BitOr, level("^", core.BitXor, level("&", core.BitAnd, p.shift)))()
}

func (p *parser) shift() *core.Expr {
	e := p.sum()
	for {
		t := p.peek()
		switch {
		case p.accept("<<"):
			e = p.operation(core.Shl, t.pos, e, p.sum())
		case p.accept(">>"):
			e = p.operation(core.Shr, t.pos, e, p.sum())
		default:
			return e
		}
	}
}

// operation makes an operation on bits. std.math.bits says what these mean.
func (p *parser) operation(k core.Kind, pos core.Pos, x, y *core.Expr) *core.Expr {
	p.src.uses[bitsUse] = token{text: bitsPath, pos: pos}
	return node(k, pos, x, y)
}

// bitsUse stands for the module that every use of an operation on bits needs.
const (
	bitsUse  = "^"
	bitsPath = "std/math/bits"
)

func (p *parser) sum() *core.Expr {
	e := p.product()
	for {
		t := p.peek()
		switch {
		case p.accept("+"):
			e = node(core.Add, t.pos, e, p.product())
		case p.accept("-"):
			e = node(core.Sub, t.pos, e, p.product())
		default:
			return e
		}
	}
}

func (p *parser) product() *core.Expr {
	e := p.unary()
	for {
		t := p.peek()
		switch {
		case p.accept("*"):
			e = node(core.Mul, t.pos, e, p.unary())
		case p.accept("//"):
			e = node(core.Div, t.pos, e, p.unary())
		case p.accept("/"):
			e = node(core.Div, t.pos, e, p.unary())
			e.Name = "/"
		case p.accept("%"):
			e = node(core.Mod, t.pos, e, p.unary())
		default:
			return e
		}
	}
}

func (p *parser) unary() *core.Expr {
	t := p.peek()
	if p.accept("-") {
		return node(core.Neg, t.pos, p.unary())
	}
	if p.is("&") {
		core.Fail(t.pos, "syntax", "a place is lent without a mark, or with mut when the call changes it")
	}
	if p.accept("mut") {
		e := node(core.Borrow, t.pos, p.unary())
		e.Mut = true
		return e
	}
	e := p.primary()
	for {
		t := p.peek()
		switch {
		case p.is("[") && !t.newline:
			p.next()
			if p.accept(":") {
				e = node(core.SliceOf, t.pos, e, number(t.pos, 0), p.expr())
			} else if i := p.expr(); p.accept(":") {
				if p.is("]") {
					e = node(core.SliceOf, t.pos, e, i, node(core.Len, t.pos, duplicate(e)))
				} else {
					e = node(core.SliceOf, t.pos, e, i, p.expr())
				}
			} else {
				e = node(core.Index, t.pos, e, i)
			}
			p.expect("]")
		case p.is(".") && !t.newline:
			p.next()
			n := p.next()
			if n.kind != 'n' {
				core.Fail(n.pos, "syntax", "expected a field or a method, found %q", n.text)
			}
			targs := p.typeArgs(n.text)
			if !p.is("(") || p.peek().newline {
				e = node(core.Field, t.pos, e)
				e.Name, e.Targs = n.text, targs
				break
			}
			if n.text == "with" {
				e = node(core.With, t.pos, e)
				p.list("(", ")", func() {
					f := p.name()
					p.expect("=")
					e.Arms = append(e.Arms, &core.Arm{Pos: f.pos, Name: f.text, Result: p.expr()})
				})
				break
			}
			e = node(core.Method, t.pos, append([]*core.Expr{e}, p.args()...)...)
			e.Name, e.Targs = n.text, targs
		default:
			return e
		}
	}
}

func (p *parser) primary() *core.Expr {
	t := p.next()
	named := func(k core.Kind, name string, args ...*core.Expr) *core.Expr {
		e := node(k, t.pos, args...)
		e.Name = name
		return e
	}
	switch t.kind {
	case 'd':
		e := node(core.Num, t.pos)
		if hex, ok := strings.CutPrefix(t.text, "0x"); ok {
			e.Num, _ = new(big.Int).SetString(hex, 16)
		} else {
			e.Num, _ = new(big.Int).SetString(t.text, 10)
		}
		return e
	case 'f':
		f, err := strconv.ParseFloat(t.text, 64)
		if err != nil {
			core.Fail(t.pos, "syntax", "%s is too large for a float", t.text)
		}
		e := named(core.Real, t.text)
		e.Num = new(big.Int).SetUint64(math.Float64bits(f))
		return e
	case 'c':
		return number(t.pos, int64(t.text[0]))
	case 't':
		return named(core.Text, t.text)
	case 'e':
		core.Fail(t.pos, "syntax", "expected an expression, found the end of the file")
	}
	switch t.text {
	case "(":
		e := p.expr()
		p.expect(")")
		return e
	case "[":
		if p.accept("parallel") {
			e := p.rounds(core.Spread, t.pos, p.expr())
			p.expect("]")
			if len(e.Args) != 3 || e.Index == filtered || e.Args[0].Kind != core.Num || e.Args[0].Num.Sign() != 0 {
				core.Fail(t.pos, "syntax", "write [parallel f(x, i) for i in range(n)]")
			}
			e.Args = []*core.Expr{e.Args[2], e.Args[1]}
			return e
		}
		p.at--
		e := node(core.ListOf, t.pos)
		p.list("[", "]", func() {
			e.Args = append(e.Args, p.expr())
			if len(e.Args) == 1 && p.is("for") {
				e = p.rounds(core.Each, t.pos, e.Args[0])
			}
		})
		return e
	case "True", "False":
		return named(core.Truth, t.text)
	case "result":
		return named(core.Var, "result")
	case "old":
		p.expect("(")
		n := p.name().text
		p.expect(")")
		return named(core.Old, n)
	case "len":
		return node(core.Len, t.pos, p.args()...)
	case "float":
		name := ""
		if p.accept(".") {
			name = p.next().text
			if _, ok := core.Functions[name]; !ok || name == "" {
				core.Fail(t.pos, "unknown-name", "there is no function float.%s", name)
			}
		}
		return named(core.Math, name, p.args()...)
	case "always":
		return node(core.Holds, t.pos, p.args()...)
	case "model":
		return node(core.Model, t.pos, p.args()...)
	case "all", "any":
		return p.quantifier(t)
	case "sum", "size", "set", "hash": // are names everywhere else
		if !p.is("(") || p.peek().newline {
			break
		}
		if t.text == "sum" {
			return p.quantifier(t)
		}
		return node(map[string]core.Kind{"size": core.Size, "set": core.Set, "hash": core.Hash}[t.text], t.pos, p.args()...)
	}
	if t.kind != 'n' || reserved[t.text] {
		core.Fail(t.pos, "syntax", "expected an expression, found %q", t.text)
	}
	targs := p.typeArgs(t.text)
	if p.is("(") && !p.peek().newline {
		e := named(core.Call, t.text, p.args()...)
		e.Targs = targs
		return e
	}
	e := named(core.Var, t.text)
	e.Targs = targs
	return e
}

// typeArgs parses type arguments where they are given: before a call, or
// before a function of a type, as in Map[bytes, i64].new(). Names of types
// start with a capital, so a bracket after any other name holds an index.
func (p *parser) typeArgs(of string) []*core.Type {
	if !p.is("[") || p.peek().newline {
		return nil
	}
	depth, end := 0, p.at
	for ; ; end++ {
		t := p.toks[end]
		if t.kind == 'e' {
			return nil
		}
		if t.kind == 's' && t.text == "[" {
			depth++
		}
		if t.kind == 's' && t.text == "]" {
			if depth--; depth == 0 {
				break
			}
		}
	}
	after := p.toks[end+1]
	if after.newline || after.text != "(" && (after.text != "." || !capital(of)) {
		return nil
	}
	start := p.at
	for _, machine := range []bool{true, false} {
		if out := p.tryTypes(machine); out != nil {
			return out
		}
		p.at = start
	}
	core.Fail(p.peek().pos, "syntax", "expected type arguments")
	return nil
}

func (p *parser) tryTypes(machine bool) (out []*core.Type) {
	var bad *core.Diagnostic
	defer func() {
		if bad != nil {
			out = nil
		}
	}()
	defer core.Catch(&bad)
	p.list("[", "]", func() { out = append(out, p.typ(machine)) })
	return out
}

func capital(name string) bool { return name[0] >= 'A' && name[0] <= 'Z' }

func (p *parser) quantifier(t token) *core.Expr {
	p.expect("(")
	e := p.rounds(map[string]core.Kind{"all": core.All, "any": core.Any, "sum": core.Total}[t.text], t.pos, p.expr())
	p.expect(")")
	return e
}

// rounds parses what follows the body of a quantifier, a sum or a list.
func (p *parser) rounds(k core.Kind, pos core.Pos, body *core.Expr) *core.Expr {
	p.expect("for")
	e := node(k, pos)
	e.Name = p.name().text
	p.expect("in")
	switch {
	case p.accept("int"):
	case p.accept("range"):
		e.Args = p.args()
		if len(e.Args) == 1 {
			e.Args = append([]*core.Expr{number(pos, 0)}, e.Args...)
		}
		if len(e.Args) != 2 {
			core.Fail(pos, "syntax", "range takes one or two bounds")
		}
	default:
		e.Args = []*core.Expr{p.or()}
	}
	if p.accept("if") {
		switch c := p.or(); k {
		case core.All:
			body = node(core.Or, pos, node(core.Not, pos, c), body)
		case core.Any:
			body = node(core.And, pos, c, body)
		default:
			e.Args, e.Index = append(e.Args, c), filtered
		}
	}
	e.Args = append(e.Args, body)
	return e
}
