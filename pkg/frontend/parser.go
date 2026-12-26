package frontend

import (
	"cmp"
	"maps"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

type parser struct {
	toks []token
	at   int
	src  *module
	// spec says that this is the file that people read, which has promises only.
	spec bool
	// self is the type whose body is being read, with its type parameters.
	self  *core.Type
	owner []typeParam
	// promises says that an interface is being read, which gives no bodies.
	promises bool
	// ghost says that the statements being read are steps of a proof.
	ghost bool
	// names holds the variables in reach.
	names []map[string]*local
	// choosing says that the else to come belongs to a chosen value and to no try.
	choosing bool
	// asides counts the values without a name.
	asides int
	// loose says that the function has a start that stands alone.
	loose bool
	// brief lets a method of a type in spec.sa be its first line alone, for an
	// interface that the type implements promises the rest.
	brief bool
	// steps holds, for each loop around the statement at hand, what makes the
	// last statement of a round, if there is one that a continue has to run.
	steps []func() *core.Stmt
	// tries counts the tries that were read in a function.
	tries int
	// col is where the lines of the block at hand start.
	col int
	// out takes note of how the text is built, for whoever writes it anew.
	out *Outline
}

// typeParam is a type parameter and the interface it must implement, if any.
type typeParam struct {
	name  string
	bound *token
	// sig is for a parameter of the declaration that is a function.
	sig *signature
}

// decl is what every declaration carries before names are resolved.
type decl struct {
	mod    *module
	params []typeParam
	pos    core.Pos
	// self is what Self means in a method that an interface promises.
	self *core.Type
	// with holds what other names of types mean in it.
	with map[string]*core.Type
}

func (d decl) context(args []*core.Type) context {
	at := context{d.mod, bindings(d.params, args)}
	maps.Copy(at.args, d.with)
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
	// spec says that the file with the promises declares it.
	spec bool
	// bare is a struct that says nothing of how its type is stored.
	bare bool
	// stores says that this is a struct, which gives a type its storage.
	stores bool
	// derived says that the storage follows from the declaration of the type.
	derived bool
	// twin is the type that this one stands for part by part, if it was made
	// because a part is stored in another way.
	twin *typeEntry
}

type defDecl struct {
	decl
	*core.Def
	requires []*core.Expr // where the checks hold
	free     int          // how many of the first checks hold everywhere
	lazy     bool         // whether it is made only when a proof speaks of it
	nameless bool
	owner    string // of a nameless one: the type whose private fields it reads
	promised bool   // whether it says of a stored value what a promise says of what that stands for
}

type specDecl struct {
	promised []*core.Expr // checks of an answer that the spec computes
	free     int          // how many of them hold even where the spec does not
	decl
	*core.Spec
	about *token // the def that a law is for
	// plain says that no other code computes it.
	plain bool
	// steady says that it gives the same whenever it is asked the same.
	steady bool
}

type fnDecl struct {
	decl
	*core.Fn
	implements *token
	// carries says that this is an impl, before it is known of what.
	carries bool
	// pure is the body as one expression, if it is no more than that.
	pure *core.Expr
	// free counts the ensure lines before the first require. They hold for all
	// inputs, and the others only for those that require admits.
	free int
	// contract is what the file with the promises says of a function that
	// changes something.
	contract *fnDecl
	// lazy says that the code is made only when other code needs it.
	lazy bool
	// brief says that a promise is only the first line of a method, which
	// promises what an interface does.
	brief bool
	// spec says that the file with the promises has it.
	spec bool
	// stores says that a struct has it.
	stores bool
	// nameless says that an expression makes it, and owner is the type whose
	// private fields it reads.
	nameless bool
	owner    string
}

type interfaceDecl struct {
	decl
	name string
	defs []*defDecl
	fns  []*fnDecl
	sig  *signature // of an interface that only a function has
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
	open       map[string]bool    // the names in the file with the promises, and whether other modules can use them
	contracts  []*fnDecl          // what that file says of functions that change something
	uses       map[string]token   // short name to module path
	seen       map[string]*module // what uses names
	embedded   map[string]bool    // the paths whose files the module has
	language   bool               // whether it declares what belongs to the language
}

var reserved = map[string]bool{}

// Reserved says that a word cannot be a name.
func Reserved(word string) bool { return reserved[word] }

func init() {
	for _, w := range strings.Fields(`
		fn impl law type struct interface proof mut take view private if elif else while for in range
		return break continue pass require ensure invariant decreases implements assert and or not
		all any old len int bool float u8 u16 u32 u64 List Bytes true false result match case is const use extern parallel try`) {
		reserved[w] = true
	}
}

// builtin has the functions of the language whose names can also be given to
// variables, fields and methods, because only a call with "(" means them.
var builtin = map[string]bool{"set": true, "size": true, "hash": true, "embed": true}

// callable refuses the name of such a function for another one, which nobody
// could call.
func callable(pos core.Pos, name string) {
	if builtin[name] {
		core.Fail(pos, "syntax", "%s is a function of the language, so nothing else that is called can have this name", name)
	}
}

func (p *parser) peek() token { return p.toks[p.at] }

// ahead gives the word that comes n words later, or the end of the file.
func (p *parser) ahead(n int) token { return p.toks[min(p.at+n, len(p.toks)-1)] }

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
	"forall":  "; write all(p(x) for x in xs)",
	"exists":  "; write any(p(x) for x in xs)",
	"True":    "; write true", "False": "; write false",
	"def": "; write fn", "spec": "; write fn", "let": "; write name = value, or mut name = value", "enum": "; write type",
	"check": "; write ensure", "ensures": "; write ensure", "requires": "; write require", "always": "; write invariant",
	"i64": "; write int", "list": "; write List[T]", "bytes": "; write Bytes", "{": "; blocks are indented after a colon",
	"null": "; there is no null: write None, which is an Option[T]",
	"try":  "; try stands before a call and hands its failure to the caller, so nothing can have this name", "except": "; write match, with case Err(why)", "raise": "; write return Err(...)",
}

func (p *parser) name() token {
	t := p.next()
	if t.kind != 'n' || reserved[t.text] {
		core.Fail(t.pos, "syntax", "expected a name, found %q%s", t.text, foreign[t.text])
	}
	return t
}

// path parses a name that may start with the name of a module or a type.
func (p *parser) path() token {
	t := p.peek()
	if builtinTypes[t.text] != nil && p.ahead(1).text == "." {
		p.next()
	} else {
		t = p.name()
	}
	if t.text == latestType {
		p.src.uses[coroutinesUse] = token{text: coroutinesPath, pos: t.pos}
	}
	if p.is(".") {
		p.next()
		t.text += "." + p.name().text
	}
	return t
}

// ends requires that a statement or field is over at the end of its line.
func (p *parser) ends() {
	if t := p.peek(); !t.newline {
		if t.text == ";" {
			core.Fail(t.pos, "syntax", "a line ends without a semicolon")
		}
		core.Fail(t.pos, "syntax", "expected the end of the line, found %q%s", t.text, foreign[t.text])
	}
}

// indent is how much further to the right the lines of a block start.
const indent = 4

// block reads the lines that follow a colon, indented by one step from column
// of, and gives each to item.
func (p *parser) block(of int, item func()) {
	p.expect(":")
	first := p.peek()
	if !first.newline {
		core.Fail(first.pos, "syntax", "what follows a colon starts on a line of its own")
	}
	if first.col != of+indent {
		core.Fail(first.pos, "syntax", "expected a block that is indented by %d spaces", indent)
	}
	outer := p.col
	p.col = first.col
	defer func() { p.col = outer }()
	for p.peek().col == of+indent && p.peek().kind != 'e' {
		p.out.line(p.at, of/indent+1)
		item()
		p.ends()
	}
	if t := p.peek(); t.col > of && t.kind != 'e' {
		core.Fail(t.pos, "syntax", "this line is indented like none before it")
	}
}

func kind(k core.TypeKind) *core.Type { return &core.Type{Kind: k} }

// typ parses a type as code that runs has it. Names in it are not resolved yet.
func (p *parser) typ() *core.Type {
	t := p.next()
	switch {
	case t.kind != 'n':
	case t.text == "fn":
		core.Fail(t.pos, "syntax", "a function can be a parameter, and no part of another type")
	case t.text == "bool":
		return kind(core.Bool)
	case t.text == "float":
		return float
	case t.text == "int":
		return word64
	case t.text == "Bytes":
		return ownBytes
	case t.text == "List":
		p.expect("[")
		e := p.typ()
		p.expect("]")
		return &core.Type{Kind: core.Vec, Elem: e}
	case (t.text == "u8" || t.text == "u16" || t.text == "u32" || t.text == "u64" || t.text == "view") && p.spec:
		core.Fail(t.pos, "syntax", "%s says how a value is stored, which is for a struct or an impl to say", t.text)
	case t.text == "view":
		v := p.typ()
		if v.Kind == core.Named {
			return &core.Type{Kind: core.Lent, Elem: v}
		}
		if v.Kind != core.Vec {
			core.Fail(t.pos, "reference", "view takes a list or a declared type, as in view List[int]")
		}
		return &core.Type{Kind: core.Slice, Elem: v.Elem}
	case t.text == "u8" || t.text == "u16" || t.text == "u32" || t.text == "u64":
		return builtinTypes[t.text]
	case t.text == selfType && p.self != nil:
		return p.self
	case !reserved[t.text]:
		p.at--
		out := &core.Type{Kind: core.Named, Name: p.path().text}
		if p.is("[") && !p.peek().newline {
			p.list("[", "]", func() { out.Args = append(out.Args, p.typ()) })
		}
		if out.Name == senderType || out.Name == receiverType {
			p.src.uses[errorsUse] = token{text: errorsPath, pos: t.pos}
		}
		return out
	}
	core.Fail(t.pos, "syntax", "expected a type, such as int, bool, float, Bytes, List[int] or a declared one, found %q%s", t.text, foreign[t.text])
	return nil
}

// meant gives the type that specifications have for one of code that runs.
func meant(t *core.Type) *core.Type {
	switch {
	case t == nil:
		return nil
	case t.IsInt():
		return integer
	case t.Kind == core.Lent:
		return meant(t.Elem)
	case t.IsSeq():
		return &core.Type{Kind: core.List, Elem: meant(t.Elem)}
	case t.Kind == core.Named && builtinTypes[t.Name] != nil:
		return builtinTypes[t.Name].Logic()
	case t.Kind == core.Named:
		out := *t
		out.Args = nil
		for _, a := range t.Args {
			out.Args = append(out.Args, meant(a))
		}
		return &out
	}
	return t
}

// meanings gives parameters as specifications have them.
func meanings(ps []core.Param) []core.Param {
	out := make([]core.Param, len(ps))
	for i, q := range ps {
		out[i] = core.Param{Name: q.Name, Type: meant(q.Type), Private: q.Private}
	}
	return out
}

// meantFields does the same for the fields of a type, which say which of them
// exist only in proofs.
func meantFields(ps []core.Param) []core.Param {
	out := meanings(ps)
	for i, q := range ps {
		out[i].Ghost = q.Ghost
	}
	return out
}

func (p *parser) list(open, close string, item func()) {
	p.expect(open)
	p.out.open(p.at - 1)
	for !p.is(close) {
		p.within(func() *core.Expr { item(); return nil })
		if !p.accept(",") {
			break
		}
		if p.is(close) {
			p.out.needless(p.at - 1)
		} else {
			p.out.mayBreak(p.at)
		}
	}
	p.expect(close)
	p.out.close(p.at - 1)
}

// typeParams parses [T, U: Interface] after a name.
func (p *parser) typeParams() []typeParam {
	out := p.owner[:len(p.owner):len(p.owner)]
	if !p.is("[") {
		return out
	}
	p.list("[", "]", func() {
		q := typeParam{name: p.fresh().text}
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

func (p *parser) params(types *[]typeParam) []core.Param {
	var out []core.Param
	p.list("(", ")", func() {
		q := core.Param{Mode: unsettled}
		switch {
		case p.accept("proof"):
			q.Mode, q.Ghost = core.Own, true
		case p.accept("mut"):
			q.Mode = core.MutRef
		case p.accept("take"):
			q.Mode = core.Own
		}
		n := p.fresh()
		q.Name = n.text
		if q.Name == "self" {
			if p.self == nil || len(out) > 0 {
				core.Fail(n.pos, "syntax", "self is the first parameter of a method")
			}
			q.Type = p.self
		} else {
			p.expect(":")
			if t := p.peek(); p.is("mut") || p.is("&") {
				core.Fail(t.pos, "syntax", "write mut or take before the name of the parameter")
			}
			if at := p.peek(); at.text == "fn" && at.kind == 'n' {
				if types == nil || q.Mode != unsettled {
					core.Fail(at.pos, "syntax", "a function is only read, by a fn or a law of its own name")
				}
				q.Type = named(hidden(q.Name))
				*types = append((*types)[:len(*types):len(*types)], typeParam{name: q.Type.Name, sig: p.signature()})
			} else {
				q.Type = p.typ()
			}
		}
		if q.Ghost {
			q.Type = meant(q.Type)
		}
		if p.spec && !p.promises && q.Mode == core.Own && !q.Ghost {
			core.Fail(n.pos, "syntax", "take is about memory, so it belongs in the impl")
		}
		out = append(out, q)
	})
	return out
}

func (p *parser) variant(name string) core.Variant {
	v := core.Variant{Name: name}
	if p.is("(") {
		p.list("(", ")", func() {
			private := p.accept("private")
			ghost := p.accept("proof")
			q := core.Param{Name: p.fresh().text, Private: private, Ghost: ghost}
			p.expect(":")
			q.Type = p.typ()
			v.Fields = append(v.Fields, q)
		})
	}
	return v
}

func (p *parser) constant() {
	n := p.fresh()
	p.expect("=")
	if p.src.consts[n.text] != nil {
		core.Fail(n.pos, "duplicate", "the constant %s is declared twice", n.text)
	}
	p.src.consts[n.text] = p.expr()
}

// use parses "use std.map", after which map names the module, or "use std.map as
// tree", after which tree does.
func (p *parser) use() {
	t := p.name()
	short := t.text
	for p.accept(".") {
		short = p.name().text
		t.text += "/" + short
	}
	if p.is("as") && !p.peek().newline {
		p.next()
		short = p.fresh().text
	}
	if old, ok := p.src.uses[short]; ok && old.text != t.text {
		core.Fail(t.pos, "duplicate", "two modules are called %s; give one another name, as in use %s as other", short, strings.ReplaceAll(t.text, "/", "."))
	}
	p.src.uses[short] = t
}

func (p *parser) exprs() []*core.Expr {
	from, parts := p.at, []int(nil)
	out := []*core.Expr{p.expr()}
	for p.accept(",") {
		parts = append(parts, p.at)
		out = append(out, p.expr())
	}
	p.out.joined(from, p.at, parts)
	return out
}

// open takes note of a name that the file with the promises declares.
func (p *parser) open(name string, private bool) {
	if p.spec {
		p.src.open[name] = !private
	}
}

// private reads the mark of a name that is only there to say what others do.
func (p *parser) private() bool {
	t := p.peek()
	if !p.accept("private") {
		return false
	}
	if !p.spec {
		core.Fail(t.pos, "syntax", "other modules see only what %s declares, so nothing else needs to be private", specFile)
	}
	p.toks[p.at].col = t.col // the block that follows is indented from the mark
	return true
}

// specFile is the name of the file with the promises of a module.
const specFile = "spec.sa"

// file reads the declarations of a file.
func (p *parser) file() {
	for p.peek().kind != 'e' {
		if t := p.peek(); t.col != 1 {
			core.Fail(t.pos, "syntax", "a declaration starts at the start of a line")
		}
		p.col = 1
		p.out.line(p.at, 0)
		private := p.private()
		t, at := p.peek(), p.at+1
		if t.text == "extern" {
			if at++; p.toks[min(p.at+1, len(p.toks)-1)].text == slow {
				at++
			}
		} else if t.text == steady && p.ahead(1).text == "fn" {
			at++
		}
		name := p.toks[min(at, len(p.toks)-1)].text
		if private && (t.text == "use") {
			core.Fail(t.pos, "syntax", "%s cannot be private", t.text)
		}
		p.open(name, private)
		switch t.text {
		case "use":
			p.next()
			p.use()
		case "const":
			p.next()
			p.constant()
		case "type":
			p.declareType()
		case "interface":
			p.interfaces()
		case "law":
			p.law()
		case steady:
			p.next()
			if !p.spec || !p.is("fn") {
				core.Fail(t.pos, "syntax", "pure stands before a fn of %s, and says that its result depends on nothing but its parameters", specFile)
			}
			p.toks[p.at].col = t.col
			p.promise()
			p.steady(t.pos)
		case "fn":
			if p.spec {
				p.promise()
			} else {
				p.src.fns = append(p.src.fns, p.function())
			}
		case "impl", "proof", "struct", "extern":
			if p.spec && t.text != "extern" {
				core.Fail(t.pos, "syntax", "%s says what is true; how it is done, and why it is right, is for the other files", specFile)
			}
			if t.text == "struct" {
				p.structure()
				break
			}
			if t.text == "extern" && p.ahead(1).text == "const" {
				p.condition()
				break
			}
			p.src.fns = append(p.src.fns, p.function())
		default:
			core.Fail(t.pos, "syntax", "expected fn, impl, law, proof, type, struct, interface, const or use, found %q%s", t.text, foreign[t.text])
		}
		p.ends()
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

// cases reads what follows "type NAME" or "struct NAME": the fields of a
// record, the cases of a choice, or another type.
func (p *parser) cases(d *typeDecl) (alias *core.Type, out []core.Variant) {
	if p.is("(") {
		d.Struct = true
		return nil, []core.Variant{p.variant(d.Name)}
	}
	p.expect("=")
	t, after := p.peek(), p.ahead(1)
	if t.text == "int" || t.text == "bool" || t.text == "float" || t.text == "Bytes" || t.text == "List" || after.text == "." || after.text == "[" && !after.newline {
		return p.typ(), nil
	}
	if p.accept("|") {
		p.out.needless(p.at - 1)
	}
	from, bars := p.at, []int(nil)
	out = append(out, p.variant(p.fresh().text))
	for p.accept("|") {
		bars = append(bars, p.at-1)
		out = append(out, p.variant(p.fresh().text))
	}
	p.out.joined(from, p.at, bars)
	return nil, out
}

func (p *parser) implementing(d *typeDecl) {
	if p.accept("implements") {
		d.implements = append(d.implements, p.path())
		for p.accept(",") {
			d.implements = append(d.implements, p.path())
		}
	}
}

func (p *parser) declareType() {
	at := p.next()
	d := &typeDecl{decl: decl{mod: p.src, pos: at.pos}, TypeDecl: &core.TypeDecl{Pos: at.pos}, spec: p.spec}
	d.Name = p.fresh().text
	d.params = p.typeParams()
	var cases []core.Variant
	if d.alias, cases = p.cases(d); d.alias != nil {
		p.src.logic = append(p.src.logic, d)
		p.implementing(d)
		if p.is(":") {
			p.inside(d.Name, d.params, func() {
				p.block(at.col, func() { p.member(d, false) })
			})
		}
		return
	}
	for _, v := range cases {
		p.open(v.Name, !p.src.open[d.Name])
	}
	p.implementing(d)
	if p.is(":") {
		p.inside(d.Name, d.params, func() {
			p.block(at.col, func() { p.member(d, false) })
		})
	}
	d.Machine = cases
	if p.spec {
		logic := &typeDecl{decl: d.decl, TypeDecl: &core.TypeDecl{Pos: d.Pos, Name: d.Name, Struct: d.Struct}, spec: true}
		for _, v := range cases {
			logic.Logic = append(logic.Logic, core.Variant{Name: v.Name, Fields: meantFields(v.Fields)})
		}
		p.src.logic = append(p.src.logic, logic)
		d.derived = true
	}
	p.src.machine = append(p.src.machine, d)
}

// structure reads how the values of a type are stored and what its methods do.
func (p *parser) structure() {
	at := p.next()
	var names []token
	for first := true; first || p.accept(","); first = false {
		if t := p.peek(); builtinTypes[t.text] != nil {
			names = append(names, p.next())
		} else {
			names = append(names, p.fresh())
		}
	}
	if builtinTypes[names[0].text] != nil {
		p.extend(at, names)
		return
	}
	d := &typeDecl{decl: decl{mod: p.src, pos: at.pos}, TypeDecl: &core.TypeDecl{Pos: at.pos, Struct: true}, stores: true}
	d.Name = names[0].text
	d.params = p.typeParams()
	if p.is("=") {
		d.Struct = false
		var alias *core.Type
		if alias, d.Machine = p.cases(d); alias != nil {
			core.Fail(at.pos, "syntax", "a struct has fields or cases of its own")
		}
	}
	p.implementing(d)
	if d.Machine == nil {
		d.Machine = []core.Variant{{Name: d.Name}}
	}
	if p.is(":") {
		p.inside(d.Name, d.params, func() {
			p.block(at.col, func() { p.member(d, true) })
		})
	}
	d.bare = d.Struct && len(d.Machine[0].Fields) == 0 && d.Model == nil
	p.src.machine = append(p.src.machine, d)
}

// member reads a line in the body of a type: a method, what always holds, or
// how a struct stores its values.
func (p *parser) member(d *typeDecl, stores bool) {
	private := p.is("private") && p.ahead(1).text == "fn" && p.private()
	t, after := p.peek(), p.ahead(1).text
	switch {
	case p.is("fn") || p.is("impl") || p.is("proof") && (p.spec || p.ahead(2).text != ":"):
		if p.spec && t.text != "fn" {
			core.Fail(t.pos, "syntax", "%s says what is true; how it is done, and why it is right, is for the other files", specFile)
		}
		p.brief = p.spec && len(d.implements) > 0
		f := p.function()
		p.brief = false
		if f.Name == dropping && stores {
			p.drops(f)
		}
		f.Self, f.Name, f.stores = d.Name, d.Name+"."+f.Name, stores
		switch p.open(f.Name, private); {
		case p.spec && f.pure == nil:
			p.src.contracts = append(p.src.contracts, f)
		case d.alias != nil:
			core.Fail(f.Pos, "syntax", "%s stands for another type, so here its methods say with require and ensure what they do", d.Name)
		default:
			p.src.fns = append(p.src.fns, f)
		}
	case p.accept("invariant"):
		d.Always = append(d.Always, p.expr())
	case stores && t.text == "self" && after == "=":
		p.next()
		p.next()
		if d.Model != nil {
			core.Fail(t.pos, "duplicate", "%s says twice what it stands for", d.Name)
		}
		d.Model = p.expr()
	case stores:
		private := p.accept("private")
		ghost := p.accept("proof")
		q := core.Param{Name: p.fresh().text, Private: private, Ghost: ghost}
		p.expect(":")
		q.Type = p.typ()
		d.Machine[0].Fields = append(d.Machine[0].Fields, q)
	default:
		core.Fail(t.pos, "syntax", "expected fn or invariant, found %q", t.text)
	}
}

// extend reads "struct int, u8 implements NAME:", which gives types that the
// language has by itself what an interface asks for.
func (p *parser) extend(at token, names []token) {
	if !p.src.std() {
		core.Fail(at.pos, "syntax", "only the standard library gives %s methods", names[0].text)
	}
	p.expect("implements")
	of, from := p.path(), p.at
	for _, t := range names {
		p.at = from
		n := t.text
		if n == "int" {
			n = "i64"
		} else if n == "Bytes" {
			n = "bytes"
		}
		d := &typeDecl{decl: decl{mod: p.src, pos: t.pos}, TypeDecl: &core.TypeDecl{Pos: t.pos, Name: n}, implements: []token{of}}
		p.inside(n, nil, func() {
			p.block(at.col, func() {
				f := p.function()
				f.Self, f.Name = n, n+"."+f.Name
				p.src.fns = append(p.src.fns, f)
			})
		})
		p.src.extended = append(p.src.extended, d)
	}
}

// interfaces reads what an interface asks of a type: functions, of which one
// that changes nothing and says nothing of its result can be used in specs and
// proofs as well, functions for proofs only, and laws.
func (p *parser) interfaces() {
	at := p.next()
	d := &interfaceDecl{decl: decl{mod: p.src, pos: at.pos}, name: p.fresh().text}
	d.params = p.typeParams()
	p.promises = true
	p.inside(selfType, d.params, func() {
		p.block(at.col, func() {
			if p.is("law") {
				d.fns = append(d.fns, p.promisedLaw())
				return
			}
			proof := p.is("proof")
			f := p.function()
			changes := f.Result.Kind == core.Unit || slices.ContainsFunc(f.Params, func(p core.Param) bool { return p.Mode == core.MutRef })
			if !proof && (changes || len(f.Requires)+len(f.Ensures) > 0) {
				d.fns = append(d.fns, f)
				return
			}
			def := f.def()
			def.Ghost = !p.spec
			d.defs = append(d.defs, def)
			if !proof {
				f.Ensures = []*core.Expr{f.equals()}
				d.fns = append(d.fns, f)
			}
		})
	})
	p.promises = false
	p.src.interfaces = append(p.src.interfaces, d)
}

func (p *parser) promisedLaw() *fnDecl {
	at := p.next()
	f := &fnDecl{decl: decl{mod: p.src, pos: at.pos}, Fn: &core.Fn{Pos: at.pos, Proof: true, Result: nothing}}
	f.Name = p.fresh().text
	f.Params = meanings(p.params(nil))
	p.block(at.col, func() {
		if p.accept("require") {
			f.Requires = append(f.Requires, p.expr())
			return
		}
		p.expect("ensure")
		f.Ensures = append(f.Ensures, p.expr())
	})
	return f
}

// selfType names, within a type, the type itself.
const selfType = "Self"

// def gives a function the form that specifications and proofs use.
func (f *fnDecl) def() *defDecl {
	d := &defDecl{decl: f.decl, requires: f.Requires, free: f.free, Def: &core.Def{
		Pos: f.Pos, Name: f.Name, Params: meanings(f.Params), Result: meant(f.Result), ResultName: "result",
		Decreases: f.Decreases, Body: f.pure, Checks: f.Ensures,
	}}
	return d
}

// equals says that f gives what the def with its name gives. If f changes a
// parameter instead, this then has the value that the def gives.
func (f *fnDecl) equals() *core.Expr {
	call, answer := node(core.Call, f.Pos), node(core.Var, f.Pos)
	call.Name, answer.Name = f.Name, "result"
	for _, q := range f.Params {
		v := node(core.Var, f.Pos)
		if v.Name = q.Name; q.Mode == core.MutRef && f.Result.Kind == core.Unit {
			v.Kind, answer.Name = core.Old, q.Name
		}
		call.Args = append(call.Args, v)
	}
	if len(f.Params) > 0 && f.Params[0].Name == "self" {
		call.Kind = core.Method
		call.Name = f.Name[strings.IndexByte(f.Name, '.')+1:]
	} else {
		for _, q := range f.params {
			if q.sig == nil { // a function is known from the argument
				call.Targs = append(call.Targs, &core.Type{Kind: core.Named, Name: q.name})
			}
		}
	}
	return node(core.Eq, f.Pos, answer, call)
}

// promise reads a function of the file with the promises: what it gives, or
// what is true of all that it may give.
func (p *parser) promise() {
	f := p.function()
	if of, _, ok := strings.Cut(f.Name, "."); ok {
		d := f.def()
		if d.Body == nil {
			core.Fail(f.Pos, "syntax", "a method of %s needs a body", of)
		}
		p.src.defs = append(p.src.defs, d)
		return
	}
	acts := slices.ContainsFunc(f.Ensures, func(e *core.Expr) bool { return e.Reads(core.ActsName) }) &&
		!slices.ContainsFunc(f.Params, func(q core.Param) bool { return q.Name == core.ActsName })
	if acts && f.pure != nil {
		core.Fail(f.Pos, "acts", "%s says what it gives with a body, which does nothing outside of the program; say what is true of the result with ensure instead", f.Name)
	}
	if f.pure == nil && (acts || f.Result.Kind == core.Unit || slices.ContainsFunc(f.Params, func(q core.Param) bool { return q.Ghost || q.Mode != unsettled })) {
		p.src.contracts = append(p.src.contracts, f)
		return
	}
	s := &specDecl{decl: f.decl, Spec: &core.Spec{Pos: f.Pos, Name: f.Name, Params: meanings(f.Params), Requires: f.Requires, Decreases: f.Decreases}}
	s.Result = core.Param{Name: "result", Type: meant(f.Result)}
	if f.pure != nil {
		s.Returns, s.promised, s.free = f.pure, f.Ensures, f.free
	} else if s.Checks = f.Ensures; len(s.Checks) == 0 {
		core.Fail(f.Pos, "syntax", "%s says nothing of its result", f.Name)
	}
	p.src.specs = append(p.src.specs, s)
	if f.pure != nil {
		// Code that calls it runs what it says, unless there is an impl.
		f.lazy, f.implements = true, &token{text: f.Name, pos: f.Pos}
		f.Requires, f.Ensures = nil, nil
		p.src.fns = append(p.src.fns, f)
	}
}

func (p *parser) law() {
	at := p.next()
	s := &specDecl{decl: decl{mod: p.src, pos: at.pos}, Spec: &core.Spec{Pos: at.pos, Law: true}}
	if !p.spec {
		core.Fail(at.pos, "syntax", "a law is a promise, so it belongs in %s; what only a proof needs is a proof", specFile)
	}
	s.Name = p.fresh().text
	callable(s.Pos, s.Name)
	s.params = p.typeParams()
	s.Params = meanings(p.params(&s.params))
	s.Result = core.Param{Name: "result", Type: nothing}
	if p.accept("for") {
		of := p.path()
		s.about = &of
	}
	// Names given to values hold for all that follows them.
	var named []*core.Expr
	p.enter()
	p.block(at.col, func() {
		switch {
		case p.accept("require"):
			s.Requires = append(s.Requires, p.expr())
		case p.accept("ensure"):
			e := p.expr()
			for i := len(named) - 1; i >= 0; i-- {
				in := duplicate(named[i])
				in.Args = append(in.Args, e)
				e = in
			}
			s.Checks = append(s.Checks, e)
		default:
			n := p.fresh()
			p.expect("=")
			named = append(named, node(core.LetIn, n.pos, p.expr()))
			named[len(named)-1].Name = n.text
			p.know(n, false)
		}
	})
	p.leave()
	if len(s.Checks) == 0 {
		core.Fail(s.Pos, "syntax", "a law has an ensure line")
	}
	p.src.specs = append(p.src.specs, s)
}

// function reads a fn, an impl or a proof.
func (p *parser) function() *fnDecl {
	at := p.peek()
	p.tries, p.asides = 0, 0
	f := &fnDecl{decl: decl{mod: p.src, pos: at.pos}, Fn: &core.Fn{Pos: at.pos, Result: nothing}, spec: p.spec}
	proof := false
	switch {
	case p.accept("extern"):
		p.system(at.pos)
		f.Extern = true
		f.Slow = p.accept(slow)
		// The system takes its values as they are stored.
		defer func(spec bool) { p.spec = spec }(p.spec)
		p.spec = false
		p.expect("fn")
	case p.accept("impl"):
		f.carries = true
	case p.accept("proof"):
		proof = true
	default:
		p.expect("fn")
	}
	defer func(loose bool) { p.loose = loose }(p.loose)
	p.loose = false
	self := p.self
	if p.self != nil && p.accept("len") {
		f.Name = "len" // x.len() cannot be mistaken for len(x)
	} else {
		if f.Name = p.peek().text; owned[f.Name] {
			p.fresh()
		}
		f.Name = p.path().text
		callable(f.Pos, f.Name)
	}
	if of, rest, ok := strings.Cut(f.Name, "."); ok {
		b := builtinTypes[of]
		if b == nil || !p.src.std() || !p.spec || self != nil {
			core.Fail(f.Pos, "syntax", "a method belongs in the block of its type")
		}
		p.self = b.Logic()
		if of == "Bytes" {
			f.Name = "bytes." + rest
		}
	}
	f.params = p.typeParams()
	if of := &f.params; p.promises {
		f.Params = p.params(nil)
	} else {
		f.Params = p.params(of)
	}
	p.self = self
	outer := p.names
	p.names = []map[string]*local{{}}
	for _, q := range f.Params {
		p.names[0][q.Name] = &local{mut: q.Mode == core.MutRef, read: true}
	}
	answer := "result"
	if p.accept("->") {
		if p.ahead(1).text == ":" && !p.ahead(2).newline {
			answer = p.name().text
			p.expect(":")
		}
		f.Result = p.typ()
		if p.is("from") {
			p.next()
			f.From = append(f.From, p.name().text)
			for p.accept(",") {
				f.From = append(f.From, p.name().text)
			}
		}
	}
	bare := p.promises || f.Extern
	f.Proof = proof && !(p.promises && f.Result.Kind != core.Unit)
	if f.Proof {
		f.Params = meanings(f.Params)
	}
	p.ghost = proof
	f.brief = p.brief && !p.is(":")
	if (bare || f.brief) && !p.is(":") {
		p.names, p.ghost = outer, false
		p.reached(f)
		return f
	}
	p.block(at.col, func() {
		t := p.peek()
		switch {
		case f.Body == nil && p.accept("require"):
			f.Requires = append(f.Requires, p.expr())
		case f.Body == nil && p.accept("ensure"):
			e := p.expr()
			if answer != "result" {
				e = renamed(e, answer, "result")
			}
			f.Ensures = append(f.Ensures, e)
			if len(f.Requires) == 0 {
				f.free++
			}
		case p.spec && f.Body != nil && p.accept("ensure"):
			// It speaks of the names before it.
			e := p.expr()
			for i := len(f.Body) - 1; i >= 0; i-- {
				e = node(core.LetIn, f.Body[i].Pos, duplicate(f.Body[i].Expr), e)
				if e.Name = f.Body[i].Name; f.Body[i].Kind != core.Let {
					core.Fail(t.pos, "syntax", "ensure comes before what a function does")
				}
			}
			f.Ensures = append(f.Ensures, renamed(e, answer, "result"))
		case f.Extern && t.kind == 'n' && !reserved[t.text]:
			p.entry(f)
		case f.Body == nil && p.accept("decreases"):
			f.Decreases = p.exprs()
		case bare:
			core.Fail(t.pos, "syntax", "this says what a function does, not how, so it has require and ensure lines only")
		default:
			f.Body = append(f.Body, p.stmt()...)
		}
	})
	p.leave()
	f.Body = p.tried(f.Body)
	if p.loose {
		f.Body = append([]*core.Stmt{crew(at.pos)}, f.Body...)
	}
	p.names, p.ghost = outer, false
	p.reached(f)
	if p.spec && len(f.Ensures) > 0 && !slices.ContainsFunc(f.Body, func(s *core.Stmt) bool { return s.Kind != core.Let }) {
		f.Body = nil // names that only the ensure lines use
	}
	if len(f.Body) == 0 {
		f.Body = []*core.Stmt{}
	}
	if !proof && !slices.ContainsFunc(f.Params, func(q core.Param) bool { return q.Ghost || q.Mode != unsettled }) {
		f.pure = pure(f.Body)
	}
	if f.pure == nil && f.free > 0 && len(f.Requires) > 0 {
		core.Fail(f.Ensures[0].Pos, "syntax", "an ensure before require says what holds for all inputs, which takes a body of names, if, match and return only; put this one after require")
	}
	if p.spec && f.pure == nil && len(f.Body) > 0 {
		core.Fail(f.Pos, "syntax", "%s says what a function gives with names, if, match and return; put other code in an impl", specFile)
	}
	if !p.spec && !bare && !proof && f.Result.Kind != core.Unit && len(f.Body) == 0 {
		core.Fail(f.Pos, "missing-return", "%s ends without returning a value", f.Name)
	}
	return f
}

// renamed puts one name in the place of another.
func renamed(e *core.Expr, from, to string) *core.Expr {
	if e.Kind == core.Var && e.Name == from {
		e.Name = to
	}
	for _, a := range e.Args {
		renamed(a, from, to)
	}
	for _, a := range e.Arms {
		if a.Result != nil {
			renamed(a.Result, from, to)
		}
	}
	return e
}

// pure gives the value of statements that do nothing but compute it, or nil.
func pure(b []*core.Stmt) *core.Expr {
	if len(b) == 0 {
		return nil
	}
	s, rest := b[0], b[1:]
	switch s.Kind {
	case core.Return:
		if len(rest) == 0 {
			return s.Expr
		}
	case core.Let:
		if s.Mut || s.Ghost || s.Type != nil {
			return nil
		}
		if then := pure(rest); then != nil {
			e := node(core.LetIn, s.Pos, s.Expr, then)
			e.Name = s.Name
			return e
		}
	case core.If:
		gone(s.Then, rest)
		gone(s.Else, rest)
		a, b := pure(append(slices.Clone(s.Then), rest...)), pure(append(slices.Clone(s.Else), rest...))
		if ends(s.Then) {
			a = pure(s.Then)
		}
		if ends(s.Else) {
			b = pure(s.Else)
		}
		if a != nil && b != nil {
			return node(core.Cond, s.Pos, s.Expr, a, b)
		}
	case core.Match:
		if s.Take && !strings.HasPrefix(s.Expr.Name, ".try") {
			return nil
		}
		e := node(core.Case, s.Pos, s.Expr)
		for _, a := range s.Arms {
			body := a.Body
			gone(body, rest)
			if !ends(body) {
				body = append(slices.Clone(body), rest...)
			}
			r := pure(body)
			if r == nil {
				return nil
			}
			e.Arms = append(e.Arms, &core.Arm{Pos: a.Pos, Name: a.Name, Binds: a.Binds, Result: r})
		}
		return e
	}
	return nil
}

// gone refuses a name of a block in what comes after the block.
func gone(block, rest []*core.Stmt) {
	if len(rest) == 0 || ends(block) {
		return
	}
	for _, s := range block {
		if s.Kind != core.Let {
			continue
		}
		if at := spoken(rest, s.Name); at != nil {
			core.Fail(at.Pos, "unknown-name", "%s is a name of the block above and ends with it; write %s = ... if ... else ... to choose a value", s.Name, s.Name)
		}
	}
}

// spoken finds where statements speak of a name that they do not give.
func spoken(b []*core.Stmt, name string) *core.Expr {
	for _, s := range b {
		if at := mention(s.Expr, name); at != nil {
			return at
		}
		if s.Kind == core.Let && s.Name == name {
			return nil
		}
		if at := cmp.Or(spoken(s.Then, name), spoken(s.Else, name)); at != nil {
			return at
		}
		for _, a := range s.Arms {
			if at := spoken(a.Body, name); at != nil && !slices.Contains(a.Binds, name) {
				return at
			}
		}
	}
	return nil
}

// mention finds where an expression speaks of a name that it does not give.
func mention(e *core.Expr, name string) *core.Expr {
	if e == nil {
		return nil
	}
	args := e.Args
	switch e.Kind {
	case core.Var:
		if e.Name == name {
			return e
		}
	case core.All, core.Any, core.Total, core.Each, core.LetIn:
		if e.Name == name {
			args = args[:len(args)-1]
		}
	}
	for _, a := range args {
		if at := mention(a, name); at != nil {
			return at
		}
	}
	for _, a := range e.Arms {
		if at := mention(a.Result, name); at != nil && !slices.Contains(a.Binds, name) {
			return at
		}
	}
	return nil
}

// ends says whether nothing after the statements can run.
func ends(b []*core.Stmt) bool {
	if len(b) == 0 {
		return false
	}
	s := b[len(b)-1]
	switch s.Kind {
	case core.Return:
		return true
	case core.If:
		return ends(s.Then) && ends(s.Else)
	case core.Match:
		return !slices.ContainsFunc(s.Arms, func(a *core.Arm) bool { return !ends(a.Body) })
	}
	return false
}

func (p *parser) pattern() (a *core.Arm, names []token) {
	n := p.path()
	p.valued(n)
	a = &core.Arm{Pos: n.pos, Name: n.text}
	if p.is("(") {
		p.list("(", ")", func() {
			n := p.fresh()
			names = append(names, n)
			a.Binds = append(a.Binds, n.text)
		})
	}
	return a, names
}

// scope reads statements whose names are gone after them.
func (p *parser) scope(of int, known ...token) []*core.Stmt {
	p.enter()
	for _, n := range known {
		p.know(n, false)
	}
	var out []*core.Stmt
	p.block(of, func() { out = append(out, p.stmt()...) })
	p.leave()
	return p.tried(out)
}

func (p *parser) stmt() []*core.Stmt {
	t := p.peek()
	s := &core.Stmt{Pos: t.pos}
	one := []*core.Stmt{s}
	after := p.ahead(1).text
	switch {
	case p.opens():
		return p.channel()
	case p.ghost && p.is(core.ActsName) && after == "+=":
		p.system(t.pos)
		s.Kind, s.Ghost, s.Place = core.Assign, true, p.expr()
		p.next()
		s.Expr = node(core.Add, t.pos, duplicate(s.Place), p.expr())
	case p.is("mut") || t.kind == 'n' && !reserved[t.text] && (after == "=" || after == ":"):
		p.binding(s)
	case p.is("proof"):
		p.next()
		if p.ghost {
			core.Fail(t.pos, "syntax", "this is part of a proof already")
		}
		p.ghost = true
		var out []*core.Stmt
		p.block(t.col, func() { out = append(out, p.stmt()...) })
		for _, s := range out {
			if tries(s.Expr) {
				misplacedTry(s.Pos)
			}
		}
		p.ghost = false
		return out
	case p.accept("assert"):
		s.Kind, s.Ghost, s.Expr = core.Assert, true, p.expr()
		if p.is(":") {
			outer := p.ghost
			p.ghost = true
			p.enter()
			if s.Expr.Kind == core.All {
				p.names[len(p.names)-1][s.Expr.Name] = &local{read: true}
			}
			s.Then = p.scope(t.col)
			p.leave()
			p.ghost = outer
		}
	case p.accept("pass"):
		return nil
	case p.accept("break"):
		s.Kind = core.Break
	case p.accept("continue"):
		s.Kind = core.Continue
		if n := len(p.steps); n > 0 && p.steps[n-1] != nil {
			one = []*core.Stmt{p.steps[n-1](), s}
		}
	case p.accept("return"):
		s.Kind = core.Return
		if !p.peek().newline {
			s.Expr = p.expr()
		}
	case p.accept("if") || p.accept("elif"):
		s.Kind, s.Expr = core.If, p.expr()
		s.Then = p.scope(t.col)
		if e := p.peek(); e.col == t.col && (p.is("elif") || p.is("else")) {
			p.out.line(p.at, (t.col-1)/indent)
		}
		if e := p.peek(); e.col == t.col && p.is("elif") {
			s.Else = p.tried(p.stmt())
		} else if e.col == t.col && p.accept("else") {
			s.Else = p.scope(t.col)
		}
	case p.accept("match"):
		s.Kind, s.Take, s.Expr = core.Match, p.accept("take"), p.expr()
		p.block(t.col, func() {
			at := p.expect("case")
			a, names := p.pattern()
			a.Body = p.scope(at.col, names...)
			s.Arms = append(s.Arms, a)
		})
	case p.accept("while"):
		s.Kind, s.Expr = core.While, p.expr()
		p.loop(s, t.col, nil)
	case p.accept("for"):
		return p.counted(s, t.col)
	default:
		from := p.at
		var before *bool
		if l := p.bound(t.text); l != nil && t.kind == 'n' {
			was := l.read
			before = &was
		}
		e := p.expr()
		p.out.needed(from)
		s.Kind, s.Expr = core.Do, e
		s.Ghost = p.ghost
		if p.ghost && (e.Kind != core.Field || !p.is("=") && !p.is("+=")) {
			break
		}
		if e.Kind == core.Start && !p.spec {
			p.loose = true
			s.Expr = left(e)
			break
		}
		op := p.peek()
		for text, k := range map[string]core.Kind{"=": core.Eq, "+=": core.Add, "-=": core.Sub, "*=": core.Mul, "//=": core.Div, "%=": core.Mod} {
			if !p.accept(text) {
				continue
			}
			s.Kind, s.Place, s.Expr = core.Assign, e, p.expr()
			if text != "=" {
				s.Expr = node(k, op.pos, duplicate(e), s.Expr)
				// To add to a variable is not to look at it.
				if l := p.bound(e.Name); e.Kind == core.Var && l != nil && before != nil && !*before {
					l.read = false
				}
			}
			break
		}
	}
	switch s.Kind {
	case core.If, core.Match, core.While, core.Return, core.Break, core.Continue:
		s.Ghost = p.ghost
	}
	return one
}

// binding reads "name = value", which gives a variable a new value if the name
// was declared with mut, and names the value otherwise.
func (p *parser) binding(s *core.Stmt) {
	mut := p.accept("mut")
	n := p.fresh()
	known := p.bound(n.text)
	s.Ghost = p.ghost
	var t *core.Type
	if p.accept(":") {
		if t = p.typ(); p.ghost {
			t = meant(t)
		}
	}
	p.expect("=")
	switch {
	case n.text == unwanted:
		if mut || p.ghost {
			core.Fail(n.pos, "syntax", "%s stands for a value of code that nothing reads", unwanted)
		}
		s.Kind, s.Name, s.Type, s.Expr = core.Let, p.aside(), t, p.expr()
	case known == nil:
		s.Kind, s.Mut, s.Name, s.Type, s.Expr = core.Let, mut, n.text, t, p.expr()
		p.know(n, mut)
	case mut || t != nil:
		core.Fail(n.pos, "duplicate", "%s is already in scope", n.text)
	case !known.mut:
		core.Fail(n.pos, "immutable", "%s has a value already, and it is not declared mut", n.text)
	default:
		s.Kind, s.Place = core.Assign, node(core.Var, n.pos)
		s.Place.Name = n.text
		s.Expr = p.expr()
	}
}

// loop reads the block of a loop, which starts with what stays true. The step,
// if there is one, is what every round ends with, also when it ends early.
func (p *parser) loop(s *core.Stmt, of int, step func() *core.Stmt, known ...token) {
	p.enter()
	for _, n := range known {
		p.know(n, false)
	}
	s.Then = []*core.Stmt{}
	p.steps = append(p.steps, step)
	p.block(of, func() {
		switch t := p.peek(); {
		case p.accept("invariant") || p.accept("decreases"):
			if len(s.Then) > 0 {
				core.Fail(t.pos, "syntax", "%s comes before the steps of the loop", t.text)
			}
			if t.text == "invariant" {
				s.Invariants = append(s.Invariants, p.expr())
			} else {
				s.Decreases = p.exprs()
			}
		default:
			s.Then = append(s.Then, p.stmt()...)
		}
	})
	p.steps = p.steps[:len(p.steps)-1]
	s.Then = p.tried(s.Then)
	p.leave()
}

// counted rewrites a for loop over numbers as a while loop that knows its own bounds.
func (p *parser) counted(s *core.Stmt, of int) []*core.Stmt {
	i := p.fresh()
	p.expect("in")
	if !p.accept("range") {
		return p.heard(s, of, i)
	}
	known := i
	if i.text == unwanted {
		i.text = p.aside()
	}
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
	step := func() *core.Stmt {
		return &core.Stmt{Kind: core.Assign, Pos: i.pos, Place: v(i.text),
			Expr: node(core.Add, i.pos, v(i.text), number(i.pos, 1))}
	}
	p.loop(s, of, step, known)
	if s.Decreases != nil {
		core.Fail(s.Pos, "syntax", "a for loop always ends, so it takes no decreases line")
	}
	s.Decreases = []*core.Expr{node(core.Sub, i.pos, v(end), v(i.text))}
	s.Then = append(s.Then, step())
	let := func(name string, mut bool, e *core.Expr) *core.Stmt {
		return &core.Stmt{Kind: core.Let, Pos: i.pos, Name: name, Mut: mut, Type: kind(core.I64), Expr: e}
	}
	body := []*core.Stmt{let(from, false, args[0]), let(i.text, true, v(from)), let(end, false, args[1]), s}
	return []*core.Stmt{{Kind: core.Block, Pos: s.Pos, Then: p.tried(body)}}
}
