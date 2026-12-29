package frontend

import (
	"cmp"
	"maps"
	"slices"
	"strconv"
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
	// beside lets the block at hand stand behind its colon, on the same line.
	beside bool
	// answers lets several types stand in brackets, for what a function gives.
	answers bool
	// tries counts the tries that were read in a function.
	tries int
	// col is where the lines of the block at hand start.
	col int
	// shown says that proofs were checked before, so that nobody needs their steps.
	shown bool
	// broken says that a statement of the function at hand was left out for its mistake.
	broken bool
	// out takes note of how the text is built, for whoever writes it anew.
	out *Outline
}

// typeParam is a type parameter and the interface it must implement, if any.
type typeParam struct {
	name  string
	bound *token
	// clone stands where the types have to say Clone, beside any interface.
	clone *token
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
	at := inside(d.mod, d.params, args)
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
	// clone stands where it says that its values can be there twice.
	clone *token
	// alias is the type that this is another name for.
	alias *core.Type
	// spec says that the file with the promises declares it.
	spec bool
	// bare is an impl that says nothing of how its type is stored.
	bare bool
	// public says that this is an impl that other modules can use.
	public bool
	// stores says that this is the impl of a type, which gives it its storage.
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
	lazy     bool         // whether it is made only when a proof speaks of it
	nameless bool
	repeats  bool   // whether its checks are those of code with the same value
	owner    string // of a nameless one: the type whose private fields it reads
	promised bool   // whether it says of a stored value what a promise says of what that stands for
}

type specDecl struct {
	promised []*core.Expr // checks of an answer that the spec computes
	decl
	*core.Spec
	written []core.Param // the parameters as the text has them
	about   *token       // the def that a law is for
	// plain says that no other code computes it.
	plain bool
	// opaque says that others do not go by its body.
	opaque bool
	// def stands for what it gives, where nothing says what that is.
	def *defDecl
}

type fnDecl struct {
	decl
	*core.Fn
	implements *token
	// lemma says that it proves no law.
	lemma  bool
	silent bool // a lemma that does not say what it shows
	// carries says that this is an impl, before it is known of what.
	carries bool
	// public says that code of other modules can call it.
	public bool
	// echoes says that this is an impl without a body, which runs what the
	// promise says.
	echoes bool
	// pure is the body as one expression, if it is no more than that.
	pure *core.Expr
	// opaque says that others do not go by its body.
	opaque bool
	// contract is what the file with the promises says of a function that
	// changes something.
	contract *fnDecl
	// defined is what that file says that it gives, if that is all it says.
	defined *fnDecl
	// lazy says that the code is made only when other code needs it.
	lazy bool
	// brief says that a promise is only the first line of a method, which
	// promises what an interface does.
	brief bool
	// spec says that the file with the promises has it.
	spec bool
	// stores says that the impl of a type has it.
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
	// by is the type from whose methods the compiler makes what the interface
	// asks for.
	by *token
	// clone stands where it asks for Clone, as fn clone(self) -> Self.
	clone *token
}

// module is one namespace: what a directory of source files declares.
type module struct {
	// without has the functions of which only what they promise counts, see Others.
	without    map[core.Pos]int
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
	typed      map[string]*core.Type // the types that the text gives to constants
	made       map[string]*constant  // the constants that are no plain numbers or texts
	open       map[string]bool       // the names in the file with the promises, and whether other modules can use them
	runs       map[string]bool       // the functions that code of other modules can call
	pubs       map[string]core.Pos   // where that file has pub before a name
	cases      map[string]string     // the type of each constructor that the file declares
	contracts  []*fnDecl             // what that file says of functions that change something
	uses       map[string]token      // short name to module path
	asked      map[string]core.Pos   // names behind a dot, which may be methods of a type of the language
	seen       map[string]*module    // what uses names
	ownNames   map[string]bool       // of the names of the language, whether it declares them itself
	embedded   map[string]bool       // the paths whose files the module has
	hasText    bool                  // whether it declares string and char, as far as its form tells
	mistakes   *mistakes             // those that were passed by, or nil if the first one ends it
	form       bool                  // whether only its form is looked at
	shown      bool                  // whether its proofs were checked before
	language   bool                  // whether it declares what belongs to the language
}

var reserved = map[string]bool{}

// Reserved says that a word cannot be a name.
func Reserved(word string) bool { return reserved[word] }

func init() {
	for _, w := range strings.Fields(`
		use const type interface implements fn impl pub mut move view if elif else match case for in range while
		return break continue pass and or not is try spawn true false self Self
		law proof lemma ghost opaque represents require ensure invariant decreases assert implies all any old
		len int bool f64 u8 u16 u32 u64 List bytes float Bytes i8 i16 i32 f32 string char`) {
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
	if t := p.peek(); !p.is(text) {
		core.Fail(t.pos, "syntax", "expected %q, found %q%s", text, t.text, p.hint())
	}
	return p.next()
}

// hint is what foreign says of the word at hand, or of the one before it, which
// this language took for a name.
func (p *parser) hint() string {
	t := p.peek()
	if hint := foreign[t.text]; hint != "" || t.kind != 'n' || p.at == 0 || p.toks[p.at-1].kind != 'n' {
		return hint
	}
	return foreign[p.toks[p.at-1].text]
}

// foreign tells those who know other languages what to write here.
var foreign = map[string]string{
	"struct": "; write impl NAME: for how the values of a type are stored", "private": "; a name without pub is known to its module only",
	"pure": "; a fn says without the word whether promises can speak of what it gives", "parallel": "; std::slices has mapParallel, and a coroutine runs beside the rest",
	"forall": "; write all(p(x) for x in xs)",
	"exists": "; write any(p(x) for x in xs)",
	"True":   "; write true", "False": "; write false",
	"def": "; write fn", "spec": "; write fn", "let": "; write name = value, or mut name = value", "enum": "; write type", "Nothing": "; write Void", "Task": "; write Coroutine", "start": "; write spawn to start a coroutine",
	"check": "; write ensure", "ensures": "; write ensure", "requires": "; write require", "always": "; write invariant",
	"i64": "; write int", "list": "; write List[T]", "float": "; write f64 for the type, and give a variable another name", "Bytes": "; write bytes for the type, and give a variable another name", "{": "; blocks are indented after a colon",
	"null": "; there is no null: write None, which is an Option[T]",
	"try":  "; try stands before a call and hands its failure to the caller, so nothing can have this name", "except": "; write match, with case Err(why)", "raise": "; write return Err(...)",
	"take": "; write move",
	"move": "; move stands before a parameter, and behind match, for a value that gets another owner, so nothing can have this name",
	"i8":   later, "i16": later, "i32": later, "f32": later,
}

// later is said of the words that are kept for types to come.
const later = "; this word is for a type that a later version has, so until then nothing can have this name"

// newWord has the words that nothing can have as a name because a type is meant.
var newWord = map[string]string{"float": "f64", "Bytes": "bytes"}

func (p *parser) name() token {
	t := p.next()
	if (textTypes[t.text] || t.text == "bytes") && p.src.declaresText() {
		return t
	}
	if !t.names() {
		hint := foreign[t.text]
		if hint == "" && t.kind == 'n' && (builtinTypes[t.text] != nil || textTypes[t.text]) {
			hint = "; it is a type, so nothing else can have this name"
		}
		core.Fail(t.pos, "syntax", "expected a name, found %q%s", t.text, hint)
	}
	return t
}

// inCode refuses the sign of use lines behind a name in code.
func (p *parser) inCode(t token) {
	if !p.is("::") {
		return
	}
	way := []string{t.text}
	for p.accept("::") {
		way = append(way, p.next().text)
	}
	last := len(way) - 1
	below := ""
	if last > 1 {
		below = " below a line use " + strings.Join(way[:last], "::")
	}
	core.Fail(t.pos, "syntax", "write %s.%s%s; :: stands in use lines alone", way[last-1], way[last], below)
}

// names says that t can stand for something, as self and Self do besides the
// names that a program declares.
func (t token) names() bool {
	return t.kind == 'n' && (!reserved[t.text] || t.text == "self" || t.text == selfType)
}

// path parses a name that may start with the name of a module or a type.
func (p *parser) path() token {
	t := p.peek()
	if (builtinTypes[t.text] != nil && newWord[t.text] == "" || t.text == listWord || textTypes[t.text]) && p.ahead(1).text == "." {
		p.next()
	} else {
		t = p.name()
	}
	p.inCode(t)
	if t.text == atomicType {
		p.src.uses[coroutinesUse] = token{text: coroutinesPath, pos: t.pos}
	}
	p.needsTable(t)
	if p.is(".") {
		p.maySpeakOf(t)
		p.next()
		n := p.name()
		if homes[t.text] != nil {
			p.mayAsk(n)
		}
		t.text += "." + n.text
	}
	return t
}

// ends requires that a statement or field is over at the end of its line.
func (p *parser) ends() {
	if t := p.peek(); !t.newline {
		if t.text == ";" {
			core.Fail(t.pos, "syntax", "a line ends without a semicolon")
		}
		if t.text == "," {
			core.Fail(t.pos, "syntax", "several values stand in brackets, as in return (low, high)")
		}
		core.Fail(t.pos, "syntax", "expected the end of the line, found %q%s", t.text, p.hint())
	}
}

// pass goes to the end of the block that a line at column of begins.
func (p *parser) pass(of int) {
	for t := p.peek(); t.kind != 'e' && !(t.newline && t.col <= of); t = p.peek() {
		p.at++
	}
}

// indent is how much further to the right the lines of a block start.
const indent = 4

// block reads the lines that follow a colon, indented by one step from column
// of, and gives each to item.
func (p *parser) block(of int, item func()) {
	p.expect(":")
	first := p.peek()
	if !first.newline && p.beside {
		p.beside = false
		if t := first.text; first.kind == 'n' && slices.Contains([]string{"if", "match", "while", "for"}, t) {
			core.Fail(first.pos, "syntax", "%s has a block of its own, so it starts on a line of its own", t)
		}
		p.out.line(p.at, of/indent+1)
		p.out.short(p.at)
		item()
		p.ends()
		return
	}
	p.beside = false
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
	several := p.answers
	defer func() { p.answers = several }()
	if p.answers = false; t.text == "(" && t.kind == 's' {
		if !several {
			core.Fail(t.pos, "syntax", "several types in brackets are for what a function gives; what is kept together gets a type with named fields")
		}
		p.at--
		p.out.apart(p.at)
		out := &core.Type{Kind: core.Named}
		p.list("(", ")", func() { out.Args = append(out.Args, p.gives()) })
		return p.together(t, out)
	}
	switch {
	case homes[t.text] != nil && p.is("."): // a type that the home of this one has
		p.maySpeakOf(t)
		p.next()
		n := p.name()
		p.mayAsk(n)
		return named(t.text + "." + n.text)
	case t.kind != 'n':
	case t.text == "fn":
		p.at--
		return p.keeping(p.signature())
	case t.text == "bool":
		return kind(core.Bool)
	case t.text == "f64":
		return float
	case t.text == "int":
		return word64
	case t.text == "bytes":
		return ownBytes
	case t.text == "List":
		p.expect("[")
		e := p.typ()
		p.expect("]")
		return &core.Type{Kind: core.Vec, Elem: e}
	case (t.text == "u8" || t.text == "u16" || t.text == "u32" || t.text == "u64" || t.text == "view") && p.spec:
		core.Fail(t.pos, "syntax", "%s says how a value is stored, which is for an impl to say", t.text)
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
	case textTypes[t.text]:
		p.needsText(t.pos)
		return named(t.text)
	case !reserved[t.text]:
		p.at--
		out := &core.Type{Kind: core.Named, Name: p.path().text}
		if p.is("[") && !p.peek().newline {
			p.answers = several && (out.Name == optionType || out.Name == resultType)
			p.list("[", "]", func() { out.Args = append(out.Args, p.typ()) })
		}
		if out.Name == senderType || out.Name == receiverType {
			p.src.uses[errorsUse] = token{text: errorsPath, pos: t.pos}
		}
		return out
	}
	core.Fail(t.pos, "syntax", "expected a type, such as int, bool, f64, string, char, bytes, List[int] or a declared one, found %q%s", t.text, foreign[t.text])
	return nil
}

// meant gives the type that specifications have for one of code that runs.
func meant(t *core.Type) *core.Type {
	switch {
	case t == nil:
		return nil
	case t.IsInt():
		return t.Logic()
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
		out[i] = core.Param{Name: q.Name, Type: meant(q.Type), Private: q.Private, Default: q.Default}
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

// typeParams parses [T, U: Interface, V: Interface + Clone] after a name. A method has those of
// its type. It can name one of them again to ask more of it, as in fn values[V: Clone](self),
// and is there only for those types then.
func (p *parser) typeParams() []typeParam {
	out := slices.Clone(p.owner)
	if !p.is("[") {
		return out
	}
	p.list("[", "]", func() {
		name := p.fresh()
		q := typeParam{name: name.text}
		for more := p.accept(":"); more; more = p.accept("+") {
			switch b := p.interfacePath(); {
			case b.text == cloneWord && q.clone == nil:
				q.clone = &b
			case b.text != cloneWord && q.bound == nil:
				q.bound = &b
			case b.text == cloneWord || b.text == q.bound.text:
				core.Fail(b.pos, "duplicate", "%s stands there twice", b.text)
			default:
				core.Fail(b.pos, "syntax", "a type parameter asks for one interface and for %s beside it; declare an interface with the functions of %s and %s", cloneWord, q.bound.text, b.text)
			}
		}
		switch i := slices.IndexFunc(out, func(of typeParam) bool { return of.name == q.name }); {
		case i < 0:
		case i < len(p.owner) && q.clone == nil && q.bound == nil:
			core.Fail(name.pos, "duplicate", "%[1]s is the %[1]s of %[2]s here already; a new type parameter of the method needs another name, and [%[1]s: %[3]s] asks more of this one", q.name, p.self.Name, cloneWord)
		case i < len(p.owner):
			if q.bound != nil && out[i].bound != nil && q.bound.text != out[i].bound.text {
				core.Fail(q.bound.pos, "syntax", "%s says that %s implements %s, and a type parameter asks for one interface and for %s beside it", p.self.Name, q.name, out[i].bound.text, cloneWord)
			}
			if q.bound != nil {
				out[i].bound = q.bound
			}
			if q.clone != nil {
				out[i].clone = q.clone
			}
			return
		default:
			core.Fail(name.pos, "duplicate", "type parameter %s is declared twice", q.name)
		}
		out = append(out, q)
	})
	return out
}

// unsettled marks a parameter that is only read, until its type is known.
const unsettled core.Mode = 255

// params reads the parameters of the function with a name. One that is a function
// adds to types.
func (p *parser) params(of string, types *[]typeParam) []core.Param {
	var out []core.Param
	p.list("(", ")", func() {
		q := core.Param{Mode: unsettled}
		switch {
		case p.accept("ghost"):
			q.Mode, q.Ghost = core.Own, true
		case p.accept("mut"):
			q.Mode = core.MutRef
		case p.accept("move"):
			q.Mode = core.Own
		}
		p.unproven()
		n := p.peek()
		if n.text == "self" {
			p.next()
			p.out.declares(p.at - 1)
		} else {
			n = p.fresh()
		}
		q.Name = n.text
		if q.Name == "self" {
			if p.self == nil || len(out) > 0 {
				core.Fail(n.pos, "syntax", "self is the first parameter of a method")
			}
			q.Type = p.self
		} else {
			p.expect(":")
			if t := p.peek(); p.is("mut") || p.is("&") {
				core.Fail(t.pos, "syntax", "write mut or move before the name of the parameter")
			}
			if at := p.peek(); at.text == "fn" && at.kind == 'n' {
				s := p.signature()
				if p.promises && q.Mode == unsettled {
					core.Fail(at.pos, "syntax", "a method of an interface has one code for all functions that it is given, so it keeps them: write move before the parameter")
				}
				if types == nil || q.Mode != unsettled {
					q.Type = p.keeping(s)
				} else {
					q.Type = named(hidden(q.Name))
					*types = append((*types)[:len(*types):len(*types)], typeParam{name: q.Type.Name, sig: s})
				}
			} else {
				q.Type = p.typ()
			}
		}
		if p.is("=") {
			p.otherwise(of, &q)
		}
		if q.Ghost {
			q.Type = meant(q.Type)
		}
		if q.Name == unwanted {
			// Each gets a name of its own, which the text cannot spell.
			if q.Name = unwanted + "'"; len(out) > 0 {
				q.Name += "'" + strconv.Itoa(len(out)+1)
			}
		}
		if p.spec && !p.promises && q.Mode == core.Own && !q.Ghost {
			core.Fail(n.pos, "syntax", "move is about memory, so it belongs in the impl")
		}
		out = append(out, q)
	})
	return out
}

// keeping gives the type of the functions with a signature that are values.
func (p *parser) keeping(s *signature) *core.Type {
	if slices.Contains(s.moves, true) {
		core.Fail(p.toks[p.at-1].pos, "syntax", "a function that is kept only looks at what it is given; fn(move …) is the type of a parameter alone that is lent a function, without move or mut ahead of it")
	}
	return s.kept()
}

func (p *parser) variant(name string) core.Variant {
	v := core.Variant{Name: name, Said: p.said()}
	if p.is("(") {
		p.list("(", ")", func() {
			ghost := p.accept("ghost")
			p.unproven()
			p.unnamed(name)
			q := core.Param{Name: p.fresh().text, Ghost: ghost}
			q.Said = p.said()
			p.expect(":")
			q.Type = p.typ()
			v.Fields = append(v.Fields, q)
		})
	}
	return v
}

// unnamed refuses a field that is a type alone, as cases of other languages have it.
func (p *parser) unnamed(of string) {
	first, then := p.peek(), p.ahead(1).text
	if first.kind != 'n' || then != "." && then != "[" && then != "," && then != ")" {
		return
	}
	from, before := p.at, p.out
	p.typ()
	var text strings.Builder
	for _, t := range p.toks[from:p.at] {
		text.WriteString(t.text)
		if t.text == "," {
			text.WriteString(" ")
		}
	}
	p.at, p.out = from, before
	as := "value"
	if strings.HasPrefix(text.String(), "errors.") {
		as = "why"
	}
	core.Fail(first.pos, "syntax", "a field has a name ahead of its type, as in %s(%s: %s)", of, as, text.String())
}

// said reads the name that a field or a case has outside of the program.
func (p *parser) said() string {
	if !p.is("as") || p.ahead(1).kind != 't' || p.peek().newline {
		return ""
	}
	p.next()
	return p.next().text
}

// unproven refuses proof ahead of a field or a parameter.
func (p *parser) unproven() {
	if t := p.peek(); p.is("proof") && p.ahead(2).text == ":" {
		core.Fail(t.pos, "syntax", "a proof shows that a law holds; what only proofs use is marked with ghost")
	}
}

func (p *parser) constant() {
	n := p.fresh()
	var t *core.Type
	if p.accept(":") {
		t = p.typ()
	}
	p.expect("=")
	if p.src.consts[n.text] != nil {
		core.Fail(n.pos, "duplicate", "the constant %s is declared twice", n.text)
	}
	p.asides, p.tries = 0, 0
	p.src.consts[n.text] = p.expr()
	if t != nil {
		p.src.typed[n.text] = t
	}
}

// use parses "use std::log", after which log names the module, or "use std::log as
// tree", after which tree does.
func (p *parser) use() {
	t := p.name()
	short := t.text
	for p.accept("::") {
		p.out.tight(p.at - 1)
		p.out.tight(p.at)
		if next := p.peek().text; t.text+"/"+next == stringPath || HomeAt(t.text+"/"+next) == next { // whose name is that of the type
			short = p.next().text
		} else {
			short = p.name().text
		}
		t.text += "/" + short
	}
	if p.is(".") {
		core.Fail(t.pos, "syntax", "the path of a module is written with ::, as in use std::log")
	}
	if p.is("as") && !p.peek().newline {
		p.next()
		short = p.fresh().text
	} else if t.text == stringPath {
		core.Fail(t.pos, "syntax", "what std::builtin::string has belongs to string and char and needs no use line")
	} else if word := TypeAt(t.text); word != "" && tables[word] == "" {
		core.Fail(t.pos, "syntax", "what %s has belongs to %s and needs no use line", usePath(t.text), word)
	}
	if short == core.EffectsName {
		core.Fail(t.pos, "effects", "effects is what a function does outside of the program; give the module another name, as in use %s as other", usePath(t.text))
	}
	if old, ok := p.src.uses[short]; ok && old.text != t.text {
		core.Fail(t.pos, "duplicate", "two modules are called %s; give one another name, as in use %s as other", short, usePath(t.text))
	}
	p.src.uses[short] = t
}

// usePath writes the path of a module as a use line does.
func usePath(path string) string { return strings.ReplaceAll(path, "/", "::") }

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
func (p *parser) open(name string, public *token) {
	if !p.spec {
		return
	}
	p.src.open[name] = false
	if public != nil {
		p.src.pubs[name] = public.pos
	}
}

// public reads the mark of a name that other modules can write.
func (p *parser) public() *token {
	t := p.peek()
	if !p.accept("pub") {
		return nil
	}
	p.toks[p.at].col = t.col // the block that follows is indented from the mark
	return &t
}

// exportable refuses the mark where nobody else could use the name.
func (p *parser) exportable(t token, name string) {
	switch {
	case t.text == "use", t.text == "proof", t.text == "lemma":
		core.Fail(t.pos, "syntax", "pub does not stand before %s; other modules use the laws of %s that have it", t.text, specFile)
	case p.spec || t.text == "impl":
	case t.text == "fn" || t.text == opaque || t.text == "extern":
		core.Fail(t.pos, "syntax", "other modules can call only what has a promise: declare fn %s in %s, and write pub impl %s here", name, specFile, name)
	default:
		core.Fail(t.pos, "syntax", "other modules know only what %s declares, so pub %s %s belongs there", specFile, t.text, name)
	}
}

// opaque marks a function that others know by its ensure lines and the laws for
// it, and not by its body.
const opaque = "opaque"

// specFile is the name of the file with the promises of a module.
const specFile = "spec.sa"

// file reads the declarations of a file.
func (p *parser) file() {
	for p.peek().kind != 'e' {
		p.declaration()
	}
}

// declaration reads one, or passes by it if it has a mistake and somebody takes that.
func (p *parser) declaration() {
	if p.src.mistakes == nil {
		p.declared()
		return
	}
	p.broken = false
	before := *p
	var bad *core.Diagnostic
	func() {
		defer core.Catch(&bad)
		p.declared()
	}()
	if bad == nil {
		return
	}
	p.src.mistakes.passes(bad)
	begins := before.at
	*p = before
	for p.at++; p.toks[p.at].kind != 'e' && (!p.toks[p.at].newline || p.toks[p.at].col != 1); p.at++ {
	}
	p.src.mistakes.loses(bad.Pos, bad.Pos, false, declares(p.toks[begins:p.at])...)
}

func (p *parser) declared() {
	if t := p.peek(); t.col != 1 {
		core.Fail(t.pos, "syntax", "a declaration starts at the start of a line")
	}
	p.col = 1
	p.out.line(p.at, 0)
	public := p.public()
	t, at := p.peek(), p.at+1
	if t.text == "extern" {
		if at++; p.toks[min(p.at+1, len(p.toks)-1)].text == slow {
			at++
		}
	} else if t.text == opaque {
		at++
	}
	name := p.toks[min(at, len(p.toks)-1)].text
	if public != nil {
		p.exportable(t, name)
	}
	p.open(name, public)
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
	case "fn", opaque:
		if p.spec {
			p.promise()
		} else {
			p.src.fns = append(p.src.fns, p.function())
		}
	case "impl", "proof", "lemma", "extern":
		if p.spec && t.text != "extern" {
			core.Fail(t.pos, "syntax", "%s says what is true; how it is done, and why it is right, is for the other files", specFile)
		}
		if t.text == "impl" && p.storing() {
			p.structure(public != nil)
			break
		}
		if t.text == "extern" && p.ahead(1).text == "const" {
			p.condition()
			break
		}
		f := p.function()
		f.public = public != nil && !p.spec
		p.src.fns = append(p.src.fns, f)
	default:
		core.Fail(t.pos, "syntax", "expected fn, impl, law, proof, lemma, type, interface, const or use, found %q%s", t.text, foreign[t.text])
	}
	p.ends()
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

// cases reads what follows "type NAME" or "impl NAME" of a type: the fields of a
// record, the cases of a choice, or another type.
func (p *parser) cases(d *typeDecl) (alias *core.Type, out []core.Variant) {
	if p.is("(") {
		d.Struct = true
		return nil, []core.Variant{p.variant(d.Name)}
	}
	p.expect("=")
	t, after := p.peek(), p.ahead(1)
	if t.text == "int" || t.text == "bool" || t.text == "f64" || t.text == "bytes" || t.text == "List" || t.text == "fn" || after.text == "." || after.text == "[" && !after.newline {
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
	if at := p.peek(); p.accept("implements") {
		if d.stores {
			core.Fail(at.pos, "syntax", "write implements at the declaration of the type %s, which says what it offers", d.Name)
		}
		for more := true; more; more = p.accept(",") {
			if t := p.interfacePath(); t.text == cloneWord {
				d.clone = &t
			} else {
				d.implements = append(d.implements, t)
			}
		}
	}
}

func (p *parser) declareType() {
	at := p.next()
	d := &typeDecl{decl: decl{mod: p.src, pos: at.pos}, TypeDecl: &core.TypeDecl{Pos: at.pos}, spec: p.spec}
	d.Name = p.noClone(p.fresh())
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
		if p.spec {
			p.src.cases[v.Name] = d.Name
		}
	}
	p.implementing(d)
	if p.is(":") {
		if of := p.ahead(1); !of.newline && capital(of.text) {
			core.Fail(of.pos, "syntax", "write %s implements %s", d.Name, of.text)
		}
		p.inside(d.Name, d.params, func() {
			p.block(at.col, func() { p.member(d, false) })
		})
	}
	d.Machine = cases
	if p.spec {
		logic := &typeDecl{decl: d.decl, TypeDecl: &core.TypeDecl{Pos: d.Pos, Name: d.Name, Struct: d.Struct}, implements: d.implements, clone: d.clone, spec: true}
		for _, v := range cases {
			logic.Logic = append(logic.Logic, core.Variant{Name: v.Name, Fields: meantFields(v.Fields)})
		}
		p.src.logic = append(p.src.logic, logic)
		d.derived = true
	}
	p.src.machine = append(p.src.machine, d)
}

// storing says that an impl is that of a type and not of a function.
func (p *parser) storing() bool {
	at := p.at + 2
	if p.toks[min(at, len(p.toks)-1)].text == "." {
		at += 2
	}
	if at < len(p.toks) && p.toks[at].text == "[" {
		for depth := 0; at < len(p.toks); at++ {
			if t := p.toks[at]; t.kind != 's' {
				continue
			} else if t.text == "[" {
				depth++
			} else if t.text == "]" {
				if depth--; depth == 0 {
					at++
					break
				}
			}
		}
	}
	t := p.toks[min(at, len(p.toks)-1)]
	return t.kind == 's' && (t.text == ":" || t.text == "=" || t.text == ",") || t.text == "implements"
}

// structure reads how the values of a type are stored and what its methods do.
func (p *parser) structure(public bool) {
	at := p.next()
	if p.lends() {
		p.lend(at)
		return
	}
	var names []token
	for first := true; first || p.accept(","); first = false {
		if t := p.peek(); builtinTypes[t.text] != nil && newWord[t.text] == "" {
			names = append(names, p.next())
		} else {
			names = append(names, p.fresh())
		}
	}
	if builtinTypes[names[0].text] != nil {
		p.extend(at, names)
		return
	}
	d := &typeDecl{decl: decl{mod: p.src, pos: at.pos}, TypeDecl: &core.TypeDecl{Pos: at.pos, Struct: true}, stores: true, public: public}
	d.Name = names[0].text
	d.params = p.typeParams()
	if p.is("=") {
		d.Struct = false
		var alias *core.Type
		if alias, d.Machine = p.cases(d); alias != nil {
			core.Fail(at.pos, "syntax", "an impl of a type has fields or cases of its own")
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
// how an impl stores its values.
func (p *parser) member(d *typeDecl, stores bool) {
	public := p.public()
	t := p.peek()
	p.unproven()
	switch {
	case p.is("fn") || p.is(opaque) || p.is("impl") || p.is("proof") || p.is("lemma"):
		if p.spec && t.text != "fn" && t.text != opaque {
			core.Fail(t.pos, "syntax", "%s says what is true; how it is done, and why it is right, is for the other files", specFile)
		}
		p.brief = p.spec && len(d.implements) > 0
		f := p.function()
		p.brief = false
		if f.Name == dropping && stores {
			p.drops(f)
		}
		common(f)
		f.Self, f.Name, f.stores = d.Name, d.Name+"."+f.Name, stores
		if public != nil {
			p.exportable(t, f.Name)
		}
		f.public = public != nil && !p.spec
		switch p.open(f.Name, public); {
		case p.spec && f.pure == nil:
			p.src.contracts = append(p.src.contracts, f)
		case d.alias != nil:
			core.Fail(f.Pos, "syntax", "%s stands for another type, so here its methods say with require and ensure what they do", d.Name)
		default:
			p.src.fns = append(p.src.fns, f)
		}
	case public != nil && !stores, public != nil && (p.is("invariant") || p.is("represents")):
		core.Fail(public.pos, "syntax", "pub stands before a function or a field")
	case p.accept("invariant"):
		d.Always = append(d.Always, p.expr())
	case t.text == "private" && p.ahead(1).kind == 'n':
		core.Fail(t.pos, "syntax", "expected fn, impl or a field, found %q%s", t.text, foreign[t.text])
	case stores && t.text == "self":
		core.Fail(t.pos, "syntax", "write represents and then the value that this stands for")
	case stores && p.accept("represents"):
		if d.Model != nil {
			core.Fail(t.pos, "duplicate", "%s says twice what it stands for", d.Name)
		}
		d.Model = p.expr()
	case stores:
		ghost := p.accept("ghost")
		q := core.Param{Name: p.fresh().text, Private: public == nil, Ghost: ghost}
		p.expect(":")
		q.Type = p.typ()
		d.Machine[0].Fields = append(d.Machine[0].Fields, q)
	default:
		core.Fail(t.pos, "syntax", "expected fn or invariant, found %q%s", t.text, foreign[t.text])
	}
}

// common refuses a method that would take the place of one that every value has.
// Generic code is proved for any type, so there x.clone() is a copy of x, and it
// has to be one for each type that the code is made for.
func common(f *fnDecl) {
	if len(f.Params) == 0 || f.Params[0].Name != "self" {
		return
	}
	if n, ok := everyValue[f.Name]; ok && len(f.Params) == n {
		core.Fail(f.Pos, "duplicate", "every value has %s by itself, so a method of a type needs another name", f.Name)
	}
}

// extend reads "impl int, u8 implements NAME:", which gives types that the
// language has by itself what an interface asks for.
func (p *parser) extend(at token, names []token) {
	if !p.src.std() {
		core.Fail(at.pos, "syntax", "only the standard library gives %s methods", names[0].text)
	}
	p.expect("implements")
	of, from := p.interfacePath(), p.at
	for _, t := range names {
		p.at = from
		n := t.text
		if n == "int" {
			n = "i64"
		} else if n == "f64" {
			n = "float"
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
	d := &interfaceDecl{decl: decl{mod: p.src, pos: at.pos}, name: p.noClone(p.fresh())}
	d.params = p.typeParams()
	if p.is(byWord) {
		p.next()
		of := p.path()
		d.by = &of
	}
	p.promises = true
	p.inside(selfType, d.params, func() {
		p.block(at.col, func() {
			if p.is("law") {
				if d.open() {
					core.Fail(p.peek().pos, "syntax", "%s leaves types open, so no law can speak of all that implement it", d.name)
				}
				d.fns = append(d.fns, p.promisedLaw())
				return
			}
			proof := p.is("ghost")
			f := p.function()
			if !proof && p.asksForClone(f) {
				d.clone = &token{text: cloneWord, pos: f.Pos}
				return
			}
			common(f)
			if f.Name == dropping {
				p.parting(f)
				d.fns = append(d.fns, f)
				return
			}
			changes := f.Result.Kind == core.Unit || slices.ContainsFunc(f.Params, func(p core.Param) bool { return p.Mode == core.MutRef })
			if !proof && (changes || len(f.Requires)+len(f.Ensures) > 0) {
				d.fns = append(d.fns, f)
				return
			}
			def := f.def()
			def.Ghost, def.Checks = !p.spec, where(def.requires, def.Checks) // as those of a module
			d.defs = append(d.defs, def)
			if !proof {
				e := f.equals()
				if call := e.Args[1]; call.Kind == core.Call { // it takes no self, so the type has it
					of := node(core.Var, f.Pos)
					of.Name = selfType
					call.Kind, call.Targs, call.Args = core.Method, nil, append([]*core.Expr{of}, call.Args...)
				}
				f.Ensures = []*core.Expr{e}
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
	p.promises = false
	f.Params = meanings(p.params(f.Name, nil))
	f.inOrder()
	p.promises = true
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
	d := &defDecl{decl: f.decl, requires: f.Requires, Def: &core.Def{
		Pos: f.Pos, Name: f.Name, Params: meanings(f.Params), Result: meant(f.Result), ResultName: "result",
		Decreases: f.Decreases, Body: f.pure, Checks: f.Ensures, Opaque: f.opaque,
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
	call.Echo = true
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
	tells := slices.ContainsFunc(f.Ensures, func(e *core.Expr) bool { return e.Reads(core.EffectsName) }) &&
		!slices.ContainsFunc(f.Params, func(q core.Param) bool { return q.Name == core.EffectsName })
	if tells && f.pure != nil {
		core.Fail(f.Pos, "effects", "%s says what it gives with a body, which does nothing outside of the program; say what is true of the result with ensure instead", f.Name)
	}
	if f.pure == nil && (tells || f.Result.Kind == core.Unit || slices.ContainsFunc(f.Params, func(q core.Param) bool { return q.Ghost || q.Mode != unsettled })) {
		p.src.contracts = append(p.src.contracts, f)
		return
	}
	s := &specDecl{decl: f.decl, written: f.Params, Spec: &core.Spec{Pos: f.Pos, Name: f.Name, Params: meanings(f.Params), Requires: f.Requires, Decreases: f.Decreases}}
	s.Result = core.Param{Name: "result", Type: meant(f.Result)}
	if f.pure != nil {
		s.Returns, s.promised, s.opaque = f.pure, f.Ensures, f.opaque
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
		core.Fail(at.pos, "syntax", "a law is a promise, so it belongs in %s; what only a proof needs is a lemma", specFile)
	}
	s.Name = p.fresh().text
	callable(s.Pos, s.Name)
	s.params = p.typeParams()
	s.Params = meanings(p.params(s.Name, &s.params))
	(&fnDecl{lemma: true, Fn: &core.Fn{Pos: s.Pos, Params: s.Params}}).inOrder()
	s.Result = core.Param{Name: "result", Type: nothing}
	if p.accept("for") {
		of := p.path()
		s.about = &of
	}
	var named []*core.Stmt
	p.enter()
	p.block(at.col, func() {
		switch {
		case p.accept("require"):
			s.Requires = append(s.Requires, knowing(named, p.expr()))
		case p.accept("ensure"):
			s.Checks = append(s.Checks, knowing(named, p.expr()))
		default:
			named = append(named, onlyNames(p.stmt())...)
		}
	})
	p.leave()
	if len(s.Checks) == 0 {
		core.Fail(s.Pos, "syntax", "a law has an ensure line")
	}
	p.src.specs = append(p.src.specs, s)
}

// Names that stand between the claims of a law or a lemma hold for all that follows them. A claim
// has their values in it, so that whoever goes by it needs no names. The proof of a lemma begins
// with them.
func knowing(named []*core.Stmt, claim *core.Expr) *core.Expr {
	for _, s := range slices.Backward(named) {
		claim = letting(s, duplicate(s.Expr), claim)
	}
	return claim
}

func onlyNames(b []*core.Stmt) []*core.Stmt {
	for _, s := range b {
		if s.Kind != core.Let || s.Mut {
			core.Fail(s.Pos, "syntax", "only claims, and names for values, stand ahead of the last claim")
		}
	}
	return b
}

// namesAhead says that a name comes next, and a claim after it in the same block.
func (p *parser) namesAhead() bool {
	if t := p.peek(); !t.names() || p.ahead(1).kind != 's' || !slices.Contains([]string{"=", ":", ","}, p.ahead(1).text) {
		return false
	}
	for _, t := range p.toks[p.at:] {
		if t.newline && t.col < p.col || t.kind == 'e' {
			return false
		}
		if t.newline && t.col == p.col && t.kind == 'n' && slices.Contains([]string{"require", "ensure", "decreases"}, t.text) {
			return true
		}
	}
	return false
}

// function reads a fn, an impl, a proof or a lemma.
func (p *parser) function() *fnDecl {
	at, start := p.peek(), p.at
	p.tries, p.asides = 0, 0
	f := &fnDecl{decl: decl{mod: p.src, pos: at.pos}, Fn: &core.Fn{Pos: at.pos, Result: nothing}, spec: p.spec}
	proof := false
	switch {
	case p.accept("extern"):
		p.system(at.pos)
		f.Extern = true
		if proof = p.accept("proof"); proof {
			break // of a law that is taken for granted
		}
		f.Slow = p.accept(slow)
		// The system takes its values as they are stored.
		defer func(spec bool) { p.spec = spec }(p.spec)
		p.spec = false
		p.expect("fn")
	case p.accept("impl"):
		f.carries = true
	case p.is("proof") || p.is("lemma"):
		if p.promises {
			core.Fail(at.pos, "syntax", "an interface asks for a function that only proofs use with ghost fn")
		}
		f.lemma = p.next().text == "lemma"
		proof = true
	case p.is("ghost"):
		if !p.promises {
			core.Fail(at.pos, "syntax", "ghost marks a field, a parameter or a function that an interface asks for; what proofs use besides is a lemma, or a fn")
		}
		p.next()
		p.expect("fn")
		proof = true
	default:
		if col := p.peek().col; p.accept(opaque) {
			f.opaque = true
			p.toks[p.at].col = col // the block that follows is indented from the mark
		}
		p.expect("fn")
	}
	defer func(loose bool) { p.loose = loose }(p.loose)
	p.loose = false
	self := p.self
	if p.self != nil && p.accept("len") {
		f.Name = "len" // x.len() cannot be mistaken for len(x)
	} else {
		if f.Name = p.peek().text; owned[f.Name] && !(f.Name == optionType && p.ahead(1).text == ".") {
			p.fresh()
		}
		if f.Name = p.path().text; p.self == nil {
			callable(f.Pos, f.Name)
		}
	}
	lent := p.src.std() && p.spec && self == nil && (p.is(".") || strings.HasPrefix(f.Name, listWord+".") || strings.HasPrefix(f.Name, optionType+".") || strings.HasPrefix(f.Name, mapType+"."))
	if lent {
		if p.accept(".") {
			f.Name += "." + p.name().text
		}
	} else if of, rest, ok := strings.Cut(f.Name, "."); ok {
		b := builtinTypes[of]
		if textTypes[of] {
			p.needsText(f.Pos)
			b = named(of)
		}
		if b == nil || !p.src.std() || !p.spec || self != nil {
			core.Fail(f.Pos, "syntax", "a method belongs in the block of its type")
		}
		p.self = b.Logic()
		if of == "f64" {
			f.Name = "float." + rest
		}
	}
	f.params = p.typeParams()
	if lent {
		of, _, _ := cutLast(f.Name)
		p.self = lentSelf(of, f.params)
	}
	outward := p.owner
	p.owner = f.params
	if of := &f.params; p.promises {
		f.Params = p.params(f.Name, nil)
	} else {
		f.Params = p.params(f.Name, of)
	}
	p.owner = outward
	f.inOrder()
	p.self = self
	outer := p.names
	p.names = []map[string]*local{{}}
	for _, q := range f.Params {
		p.names[0][q.Name] = &local{mut: q.Mode == core.MutRef, read: true}
	}
	var answer map[string]*core.Expr
	if p.accept("->") {
		f.Result, answer = p.answer()
		if p.is("from") {
			p.next()
			f.From = append(f.From, p.name().text)
			for p.accept(",") {
				f.From = append(f.From, p.name().text)
			}
		}
	}
	for _, q := range f.Params {
		if q.Name == "result" && f.Result.Kind != core.Unit {
			core.Fail(at.pos, "syntax", "result is what %s gives, so no parameter of it can have this name", f.Name)
		}
		if answer[q.Name] != nil {
			core.Fail(answer[q.Name].Pos, "duplicate", "%s is a parameter, so what %s gives needs another name", q.Name, f.Name)
		}
	}
	bare := p.promises || f.Extern
	f.Proof = proof && !(p.promises && f.Result.Kind != core.Unit)
	if f.Proof {
		f.Params = meanings(f.Params)
	}
	p.ghost = proof
	f.brief = p.brief && !p.is(":")
	if f.carries && !p.is(":") {
		f.echoes = true
		p.names = outer
		return f
	}
	if (bare || f.brief) && !p.is(":") {
		p.names, p.ghost = outer, false
		p.reached(f)
		return f
	}
	if t := p.peek(); proof && p.accept("for") {
		p.path()
		p.src.notes(t.pos, "syntax", "only a law names with for what it is about, and what proves it does not: write %s:", spelt(p.toks[start:slices.IndexFunc(p.toks, func(o token) bool { return o.pos == t.pos })]))
	}
	var named []*core.Stmt // between the claims of a lemma
	first := core.Pos{}    // of the steps
	p.block(at.col, func() {
		t := p.peek()
		switch {
		case f.Body == nil && p.accept("require"):
			f.Requires = append(f.Requires, knowing(named, p.expr()))
		case f.Body == nil && p.accept("ensure"):
			f.Ensures = append(f.Ensures, knowing(named, naming(p.expr(), answer)))
		case p.spec && f.Body != nil && p.accept("ensure"):
			// It speaks of the names before it.
			e := p.expr()
			for i := len(f.Body) - 1; i >= 0; i-- {
				if f.Body[i].Kind != core.Let {
					core.Fail(t.pos, "syntax", "ensure comes before what a function does")
				}
				e = letting(f.Body[i], duplicate(f.Body[i].Expr), e)
				if e.Name == "result" {
					core.Fail(f.Body[i].Pos, "syntax", "result is what %s gives, so nothing else that its ensure lines speak of can have this name", f.Name)
				}
			}
			f.Ensures = append(f.Ensures, naming(e, answer))
		case f.lemma && f.Body != nil && p.is("ensure"):
			p.next()
			p.src.notes(t.pos, "syntax", "ensure comes ahead of the first step, which is in line %d; names for values can stand between the claims", first.Line)
			f.Ensures = append(f.Ensures, knowing(named, p.expr()))
		case f.Extern && t.kind == 'n' && !reserved[t.text]:
			p.entry(f)
		case f.Body == nil && p.accept("decreases"):
			for _, e := range p.exprs() {
				f.Decreases = append(f.Decreases, knowing(named, e))
			}
		case f.lemma && f.Body == nil && p.namesAhead():
			named = append(named, onlyNames(p.statement())...)
			for _, s := range named {
				if l := p.bound(s.Name); l != nil && p.shown {
					l.read = true // the steps that may read it are passed by
				}
			}
		case bare:
			core.Fail(t.pos, "syntax", "this says what a function does, not how, so it has require and ensure lines only")
		case p.shown && f.Proof && len(f.params) == 0:
			p.pass(at.col)
		default:
			if f.Body == nil {
				first = t.pos
			}
			f.Body = append(f.Body, p.statement()...)
		}
	})
	p.leave()
	p.abandons()
	if !p.shown {
		f.Body = append(slices.Clip(named), f.Body...)
	}
	f.silent = f.lemma && len(f.Ensures) == 0 && !p.broken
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
	if !proof && !slices.ContainsFunc(f.Params, func(q core.Param) bool { return q.Ghost || q.Mode != unsettled && (q.Mode != core.Own || acts(q.Type)) }) {
		f.pure = pure(f.Body)
	}
	if f.opaque && f.pure == nil {
		core.Fail(f.Pos, "syntax", "opaque hides what a function gives from others, and nobody knows %s by its body anyway", f.Name)
	}
	if p.spec && f.pure == nil && len(f.Body) > 0 {
		core.Fail(f.Pos, "syntax", "%s says what a function gives with names, if, match and return; put other code in an impl", specFile)
	}
	if !p.broken && !p.spec && !bare && !proof && f.Result.Kind != core.Unit && len(f.Body) == 0 {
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
		if a.Guard != nil {
			renamed(a.Guard, from, to)
		}
	}
	return e
}

// acts says that a value of the written type t waits or sends, so that what a function does with it is
// more than what it gives.
func acts(t *core.Type) bool {
	return t != nil && (slices.Contains([]string{"Coroutine", "Sender", "Receiver", "Atomic"}, t.Name) || acts(t.Elem) || slices.ContainsFunc(t.Args, acts))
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
		if s.Mut || s.Ghost || s.Type != nil && !promising(s.Pos) && !isBytes(s.Type) {
			return nil
		}
		if then := pure(rest); then != nil {
			return after(s, rest, then)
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
		if s.Move && promising(s.Pos) && !strings.HasPrefix(s.Expr.Name, ".try") {
			return nil
		}
		e := node(core.Case, s.Pos, s.Expr)
		for _, a := range s.Arms {
			body := a.Body
			gone(body, rest)
			if !ends(body) {
				unshadowed(a, rest)
				body = append(slices.Clone(body), rest...)
			}
			r := pure(body)
			if r == nil {
				return nil
			}
			e.Arms = append(e.Arms, &core.Arm{Pos: a.Pos, Name: a.Name, Binds: a.Binds, Result: r, Pattern: a.Pattern, Guard: a.Guard})
		}
		return e
	}
	return nil
}

// letting gives then where the name of s has the value e.
func letting(s *core.Stmt, e, then *core.Expr) *core.Expr {
	out := node(core.LetIn, s.Pos, e, then)
	out.Name, out.Index = s.Name, s.Parts
	if s.Type != nil {
		out.Targs = []*core.Type{meant(s.Type)}
	}
	return out
}

// after gives then, which is what the statements in rest give, for the value that s
// names. A case that leaves the function gives its own value instead.
func after(s *core.Stmt, rest []*core.Stmt, then *core.Expr) *core.Expr {
	if !leaves(s.Expr) {
		return letting(s, s.Expr, then)
	}
	out := *s.Expr
	out.Arms = nil
	for _, a := range s.Expr.Arms {
		arm := *a
		switch {
		case a.Result.Kind != core.Leave:
			unshadowed(a, rest)
			arm.Result = letting(s, a.Result, duplicate(then))
		case len(a.Result.Args) == 0:
			return nil
		default:
			arm.Result = a.Result.Args[0]
		}
		out.Arms = append(out.Arms, &arm)
	}
	return &out
}

// unshadowed refuses a name of a case that what comes after the match gives to
// something else.
func unshadowed(a *core.Arm, rest []*core.Stmt) {
	for _, n := range a.Binds {
		if at := spoken(rest, n); at != nil {
			core.Fail(a.Pos, "duplicate", "%s is already in scope", n)
		}
	}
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
			if at := cmp.Or(mention(a.Guard, name), spoken(a.Body, name)); at != nil && !slices.Contains(a.Binds, name) {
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
		if at := cmp.Or(mention(a.Guard, name), mention(a.Result, name)); at != nil && !slices.Contains(a.Binds, name) {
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

// scope reads statements whose names are gone after them.
func (p *parser) scope(of int, known ...token) []*core.Stmt {
	p.enter()
	for _, n := range known {
		p.know(n, false)
	}
	var out []*core.Stmt
	p.block(of, func() { out = append(out, p.statement()...) })
	p.leave()
	return p.tried(out)
}

func (p *parser) stmt() []*core.Stmt {
	t := p.peek()
	s := &core.Stmt{Pos: t.pos}
	one := []*core.Stmt{s}
	after := p.ahead(1).text
	switch {
	case p.takesApart():
		return p.takeApart()
	case p.ghost && p.is(core.EffectsName) && after == "+=":
		p.system(t.pos)
		s.Kind, s.Ghost, s.Place = core.Assign, true, p.expr()
		p.next()
		s.Expr = node(core.Add, t.pos, duplicate(s.Place), p.expr())
	case p.is("mut") || t.names() && (after == "=" || after == ":"):
		p.binding(s)
	case p.is("proof"):
		p.next()
		if p.ghost {
			core.Fail(t.pos, "syntax", "this is part of a proof already")
		}
		p.ghost = true
		var out []*core.Stmt
		p.block(t.col, func() { out = append(out, p.statement()...) })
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
	case p.accept("return"):
		s.Kind = core.Return
		if !p.peek().newline {
			s.Expr = p.chosen(t.col, true)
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
		s.Kind, s.Move, s.Expr = core.Match, p.accept("move"), p.expr()
		p.arms(t.col, func(a *core.Arm, of int) { a.Body = p.scope(of) }, &s.Arms)
	case p.accept("while"):
		s.Kind, s.Expr = core.While, p.expr()
		p.loop(s, t.col)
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
			s.Kind, s.Place, s.Expr = core.Assign, e, p.chosen(t.col, false)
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
	at := p.peek()
	mut := p.accept("mut")
	n := p.peek()
	if n.text == "self" && !mut {
		p.next() // a method that changes it gives it another value
	} else {
		n = p.fresh()
	}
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
		s.Kind, s.Name, s.Type, s.Expr = core.Let, p.aside(), t, p.chosen(at.col, false)
	case known == nil:
		s.Kind, s.Mut, s.Name, s.Type, s.Expr = core.Let, mut, n.text, t, p.chosen(at.col, false)
		p.know(n, mut)
	case mut || t != nil:
		core.Fail(n.pos, "duplicate", "%s is already in scope", n.text)
	case !known.mut:
		core.Fail(n.pos, "immutable", "%s has a value already, and it is not declared mut", n.text)
	default:
		s.Kind, s.Place = core.Assign, node(core.Var, n.pos)
		s.Place.Name = n.text
		s.Expr = p.chosen(at.col, false)
	}
}

// loop reads the block of a loop, which starts with what stays true.
func (p *parser) loop(s *core.Stmt, of int, known ...token) {
	p.enter()
	for _, n := range known {
		p.know(n, false)
	}
	s.Then = []*core.Stmt{}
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
			s.Then = append(s.Then, p.statement()...)
		}
	})
	s.Then = p.tried(s.Then)
	p.leave()
}

// counted rewrites a for loop over numbers as a while loop that knows its own bounds.
func (p *parser) counted(s *core.Stmt, of int) []*core.Stmt {
	i := p.fresh()
	if p.is(",") {
		names := []token{i}
		for p.accept(",") {
			names = append(names, p.fresh())
		}
		if len(names) > 3 {
			core.Fail(names[3].pos, "syntax", "for gives three names at most: the place, the key and the value in a Map")
		}
		p.expect("in")
		s.Move = p.accept("move")
		return p.over(s, of, names...)
	}
	p.expect("in")
	s.Move = p.accept("move")
	if s.Move || !p.accept("range") {
		return p.over(s, of, i)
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
	end := ".until" + i.text // no other hidden name begins so, whatever the program calls i
	from, to := ".from"+i.text, v(end)
	s.Kind = core.While
	s.Expr = node(core.Lt, i.pos, v(i.text), to)
	s.Invariants = []*core.Expr{
		node(core.Le, i.pos, v(from), v(i.text)),
		node(core.Or, i.pos, node(core.Le, i.pos, v(i.text), v(end)), node(core.Eq, i.pos, v(i.text), v(from))),
	}
	step := func() *core.Stmt {
		return &core.Stmt{Kind: core.Assign, Counts: true, Pos: i.pos, Place: v(i.text),
			Expr: node(core.Add, i.pos, v(i.text), number(i.pos, 1))}
	}
	p.loop(s, of, known)
	if s.Decreases != nil {
		core.Fail(s.Pos, "syntax", "a for loop always ends, so it takes no decreases line")
	}
	s.Decreases = []*core.Expr{node(core.Sub, i.pos, v(end), v(i.text))}
	s.Then = stepped(s.Then, step)
	let := func(name string, mut bool, e *core.Expr) *core.Stmt {
		return &core.Stmt{Kind: core.Let, Pos: i.pos, Name: name, Mut: mut, Type: kind(core.I64), Expr: e}
	}
	body := []*core.Stmt{let(from, false, args[0]), indexed(let(i.text, true, v(from))), let(end, false, args[1]), s}
	return []*core.Stmt{{Kind: core.Block, Pos: s.Pos, Then: p.tried(body)}}
}
