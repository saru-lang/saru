package frontend

import (
	"math/big"

	"github.com/saltbo/attest/pkg/core"
)

type parser struct {
	toks []token
	at   int
}

// source is what parsing collects, before names are resolved.
type source struct {
	logic   []*core.TypeDecl
	machine []*core.TypeDecl
	defs    []*core.Def
	specs   []*core.Spec
	fns     []*core.Fn
	consts  map[string]*big.Int
	link    map[*core.Fn]token
	uses    []token
}

var reserved = map[string]bool{}

func init() {
	for _, w := range []string{
		"def", "spec", "fn", "proof", "let", "mut", "ghost", "if", "else", "while", "return", "require", "requires",
		"ensures", "check", "invariant", "decreases", "implements", "assert", "and", "or", "not", "for", "in", "range",
		"all", "any", "old", "len", "set", "size", "int", "bool", "i64", "u8", "list", "bytes", "Vec", "True", "False",
		"result", "type", "struct", "enum", "match", "case", "is", "const", "use", "push", "pop", "replace", "clone", "law", "take",
	} {
		reserved[w] = true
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
		core.Fail(p.peek().pos, "syntax", "expected %q, found %q", text, p.peek().text)
	}
	return p.next()
}

func (p *parser) name() token {
	t := p.next()
	if t.kind != 'n' || reserved[t.text] {
		core.Fail(t.pos, "syntax", "expected a name, found %q", t.text)
	}
	return t
}

func kind(k core.TypeKind) *core.Type { return &core.Type{Kind: k} }

func (p *parser) specType() *core.Type {
	t := p.next()
	if t.kind == 'n' {
		switch t.text {
		case "int":
			return kind(core.Int)
		case "bool":
			return kind(core.Bool)
		case "bytes":
			return &core.Type{Kind: core.List, Elem: kind(core.Int)}
		case "list":
			p.expect("[")
			e := p.specType()
			p.expect("]")
			return &core.Type{Kind: core.List, Elem: e}
		}
		if !reserved[t.text] {
			return &core.Type{Kind: core.Named, Name: t.text}
		}
	}
	core.Fail(t.pos, "syntax", "expected int, bool, bytes, list[...] or a declared type, found %q", t.text)
	return nil
}

func (p *parser) machineType() *core.Type {
	t := p.next()
	if t.kind == 'n' {
		switch t.text {
		case "i64":
			return kind(core.I64)
		case "u8":
			return kind(core.U8)
		case "bool":
			return kind(core.Bool)
		case "Vec":
			p.expect("<")
			e := p.machineType()
			p.expect(">")
			return &core.Type{Kind: core.Vec, Elem: e}
		}
		if !reserved[t.text] {
			return &core.Type{Kind: core.Named, Name: t.text}
		}
	}
	core.Fail(t.pos, "syntax", "expected i64, u8, bool, Vec<...> or a declared type, found %q", t.text)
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

func (p *parser) params(open, close string, typ func() *core.Type) []core.Param {
	var out []core.Param
	p.list(open, close, func() {
		q := core.Param{Name: p.name().text}
		p.expect(":")
		if t := p.peek(); p.accept("&") {
			q.Mode = core.Ref
			if p.accept("mut") {
				q.Mode = core.MutRef
			}
			if p.accept("[") {
				q.Type = &core.Type{Kind: core.Slice, Elem: typ()}
				p.expect("]")
			} else {
				q.Type = typ()
				if q.Type.Kind == core.U8 || q.Type.Kind == core.Vec && q.Mode == core.Ref {
					core.Fail(t.pos, "reference", "write &[T] to read a Vec, and pass a u8 by value")
				}
			}
		} else {
			q.Type = typ()
		}
		out = append(out, q)
	})
	return out
}

func (p *parser) variants(open, close string, typ func() *core.Type) core.Variant {
	v := core.Variant{Name: p.name().text}
	if p.is(open) {
		v.Fields = p.params(open, close, typ)
	}
	return v
}

func (p *parser) constant(src *source) {
	n := p.name()
	p.expect("=")
	e := p.unary()
	neg := false
	if e.Kind == core.Neg {
		neg, e = true, e.Args[0]
	}
	if e.Kind != core.Num || src.consts[n.text] != nil {
		core.Fail(n.pos, "constant", "a constant is declared once, as an integer literal")
	}
	src.consts[n.text] = new(big.Int).Set(e.Num)
	if neg {
		src.consts[n.text].Neg(e.Num)
	}
}

func (p *parser) use(src *source) {
	t := p.name()
	for p.accept(".") {
		t.text += "/" + p.name().text
	}
	src.uses = append(src.uses, t)
}

func (p *parser) def(src *source, pos core.Pos, ghost bool) {
	d := &core.Def{Name: p.name().text, Pos: pos, Ghost: ghost}
	d.Params = p.params("(", ")", p.specType)
	r := p.result()
	d.Result, d.ResultName = r.Type, r.Name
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
	src.defs = append(src.defs, d)
}

// result parses "-> TYPE:" or "-> NAME: TYPE:".
func (p *parser) result() core.Param {
	p.expect("->")
	r := core.Param{Name: "result"}
	if p.toks[p.at+1].text == ":" && !p.toks[p.at+2].newline {
		r.Name = p.name().text
		p.expect(":")
	}
	r.Type = p.specType()
	p.expect(":")
	return r
}

func (p *parser) exprs() []*core.Expr {
	out := []*core.Expr{p.expr()}
	for p.accept(",") {
		out = append(out, p.expr())
	}
	return out
}

func (p *parser) specFile(src *source) {
	for p.peek().kind != 'e' {
		switch t := p.next(); t.text {
		case "use":
			p.use(src)
		case "const":
			p.constant(src)
		case "type":
			d := &core.TypeDecl{Pos: t.pos}
			n := p.peek()
			if v := p.variants("(", ")", p.specType); len(v.Fields) > 0 {
				d.Struct, d.Name, d.Logic = true, v.Name, []core.Variant{v}
			} else {
				d.Name = n.text
				p.expect("=")
				d.Logic = append(d.Logic, p.variants("(", ")", p.specType))
				for p.accept("|") {
					d.Logic = append(d.Logic, p.variants("(", ")", p.specType))
				}
			}
			src.logic = append(src.logic, d)
		case "def":
			p.def(src, t.pos, false)
		case "spec":
			s := &core.Spec{Name: p.name().text, Pos: t.pos}
			s.Params = p.params("(", ")", p.specType)
			s.Result = p.result()
			for p.accept("require") {
				s.Requires = append(s.Requires, p.expr())
			}
			if p.accept("decreases") {
				s.Decreases = p.exprs()
			}
			if p.is("check") {
				for p.accept("check") {
					s.Checks = append(s.Checks, p.expr())
				}
			} else {
				s.Returns = p.returns()
			}
			src.specs = append(src.specs, s)
		case "law":
			s := &core.Spec{Name: p.name().text, Pos: t.pos, Law: true, Result: core.Param{Name: "result", Type: kind(core.Unit)}}
			s.Params = p.params("(", ")", p.specType)
			p.expect(":")
			for p.accept("require") {
				s.Requires = append(s.Requires, p.expr())
			}
			for p.is("check") || s.Checks == nil {
				p.expect("check")
				s.Checks = append(s.Checks, p.expr())
			}
			src.specs = append(src.specs, s)
		default:
			core.Fail(t.pos, "syntax", "expected use, const, type, def, spec or law, found %q", t.text)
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
	n := p.name()
	a := &core.Arm{Pos: n.pos, Name: n.text}
	if p.is("(") {
		p.list("(", ")", func() { a.Binds = append(a.Binds, p.name().text) })
	}
	return a
}

func (p *parser) implFile(src *source) {
	for p.peek().kind != 'e' {
		t := p.peek()
		switch {
		case p.accept("use"):
			p.use(src)
			p.expect(";")
		case p.accept("const"):
			p.constant(src)
			p.expect(";")
		case p.accept("def"):
			p.def(src, t.pos, true)
		case p.accept("struct"):
			v := p.variants("{", "}", p.machineType)
			src.machine = append(src.machine, &core.TypeDecl{Pos: t.pos, Name: v.Name, Struct: true, Machine: []core.Variant{v}})
		case p.accept("enum"):
			d := &core.TypeDecl{Pos: t.pos, Name: p.name().text}
			p.list("{", "}", func() { d.Machine = append(d.Machine, p.variants("(", ")", p.machineType)) })
			src.machine = append(src.machine, d)
		default:
			p.fn(src)
		}
	}
}

func (p *parser) fn(src *source) {
	f := &core.Fn{Pos: p.peek().pos, Proof: p.accept("proof"), Result: kind(core.Unit)}
	p.expect("fn")
	f.Name = p.name().text
	typ := p.machineType
	if f.Proof {
		typ = p.specType
	}
	f.Params = p.params("(", ")", typ)
	if p.accept("->") {
		f.Result = p.machineType()
	}
	for !p.is("{") {
		switch t := p.next(); t.text {
		case "implements":
			src.link[f] = p.name()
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
	f.Body = p.block()
	src.fns = append(src.fns, f)
}

func (p *parser) block() []*core.Stmt {
	p.expect("{")
	var out []*core.Stmt
	for !p.accept("}") {
		out = append(out, p.stmt()...)
	}
	return out
}

func (p *parser) stmt() []*core.Stmt {
	t := p.peek()
	s := &core.Stmt{Pos: t.pos}
	switch {
	case p.accept("ghost"):
		p.expect("let")
		s.Kind, s.Ghost = core.Let, true
		s.Name = p.name().text
		p.expect("=")
		s.Expr = p.expr()
	case p.accept("let"):
		s.Kind, s.Mut = core.Let, p.accept("mut")
		s.Name = p.name().text
		p.expect(":")
		s.Type = p.machineType()
		p.expect("=")
		s.Expr = p.expr()
	case p.accept("proof"):
		s.Kind, s.Ghost, s.Expr = core.Do, true, p.expr()
	case p.accept("assert"):
		s.Kind, s.Ghost, s.Expr = core.Assert, true, p.expr()
		if p.is("{") {
			s.Then = p.block()
			return []*core.Stmt{s}
		}
	case p.accept("return"):
		s.Kind = core.Return
		if !p.is(";") {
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
		return []*core.Stmt{s}
	case p.accept("match"):
		s.Kind, s.Take, s.Expr = core.Match, p.accept("take"), p.expr()
		p.expect("{")
		for !p.accept("}") {
			a := p.pattern()
			p.expect("=>")
			a.Body = p.block()
			s.Arms = append(s.Arms, a)
		}
		return []*core.Stmt{s}
	case p.accept("while"):
		s.Kind, s.Expr = core.While, p.expr()
		p.loop(s)
		return []*core.Stmt{s}
	case p.accept("for"):
		return p.counted(s)
	default:
		e := p.expr()
		if p.accept("=") {
			s.Kind, s.Place, s.Expr = core.Assign, e, p.expr()
		} else {
			s.Kind, s.Expr = core.Do, e
		}
	}
	p.expect(";")
	return []*core.Stmt{s}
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

// duplicate gives an expression that is written once and used twice a node for
// each use, because checking rewrites nodes in place.
func duplicate(e *core.Expr) *core.Expr {
	c := *e
	c.Args = make([]*core.Expr, len(e.Args))
	for i, a := range e.Args {
		c.Args[i] = duplicate(a)
	}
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
	left := p.sum()
	var out *core.Expr
	for {
		t := p.peek()
		if t.kind != 's' && t.text != "is" {
			break
		}
		var kind core.Kind
		swap := false
		switch t.text {
		case "is":
			p.next()
			e := node(core.Is, t.pos, left)
			e.Name = p.name().text
			return e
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
		right := p.sum()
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
	if p.accept("&") {
		mut := p.accept("mut")
		e := node(core.Borrow, t.pos, p.unary())
		e.Mut = mut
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
			e = node(core.Field, t.pos, e)
			e.Name = p.name().text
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
		e.Num, _ = new(big.Int).SetString(t.text, 10)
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
		p.at--
		e := node(core.ListOf, t.pos)
		p.list("[", "]", func() { e.Args = append(e.Args, p.expr()) })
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
	case "size":
		return node(core.Size, t.pos, p.args()...)
	case "set":
		return node(core.Set, t.pos, p.args()...)
	case "push", "pop", "replace", "clone":
		return named(core.Builtin, t.text, p.args()...)
	case "all", "any":
		return p.quantifier(t)
	}
	if t.kind != 'n' || reserved[t.text] {
		core.Fail(t.pos, "syntax", "expected an expression, found %q", t.text)
	}
	if p.is("(") && !p.peek().newline {
		return named(core.Call, t.text, p.args()...)
	}
	return named(core.Var, t.text)
}

func (p *parser) quantifier(t token) *core.Expr {
	p.expect("(")
	body := p.expr()
	p.expect("for")
	e := node(core.All, t.pos)
	if t.text == "any" {
		e.Kind = core.Any
	}
	e.Name = p.name().text
	p.expect("in")
	switch {
	case p.accept("int"):
	case p.accept("range"):
		e.Args = p.args()
		if len(e.Args) == 1 {
			e.Args = append([]*core.Expr{number(t.pos, 0)}, e.Args...)
		}
		if len(e.Args) != 2 {
			core.Fail(t.pos, "syntax", "range takes one or two bounds")
		}
	default:
		e.Args = []*core.Expr{p.or()}
	}
	p.expect(")")
	e.Args = append(e.Args, body)
	return e
}
