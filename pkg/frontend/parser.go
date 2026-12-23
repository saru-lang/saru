package frontend

import (
	"math/big"

	"github.com/saltbo/attest/pkg/core"
)

type parser struct {
	toks []token
	at   int
}

var reserved = map[string]bool{
	"def": true, "spec": true, "fn": true, "proof": true, "let": true, "mut": true, "ghost": true, "if": true,
	"else": true, "while": true, "return": true, "require": true, "requires": true, "ensures": true, "check": true,
	"invariant": true, "decreases": true, "implements": true, "assert": true, "and": true, "or": true, "not": true,
	"for": true, "in": true, "range": true, "all": true, "any": true, "old": true, "len": true, "set": true,
	"int": true, "bool": true, "i64": true, "list": true, "True": true, "False": true, "result": true,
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
	return t.kind != 'e' && t.text == text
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

func (p *parser) specType() core.Type {
	t := p.next()
	switch t.text {
	case "int":
		return core.Int
	case "bool":
		return core.Bool
	case "list":
		p.expect("[")
		p.expect("int")
		p.expect("]")
		return core.List
	}
	core.Fail(t.pos, "syntax", "expected int, bool or list[int], found %q", t.text)
	return core.None
}

func (p *parser) execType() (core.Type, bool) {
	t := p.next()
	switch t.text {
	case "i64":
		return core.Int, false
	case "bool":
		return core.Bool, false
	case "&":
		mut := p.accept("mut")
		p.expect("[")
		p.expect("i64")
		p.expect("]")
		return core.List, mut
	}
	core.Fail(t.pos, "syntax", "expected i64, bool, &[i64] or &mut [i64], found %q", t.text)
	return core.None, false
}

func (p *parser) params(exec bool) []core.Param {
	var out []core.Param
	p.expect("(")
	for !p.is(")") {
		q := core.Param{Name: p.name().text}
		p.expect(":")
		if exec {
			q.Type, q.Mut = p.execType()
		} else {
			q.Type = p.specType()
		}
		out = append(out, q)
		if !p.accept(",") {
			break
		}
	}
	p.expect(")")
	return out
}

func (p *parser) specFile(prog *core.Program) {
	for p.peek().kind != 'e' {
		if t := p.next(); t.text == "def" {
			d := &core.Def{Name: p.name().text, Pos: t.pos}
			d.Params = p.params(false)
			p.expect("->")
			d.Result = p.specType()
			p.expect(":")
			if p.accept("decreases") {
				d.Decreases = p.expr()
			}
			d.Body = p.returns()
			prog.Defs = append(prog.Defs, d)
		} else if t.text == "spec" {
			s := &core.Spec{Name: p.name().text, Pos: t.pos}
			s.Params = p.params(false)
			p.expect("->")
			s.Result.Name = "result"
			if !p.is("int") && !p.is("bool") && !p.is("list") {
				s.Result.Name = p.name().text
				p.expect(":")
			}
			s.Result.Type = p.specType()
			p.expect(":")
			for p.accept("require") {
				s.Requires = append(s.Requires, p.expr())
			}
			if p.is("check") {
				for p.accept("check") {
					s.Checks = append(s.Checks, p.expr())
				}
			} else {
				s.Returns = p.returns()
			}
			prog.Specs = append(prog.Specs, s)
		} else {
			core.Fail(t.pos, "syntax", "expected def or spec, found %q", t.text)
		}
	}
}

func (p *parser) returns() *core.Expr {
	if t := p.peek(); p.accept("if") {
		c := p.expr()
		p.expect(":")
		p.expect("return")
		a := p.expr()
		return &core.Expr{Kind: core.Cond, Pos: t.pos, Args: []*core.Expr{c, a, p.returns()}}
	}
	p.expect("return")
	return p.expr()
}

func (p *parser) implFile(prog *core.Program, link map[*core.Fn]token) {
	for p.peek().kind != 'e' {
		f := &core.Fn{Pos: p.peek().pos, Proof: p.accept("proof")}
		p.expect("fn")
		f.Name = p.name().text
		f.Params = p.params(!f.Proof)
		if p.accept("->") {
			f.Result, _ = p.execType()
		}
		for !p.is("{") {
			switch t := p.next(); t.text {
			case "implements":
				link[f] = p.name()
			case "requires":
				f.Requires = append(f.Requires, p.expr())
			case "ensures":
				f.Ensures = append(f.Ensures, p.expr())
			case "decreases":
				f.Decreases = p.expr()
			default:
				core.Fail(t.pos, "syntax", "expected a contract or {, found %q", t.text)
			}
		}
		f.Body = p.block()
		prog.Fns = append(prog.Fns, f)
	}
}

func (p *parser) block() []*core.Stmt {
	p.expect("{")
	var out []*core.Stmt
	for !p.accept("}") {
		out = append(out, p.stmt())
	}
	return out
}

func (p *parser) stmt() *core.Stmt {
	t := p.peek()
	s := &core.Stmt{Pos: t.pos}
	switch {
	case p.accept("ghost"):
		p.expect("let")
		s.Kind, s.Ghost, s.Declares = core.Let, true, true
		s.Name = p.name().text
		p.expect("=")
		s.Expr = p.expr()
	case p.accept("let"):
		s.Declares, s.Mut = true, p.accept("mut")
		s.Name = p.name().text
		p.expect(":")
		s.Type, _ = p.execType()
		p.expect("=")
		s.Kind = core.Let
		p.value(s)
	case p.accept("proof"):
		s.Name = ""
		s.Ghost = true
		p.call(s, p.name())
	case p.accept("assert"):
		s.Kind, s.Ghost, s.Expr = core.Assert, true, p.expr()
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
				s.Else = []*core.Stmt{p.stmt()}
			} else {
				s.Else = p.block()
			}
		}
		return s
	case p.accept("while"):
		s.Kind, s.Expr = core.While, p.expr()
		for !p.is("{") {
			if p.accept("invariant") {
				s.Invariants = append(s.Invariants, p.expr())
			} else {
				p.expect("decreases")
				s.Decreases = p.expr()
			}
		}
		s.Then = p.block()
		return s
	default:
		n := p.name()
		switch {
		case p.is("("):
			p.call(s, n)
		case p.accept("["):
			s.Kind, s.Name, s.Index = core.Store, n.text, p.expr()
			p.expect("]")
			p.expect("=")
			s.Expr = p.expr()
		default:
			s.Kind, s.Name = core.Assign, n.text
			p.expect("=")
			p.value(s)
		}
	}
	p.expect(";")
	return s
}

func (p *parser) value(s *core.Stmt) {
	s.Expr = p.expr()
	if s.Expr.Kind == core.Call {
		s.Kind, s.Callee, s.Args, s.Expr = core.CallStmt, s.Expr.Name, s.Expr.Args, nil
	}
}

func (p *parser) call(s *core.Stmt, n token) {
	s.Kind, s.Callee = core.CallStmt, n.text
	s.Args = p.args()
}

func (p *parser) args() []*core.Expr {
	var out []*core.Expr
	p.expect("(")
	for !p.is(")") {
		out = append(out, p.expr())
		if !p.accept(",") {
			break
		}
	}
	p.expect(")")
	return out
}

func node(k core.Kind, pos core.Pos, args ...*core.Expr) *core.Expr {
	return &core.Expr{Kind: k, Pos: pos, Args: args}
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
		var kind core.Kind
		swap := false
		switch t.text {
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
		left = right
	}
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
	if t := p.peek(); p.accept("-") {
		return node(core.Neg, t.pos, p.unary())
	}
	e := p.primary()
	for t := p.peek(); p.is("[") && !t.newline; t = p.peek() {
		p.next()
		e = node(core.Index, t.pos, e, p.expr())
		p.expect("]")
	}
	return e
}

func (p *parser) primary() *core.Expr {
	t := p.next()
	if t.kind == 'd' {
		e := node(core.Num, t.pos)
		e.Num, _ = new(big.Int).SetString(t.text, 10)
		return e
	}
	named := func(k core.Kind, name string, args ...*core.Expr) *core.Expr {
		e := node(k, t.pos, args...)
		e.Name = name
		return e
	}
	switch t.text {
	case "(":
		e := p.expr()
		p.expect(")")
		return e
	case "True", "False":
		return named(core.Truth, t.text)
	case "result":
		return named(core.Var, "result")
	case "mut":
		return named(core.Var, "mut "+p.name().text)
	case "old":
		p.expect("(")
		n := p.name().text
		p.expect(")")
		return named(core.Old, n)
	case "len":
		return node(core.Len, t.pos, p.args()...)
	case "set":
		return node(core.Set, t.pos, p.args()...)
	case "all", "any":
		p.expect("(")
		body := p.expr()
		p.expect("for")
		v := p.name().text
		p.expect("in")
		kind := core.All
		if t.text == "any" {
			kind = core.Any
		}
		var args []*core.Expr
		switch {
		case p.accept("int"):
		case p.accept("range"):
			args = p.args()
			if len(args) == 1 {
				zero := node(core.Num, t.pos)
				zero.Num = new(big.Int)
				args = append([]*core.Expr{zero}, args...)
			}
			if len(args) != 2 {
				core.Fail(t.pos, "syntax", "range takes one or two bounds")
			}
		default:
			args = []*core.Expr{p.or()}
		}
		p.expect(")")
		return named(kind, v, append(args, body)...)
	}
	if t.kind != 'n' || reserved[t.text] {
		core.Fail(t.pos, "syntax", "expected an expression, found %q", t.text)
	}
	if p.is("(") && !p.peek().newline {
		return named(core.Call, t.text, p.args()...)
	}
	return named(core.Var, t.text)
}
