package frontend

import (
	"fmt"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// A text such as f"order {id} costs {total}" holds values where it is written.
// It means what is joined from its parts, in promises and in code.

// formatUse stands for the module that writes numbers. Its interface writtenType
// is for the types whose values can stand in a text, and textOf is their method.
const (
	formatUse   = "\""
	formatPath  = "std/builtin/int"
	writtenType = "Written"
	textOf      = "text"
)

// formatted finds the end of a text with values that begins at i with a quote.
// Within a value there can be texts and brackets.
func formatted(pos core.Pos, src string, i int) int {
	depth := 0
	for i++; i < len(src) && src[i] != '\n'; i++ {
		switch c := src[i]; {
		case depth == 0 && c == '"':
			return i + 1
		case depth == 0 && c == '\\':
			i++
		case depth == 0 && (c == '{' || c == '}') && i+1 < len(src) && src[i+1] == c:
			i++
		case c == '{':
			depth++
		case c == '}' && depth > 0:
			depth--
		case depth > 0 && (c == '"' || c == '\''):
			_, end := quoted(pos, src, i)
			i = end - 1
		}
	}
	core.Fail(pos, "syntax", "the text is not closed")
	return 0
}

// format reads the parts of a text with values.
func (p *parser) format(t token) *core.Expr {
	p.src.uses[formatUse] = token{text: formatPath, pos: t.pos}
	if !p.src.is(operatorsPath) {
		p.src.uses[operatorsUse] = token{text: operatorsPath, pos: t.pos}
	}
	e, s := node(core.Format, t.pos), t.text
	for from := 0; from < len(s); {
		at := from
		var plain strings.Builder
		for ; at < len(s); at++ {
			c := s[at]
			if c == '{' || c == '}' {
				if at+1 < len(s) && s[at+1] == c {
					at++
				} else if c == '{' {
					break
				} else {
					core.Fail(p.inText(t, at), "syntax", "write }} for a bracket that ends no value")
				}
			}
			if plain.WriteByte(s[at]); c == '\\' {
				at++
				plain.WriteByte(s[at])
			}
		}
		if plain.Len() > 0 {
			x := node(core.Text, t.pos)
			x.Name, _ = quoted(t.pos, "\""+plain.String()+"\"", 0)
			e.Args = append(e.Args, x)
		}
		if at == len(s) {
			break
		}
		end := closing(t.pos, s, at)
		e.Args = append(e.Args, p.valueIn(p.inText(t, at+1), s[at+1:end]))
		from = end + 1
	}
	return e
}

// inText gives the place of a byte of a text.
func (p *parser) inText(t token, at int) core.Pos {
	pos := t.pos
	pos.Col += len("f\"") + at
	return pos
}

// closing finds the bracket that ends the value which begins at i.
func closing(pos core.Pos, s string, i int) int {
	depth := 0
	for ; i < len(s); i++ {
		switch s[i] {
		case '{':
			depth++
		case '}':
			if depth--; depth == 0 {
				return i
			}
		case '"', '\'':
			_, end := quoted(pos, s, i)
			i = end - 1
		}
	}
	core.Fail(pos, "syntax", "a value in the text is not closed")
	return 0
}

// valueIn reads an expression that stands within a text.
func (p *parser) valueIn(pos core.Pos, src string) *core.Expr {
	toks := lex(pos.File, src)
	for i := range toks {
		if toks[i].pos.Line > 1 {
			core.Fail(pos, "syntax", "a value in a text stands on one line")
		}
		toks[i].pos.Line = pos.Line
		toks[i].pos.Col += pos.Col - 1
		toks[i].newline = false
	}
	defer func(toks []token, at int, out *Outline, choosing bool) {
		p.toks, p.at, p.out, p.choosing = toks, at, out, choosing
	}(p.toks, p.at, p.out, p.choosing)
	p.toks, p.at, p.out, p.choosing = toks, 0, nil, false
	if p.peek().kind == 'e' {
		core.Fail(pos, "syntax", "there is no value between the brackets; write {{ for a bracket")
	}
	e := p.expr()
	if t := p.peek(); t.kind != 'e' {
		core.Fail(t.pos, "syntax", "expected the end of the value, found %q", t.text)
	}
	return e
}

// writes gives a call of a function of the home of int.
func writes(name string, pos core.Pos, args ...*core.Expr) *core.Expr {
	of := node(core.Var, pos)
	of.Name = formatUse
	e := node(core.Method, pos, append([]*core.Expr{of}, args...)...)
	e.Name = name
	return e
}

// asText gives a value in a text as the text or the number that is written there.
func (c *checker) asText(e *core.Expr, machine, whole bool) (x *core.Expr, number bool) {
	if e.Kind == core.Text {
		if whole {
			valid(e)
		}
		return e, false
	}
	t, bad := c.attempt(duplicate(e), machine)
	if bad != nil {
		panic(bad)
	}
	switch t = seenAs(t); {
	case t.IsInt():
		return e, true
	case t.IsSeq() && t.Elem.IsInt():
		if whole {
			core.Fail(e.Pos, "type", "this is bytes, which may be no text; string.from gives a string if they are, and with bytes for its place the whole may have them, as in x: bytes = f\"...\"")
		}
		return e, false
	case isString(t):
		return e, false
	case c.isWritten(t):
		x = node(core.Method, e.Pos, e)
		x.Name = textOf
		return x, false
	case t.Kind == core.Float:
		core.Fail(e.Pos, "type", "an f64 can be written in several ways; choose one, as in {x.formatFixed(2)}")
	}
	said := node(core.Method, e.Pos, duplicate(e))
	said.Name = textOf
	if as, bad := c.attempt(said, machine); bad == nil && isString(seenAs(as)) {
		core.Fail(e.Pos, "type", "a text takes numbers, texts and what implements Written, and this is %s, which has a method for it: write {%s.%s()}", t, asText(e), textOf)
	}
	core.Fail(e.Pos, "type", "a text takes numbers, texts and what implements Written, and this is %s", t)
	return nil, false
}

// unsigned says that a number is stored as one that may be larger than any int.
func (c *checker) unsigned(e *core.Expr) bool {
	t, _ := c.attempt(duplicate(e), true)
	return t != nil && seenAs(t).Kind == core.U64
}

func (c *checker) isWritten(t *core.Type) (ok bool) {
	want := c.interfaces[c.mods[operatorsPath].full(writtenType)]
	if of := c.opaque[t.Name]; of != nil {
		return of == want
	}
	c.promisesOfAll(c.entry(t), func(of *interfaceDecl) { ok = ok || of == want })
	return ok
}

// joinedAs says what a text with values means: bytes where these are wanted, and
// else the string that has them. Each part of that one is a string, so it is valid.
func (c *checker) joinedAs(e *core.Expr, want *core.Type) *core.Expr {
	if isBytes(want) {
		return c.meaning(c.joined(e, false), text)
	}
	return makes(stringType, c.textType(e.Pos, stringType, false), c.ghost(c.joined(e, true), text))
}

// joined gives the bytes of such a text. If whole, bytes are refused in it.
func (c *checker) joined(e *core.Expr, whole bool) *core.Expr {
	out := node(core.Text, e.Pos)
	for i, a := range e.Args {
		a, number := c.asText(a, false, whole)
		if !number && isString(c.guess(a, false)) {
			a = node(core.Field, a.Pos, a)
			a.Name = "bytes"
		}
		if number {
			a = writes("decimal", a.Pos, a)
		}
		if i == 0 {
			out = a
			continue
		}
		out = node(core.Add, e.Pos, out, a)
	}
	return out
}

// written makes the text, ahead of the statement that uses it.
func (c *checker) written(e *core.Expr, want *core.Type) *core.Expr {
	asBytes := isBytes(want)
	of, empty := ownBytes, node(core.ListOf, e.Pos)
	if empty.Type = ownBytes; !asBytes {
		of = c.textType(e.Pos, stringType, true)
		empty = node(core.Call, e.Pos)
		empty.Name = c.fn(c.fns[c.textModule().full("empty")], nil).Name
		c.called = append(c.called, empty.Name)
		empty.Type = of
	}
	made := c.byID(c.hoist(empty).Name)
	kept := fmt.Sprintf(".held%d", c.taken[".held"])
	made.mut = true
	defer func() { made.mut = false }()
	name := func(k core.Kind) *core.Expr {
		v := node(core.Var, e.Pos)
		v.Name = kept
		if k == core.Var {
			return v
		}
		b := node(core.Borrow, e.Pos, v)
		b.Mut = true
		return b
	}
	for _, a := range e.Args {
		var add *core.Expr
		if a, number := c.asText(a, true, !asBytes); number && !asBytes {
			add = node(core.Method, a.Pos, name(core.Var), a)
			add.Name = "appendInt"
			if c.unsigned(a) {
				add.Name = "appendUnsigned"
			}
		} else if number {
			how := "appendTo"
			if c.unsigned(a) {
				how = "appendUnsigned"
			}
			add = writes(how, a.Pos, name(core.Borrow), a)
		} else {
			add = node(core.Method, a.Pos, name(core.Var), a)
			add.Name = "append"
		}
		s := &core.Stmt{Kind: core.Do, Pos: a.Pos, Expr: add}
		c.stmt(s)
		s.Expr.Spells = s.Expr.Kind == core.Call
		c.hoisted = append(c.hoisted, s)
	}
	if want != nil && want.Kind == core.Lent { // it stays where it is, to be freed there
		of = c.lent(of, true)
	}
	return c.value(name(core.Var), of)
}
