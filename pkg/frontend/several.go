package frontend

import (
	"fmt"
	"slices"
	"strconv"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// A function can give several values at once, as in
//
//	fn bounds(xs: List[int]) -> (low: int, high: int)
//
// They are a record that the language declares for each number of values, with a
// name that no program text can spell. So all that comes after the parser knows
// them as it knows any record, and "low, high = bounds(xs)" is a match that has
// one case.

// places are the names of the fields of such a record.
var places = []string{"first", "second", "third", "fourth"}

// severalOf names the record for n values.
func severalOf(n int) string { return core.Several + strconv.Itoa(n) }

func init() {
	for n := 2; n <= len(places); n++ {
		owned[severalOf(n)] = true
	}
}

func isSeveral(t *core.Type) bool {
	return t != nil && t.Kind == core.Named && strings.HasPrefix(t.Name, core.Several)
}

// several declares these records.
func (m *module) several() {
	at := core.Pos{File: "std/language/" + specFile, Line: 1, Col: 1}
	for n := 2; n <= len(places); n++ {
		name := severalOf(n)
		of := decl{mod: m, pos: at}
		v := core.Variant{Name: name}
		for _, field := range places[:n] {
			of.params = append(of.params, typeParam{name: strings.ToUpper(field[:1]) + field[1:]})
			v.Fields = append(v.Fields, core.Param{Name: field, Type: named(of.params[len(of.params)-1].name)})
		}
		m.logic = append(m.logic, &typeDecl{decl: of, TypeDecl: &core.TypeDecl{Pos: at, Name: name, Struct: true, Logic: []core.Variant{v}}, spec: true})
		m.machine = append(m.machine, &typeDecl{decl: of, TypeDecl: &core.TypeDecl{Pos: at, Name: name, Struct: true, Machine: []core.Variant{v}}, spec: true, derived: true})
		m.cases[name], m.open[name] = name, true
	}
}

func enough(pos core.Pos, n int) {
	if n > len(places) {
		core.Fail(pos, "syntax", "at most %d values stand together; give a type with a named field for each", len(places))
	}
}

// answer reads the type behind an arrow, and the names that the ensure lines have
// for what the function gives.
func (p *parser) answer() (t *core.Type, names map[string]*core.Expr) {
	result := func(pos core.Pos) *core.Expr { return variableAt(pos, "result") }
	if p.ahead(1).text == ":" && !p.ahead(2).newline && !p.is("(") {
		n := p.name()
		p.expect(":")
		names = map[string]*core.Expr{n.text: result(n.pos)}
	}
	if !p.is("(") {
		return p.gives(), names
	}
	at := p.peek()
	p.out.apart(p.at)
	names = map[string]*core.Expr{}
	t = &core.Type{Kind: core.Named}
	p.list("(", ")", func() {
		if p.ahead(1).text == ":" {
			n := p.fresh()
			p.next()
			if names[n.text] != nil {
				core.Fail(n.pos, "duplicate", "%s is given twice", n.text)
			}
			enough(n.pos, len(t.Args)+1)
			names[n.text] = node(core.Field, n.pos, result(n.pos))
			names[n.text].Name = places[len(t.Args)]
		}
		t.Args = append(t.Args, p.gives())
	})
	return p.together(at, t), names
}

// together gives several types their record.
func (p *parser) together(at token, t *core.Type) *core.Type {
	if len(t.Args) < 2 {
		core.Fail(at.pos, "syntax", "brackets around types are for several of them, as in -> (int, int)")
	}
	enough(at.pos, len(t.Args))
	t.Name = severalOf(len(t.Args))
	return t
}

// gives reads the type of what a function gives, where several may stand.
func (p *parser) gives() *core.Type {
	defer func(was bool) { p.answers = was }(p.answers)
	p.answers = true
	return p.typ()
}

// brackets reads what stands in round brackets: an expression, or several values
// that are given together.
func (p *parser) brackets(at token) *core.Expr {
	p.at--
	var es []*core.Expr
	p.list("(", ")", func() { es = append(es, p.expr()) })
	switch {
	case len(es) == 0:
		core.Fail(at.pos, "syntax", "expected an expression, found \")\"")
	case len(es) == 1:
		return es[0]
	}
	enough(at.pos, len(es))
	e := node(core.Call, at.pos, es...)
	e.Name = severalOf(len(es))
	return e
}

// apartFrom begins the name of a value until it is taken apart.
const apartFrom = ".results"

// takesApart says that "a, b = ..." comes next, where mut may stand before each name.
func (p *parser) takesApart() bool {
	n := 0
	if p.is("mut") {
		n = 1
	}
	return p.ahead(n).names() && p.ahead(n+1).kind == 's' && p.ahead(n+1).text == ","
}

// takeApart reads such a statement. It names the whole value first and then each
// part of it, which is all that a promise or a proof makes of it.
func (p *parser) takeApart() []*core.Stmt {
	from := p.peek()
	type target struct {
		token
		mut bool
	}
	var to []target
	for {
		mut := p.accept("mut")
		n := p.fresh()
		if mut && n.text == unwanted {
			core.Fail(n.pos, "syntax", "%s stands for a value that nothing reads", unwanted)
		}
		if n.text != unwanted && slices.ContainsFunc(to, func(t target) bool { return t.text == n.text }) {
			core.Fail(n.pos, "duplicate", "%s is given twice", n.text)
		}
		to = append(to, target{n, mut})
		if !p.accept(",") {
			break
		}
	}
	p.expect("=")
	if next := p.ahead(1).text; p.is(channelWord) && (next == "[" || next == "(") {
		if len(to) != 2 || to[0].mut || to[1].mut {
			core.Fail(from.pos, "syntax", "two names are for the ends of a channel, as in out, inbox = channel[int](16)")
		}
		return p.channel(to[0].token, to[1].token)
	}
	enough(from.pos, len(to))
	p.asides++
	whole := &core.Stmt{Kind: core.Let, Ghost: p.ghost, Pos: from.pos, Name: fmt.Sprintf("%s%d", apartFrom, p.asides), Parts: len(to)}
	whole.Expr = p.chosen(from.col, false)
	out := []*core.Stmt{whole}
	for i, n := range to {
		if n.text == unwanted {
			continue
		}
		s := &core.Stmt{Kind: core.Let, Ghost: p.ghost, Pos: n.pos, Name: n.text, Mut: n.mut, Expr: node(core.Field, n.pos, variableAt(n.pos, whole.Name))}
		s.Expr.Name = places[i]
		if known := p.bound(n.text); known == nil {
			p.know(n.token, n.mut)
		} else if n.mut {
			core.Fail(n.pos, "duplicate", "%s is already in scope", n.text)
		} else if !known.mut {
			core.Fail(n.pos, "immutable", "%s has a value already, and it is not declared mut", n.text)
		} else {
			s.Kind, s.Name, s.Place = core.Assign, "", variableAt(n.pos, n.text)
		}
		out = append(out, s)
	}
	return out
}

// partOf says which part of a value that is taken apart a statement of code names,
// or -1.
func partOf(s *core.Stmt) int {
	if s.Ghost || s.Expr == nil || s.Expr.Kind != core.Field || s.Expr.Args[0].Kind != core.Var || !strings.HasPrefix(s.Expr.Args[0].Name, apartFrom) {
		return -1
	}
	return slices.Index(places, s.Expr.Name)
}

// moveApart makes the statements that b begins with, which name the parts of one
// value, a match that moves each part to its name. It also gives how many they are.
func (c *checker) moveApart(b []*core.Stmt) (out []*core.Stmt, n int) {
	whole := b[0].Expr.Args[0]
	t := seenAs(c.lookup(whole).typ)
	arm := &core.Arm{Pos: b[0].Pos, Name: severalOf(len(t.Args)), Binds: slices.Repeat([]string{unwanted}, len(t.Args))}
	for ; n < len(b); n++ {
		s := b[n]
		i := partOf(s)
		if i < 0 || s.Expr.Args[0].Name != whole.Name {
			break
		}
		give, name := &core.Stmt{Kind: core.Assign, Pos: s.Pos, Place: s.Place}, s.Name
		if s.Kind == core.Let {
			first := *s
			first.Expr, first.Later = nil, true
			out = append(out, &first)
			give.First, give.Place = true, variableAt(s.Pos, name)
		} else {
			name = s.Place.Name
		}
		c.taken[".part"]++
		arm.Binds[i] = fmt.Sprintf(".part%d %s", c.taken[".part"], name)
		give.Expr = variableAt(s.Pos, arm.Binds[i])
		arm.Body = append(arm.Body, give)
	}
	return append(out, &core.Stmt{Kind: core.Match, Pos: b[0].Pos, Take: true, Expr: whole, Arms: []*core.Arm{arm}}), n
}

// severally requires that a value that is taken apart has as many parts as there
// are names for them.
func severally(e *core.Expr, n int) {
	t := seenAs(e.Type)
	switch {
	case n == 0: // it is not taken apart
	case !isSeveral(t):
		core.Fail(e.Pos, "type", "this gives one value, of the type %s, and there are %d names for it", t, n)
	case len(t.Args) != n:
		core.Fail(e.Pos, "type", "this gives %d values, and there are %d names for them", len(t.Args), n)
	}
}

// naming puts expressions in the place of names, but not of those that e itself
// gives to something else.
func naming(e *core.Expr, by map[string]*core.Expr) *core.Expr {
	if len(by) == 0 || e == nil {
		return e
	}
	without := func(names ...string) map[string]*core.Expr {
		out := map[string]*core.Expr{}
		for n, x := range by {
			if !slices.Contains(names, n) {
				out[n] = x
			}
		}
		return out
	}
	if e.Kind == core.Var && by[e.Name] != nil {
		out := duplicate(by[e.Name])
		visit(out, func(x *core.Expr) { x.Pos = e.Pos })
		return out
	}
	bound := 0
	switch e.Kind {
	case core.All, core.Any, core.LetIn, core.Total, core.Each:
		if bound = 1; e.Index == core.Filtered && (e.Kind == core.Total || e.Kind == core.Each) {
			bound = 2
		}
	}
	for i, a := range e.Args {
		if i >= len(e.Args)-bound {
			e.Args[i] = naming(a, without(e.Name))
		} else {
			e.Args[i] = naming(a, by)
		}
	}
	for _, a := range e.Arms {
		in := without(a.Binds...)
		a.Result, a.Guard = naming(a.Result, in), naming(a.Guard, in)
	}
	return e
}
