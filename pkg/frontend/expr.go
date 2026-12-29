package frontend

import (
	"math"
	"math/big"
	"slices"
	"strconv"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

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

// given reads the arguments of a call. Those with a name come last.
func (p *parser) given(e *core.Expr) {
	p.list("(", ")", func() {
		if p.peek().kind == 'n' && p.ahead(1).kind == 's' && p.ahead(1).text == "=" {
			e.Arms = append(e.Arms, p.field())
			return
		}
		if at := p.peek(); len(e.Arms) > 0 {
			core.Fail(at.pos, "syntax", "an argument without a name comes before those with one")
		}
		e.Args = append(e.Args, p.expr())
	})
}

// field reads name = value.
func (p *parser) field() *core.Arm {
	n := p.name()
	p.expect("=")
	return &core.Arm{Pos: n.pos, Name: n.text, Result: p.expr()}
}

// ordered puts the arguments that a call gives by name in their places, once
// it is known what is called.
func ordered(e *core.Expr, params []core.Param) {
	if len(e.Arms) == 0 {
		if n := len(e.Args); n < len(params) {
			out := append(slices.Clone(e.Args), make([]*core.Expr, len(params)-n)...)
			if name := leftOut(e, out, params); name == "" {
				e.Args = out
			} else if params[len(params)-1].Default != nil {
				core.Fail(e.Pos, "type", "%s is not given", name)
			}
		}
		return
	}
	out := make([]*core.Expr, len(params))
	if copy(out, e.Args); len(e.Args) > len(params) {
		core.Fail(e.Pos, "type", "expected %d arguments, found %d", len(params), len(e.Args)+len(e.Arms))
	}
	for _, a := range e.Arms {
		i := slices.IndexFunc(params, func(q core.Param) bool { return q.Name == a.Name })
		if i < 0 {
			var names []string
			for _, q := range params {
				if q.Name != "self" {
					names = append(names, q.Name)
				}
			}
			core.Fail(a.Pos, "unknown-name", "%s takes no %s; it takes %s", e.Name, a.Name, strings.Join(names, ", "))
		}
		if out[i] != nil {
			core.Fail(a.Pos, "duplicate", "%s is given twice", a.Name)
		}
		out[i] = a.Result
	}
	if name := leftOut(e, out, params); name != "" {
		core.Fail(e.Pos, "type", "%s is not given", name)
	}
	e.Args, e.Arms = out, nil
}

// asks gives the parameters of a function as its promise names them.
func (c *checker) asks(t *fnDecl) []core.Param { return c.valued(t.mod, t.Name, c.names(t)) }

// names finds them, without what an interface says of them.
func (c *checker) names(t *fnDecl) []core.Param {
	if t.contract != nil {
		return t.contract.Params
	}
	var of *specDecl
	if t.implements != nil {
		c.in(context{mod: t.mod}, func() { of = c.specs[t.mod.full(t.implements.text)] })
	}
	if of != nil {
		return of.Params
	}
	// The code of a method of a type goes by the name of what is stored.
	if d := c.defs[t.mod.full(strings.Replace(t.Name, stored, "", 1))]; d != nil && len(d.Params) == len(t.Params) {
		return d.Params
	}
	return t.Params
}

// unnamed refuses names for the arguments of what has none for them.
func unnamed(e *core.Expr) {
	if len(e.Arms) > 0 {
		core.Fail(e.Arms[0].Pos, "syntax", "the arguments of %s have no names", e.Name)
	}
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
			arm.Body, arm.Guard = repeated(a.Body), duplicate(a.Guard)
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
	var r room
	r.measure(e)
	r.nodes, r.args = make([]core.Expr, 0, r.count), make([]*core.Expr, 0, r.count)
	return r.duplicate(e)
}

// room is for the nodes of one expression, which are made at once, as most of the time that a
// copy takes is asking for memory.
type room struct {
	count int
	nodes []core.Expr
	args  []*core.Expr
}

func (r *room) measure(e *core.Expr) {
	if e == nil {
		return
	}
	r.count++
	for _, a := range e.Args {
		r.measure(a)
	}
}

func (r *room) duplicate(e *core.Expr) *core.Expr {
	if e == nil {
		return nil
	}
	r.nodes = append(r.nodes, *e)
	c := &r.nodes[len(r.nodes)-1]
	if from := len(r.args); e.Args != nil {
		r.args = append(r.args, e.Args...)
		c.Args = r.args[from:len(r.args):len(r.args)]
		for i, a := range c.Args {
			c.Args[i] = r.duplicate(a)
		}
	}
	c.Arms = make([]*core.Arm, len(e.Arms))
	for i, a := range e.Arms {
		arm := *a
		arm.Binds = append([]string{}, a.Binds...)
		arm.Result, arm.Guard = duplicate(a.Result), duplicate(a.Guard)
		c.Arms[i] = &arm
	}
	return c
}

func (p *parser) expr() *core.Expr {
	from := p.at
	e := p.implies()
	// An if at the start of a line goes on with the line before it if it stands
	// further to the right, and is a statement otherwise.
	if t := p.peek(); p.is("if") && (!t.newline || t.col > p.col) {
		cond := p.at
		p.next()
		c := p.asked()
		other := p.at
		p.expect("else")
		e = node(core.Cond, t.pos, c, e, p.expr())
		p.out.chosen(from, p.at, cond, other)
	}
	p.out.whole(from, p.at)
	return e
}

// implies reads A implies B, which says B or not A. It binds to the right.
func (p *parser) implies() *core.Expr {
	from := p.at
	e := p.or()
	t := p.peek()
	if !p.accept("implies") {
		return e
	}
	at := p.at - 1
	then := p.implies()
	p.out.joined(from, p.at, []int{at})
	// The first of all that the right side offers is that the left one fails.
	first := &then
	for (*first).Kind == core.Or {
		first = &(*first).Args[0]
	}
	*first = node(core.Or, t.pos, node(core.Not, e.Pos, e), *first)
	return then
}

func (p *parser) or() *core.Expr {
	from, ors := p.at, []int(nil)
	e := p.and()
	for t := p.peek(); p.accept("or"); t = p.peek() {
		ors = append(ors, p.at-1)
		e = node(core.Or, t.pos, e, p.and())
	}
	p.out.joined(from, p.at, ors)
	return e
}

func (p *parser) and() *core.Expr {
	from, ands := p.at, []int(nil)
	e := p.not()
	for t := p.peek(); p.accept("and"); t = p.peek() {
		ands = append(ands, p.at-1)
		e = node(core.And, t.pos, e, p.not())
	}
	p.out.joined(from, p.at, ands)
	return e
}

func (p *parser) not() *core.Expr {
	if t := p.peek(); p.accept("not") {
		return node(core.Not, t.pos, p.not())
	}
	from, signs := p.at, []int(nil)
	defer func() { p.out.joined(from, p.at, signs) }()
	left := p.bits()
	var out *core.Expr
	for {
		t := p.peek()
		if t.kind != 's' && t.text != "is" && t.text != "in" && !(t.text == "not" && p.ahead(1).text == "in") {
			break
		}
		var kind core.Kind
		swap := false
		switch t.text {
		case "is":
			p.next()
			other := p.accept("not")
			e := node(core.Is, t.pos, left)
			of := p.path()
			p.valued(of)
			if e.Name = of.text; other {
				return node(core.Not, t.pos, e)
			}
			return e
		case "in", "not":
			// x in xs says that some element of xs is x.
			signs = append(signs, p.at)
			p.next()
			some := node(core.Any, t.pos)
			some.Name = member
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
		signs = append(signs, p.at)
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
			from, signs := p.at, []int(nil)
			e := next()
			for t := p.peek(); p.accept(text); t = p.peek() {
				signs = append(signs, p.at-1)
				e = p.operation(k, t.pos, e, next())
			}
			p.out.joined(from, p.at, signs)
			return e
		}
	}
	return level("|", core.BitOr, level("^", core.BitXor, level("&", core.BitAnd, p.shift)))()
}

func (p *parser) shift() *core.Expr {
	from, signs := p.at, []int(nil)
	e := p.sum()
	for {
		t, at := p.peek(), p.at
		switch {
		case p.accept("<<"):
			e = p.operation(core.Shl, t.pos, e, p.sum())
		case p.accept(">>"):
			e = p.operation(core.Shr, t.pos, e, p.sum())
		default:
			p.out.joined(from, p.at, signs)
			return e
		}
		signs = append(signs, at)
	}
}

// operation makes an operation on bits. std::math::bits says what these mean.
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
	from, signs := p.at, []int(nil)
	e := p.product()
	for {
		t, at := p.peek(), p.at
		switch {
		case p.accept("+"):
			e = node(core.Add, t.pos, e, p.product())
		case p.accept("-"):
			e = node(core.Sub, t.pos, e, p.product())
		default:
			p.out.joined(from, p.at, signs)
			return e
		}
		signs = append(signs, at)
	}
}

func (p *parser) product() *core.Expr {
	from, signs := p.at, []int(nil)
	e := p.unary()
	for {
		t, at := p.peek(), p.at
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
			p.out.joined(from, p.at, signs)
			return e
		}
		signs = append(signs, at)
	}
}

func (p *parser) unary() *core.Expr {
	t := p.peek()
	if p.accept("-") {
		p.out.tight(p.at)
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
	if p.accept("try") {
		return p.try(t)
	}
	if n := p.ahead(1); t.text == spawnWord && t.kind == 'n' && n.names() && !n.newline {
		return p.start()
	}
	e := p.primary()
	for {
		t := p.peek()
		switch {
		case p.is("[") && !t.newline:
			p.next()
			p.out.open(p.at - 1)
			if p.accept(":") {
				p.out.colon(p.at - 1)
				e = node(core.SliceOf, t.pos, e, number(t.pos, 0), p.expr())
			} else if i := p.expr(); p.accept(":") {
				p.out.colon(p.at - 1)
				if p.is("]") {
					e = node(core.SliceOf, t.pos, e, i, node(core.Len, t.pos, duplicate(e)))
				} else {
					e = node(core.SliceOf, t.pos, e, i, p.expr())
				}
			} else {
				e = node(core.Index, t.pos, e, i)
			}
			p.expect("]")
			p.out.close(p.at - 1)
		case p.is(".") && !t.newline:
			p.next()
			n := p.next()
			if n.kind != 'n' {
				core.Fail(n.pos, "syntax", "expected a field or a method, found %q", n.text)
			}
			targs := p.typeArgs(n.text)
			if !p.is("(") || p.peek().newline {
				if e.Kind == core.Var && homes[e.Name] != nil {
					p.mayAsk(n)
				}
				e = node(core.Field, t.pos, e)
				e.Name, e.Targs = n.text, targs
				break
			}
			if e.Kind == core.Var && makers[e.Name] && n.text == creates {
				e = p.maker(e)
				break
			}
			if n.text == "with" {
				e = node(core.With, t.pos, e)
				p.list("(", ")", func() { e.Arms = append(e.Arms, p.field()) })
				break
			}
			p.mayAsk(n)
			e = node(core.Method, t.pos, e)
			p.given(e)
			if e.Name, e.Targs = n.text, targs; n.text == results {
				p.src.uses[errorsUse] = token{text: errorsPath, pos: n.pos}
			}
		case p.is("(") && !t.newline && (e.Kind == core.Index || e.Kind == core.Method || e.Kind == core.Call):
			e = node(core.Method, t.pos, e)
			e.Name = applies
			p.given(e)
		default:
			return e
		}
	}
}

func (p *parser) primary() *core.Expr {
	if t := p.peek(); t.newline && t.col <= 1 && p.at > 0 && p.toks[p.at-1].kind == 's' {
		// Else the next declaration would be taken for a part of this one.
		core.Fail(p.toks[p.at-1].pos, "syntax", "a value has to stand behind %q", p.toks[p.at-1].text)
	}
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
		} else if octal, ok := strings.CutPrefix(t.text, "0o"); ok {
			e.Num, _ = new(big.Int).SetString(octal, 8)
		} else if binary, ok := strings.CutPrefix(t.text, "0b"); ok {
			e.Num, _ = new(big.Int).SetString(binary, 2)
		} else {
			e.Num, _ = new(big.Int).SetString(t.text, 10)
		}
		return e
	case 'f':
		f, err := strconv.ParseFloat(t.text, 64)
		if err != nil {
			core.Fail(t.pos, "syntax", "%s is too large for an f64", t.text)
		}
		e := named(core.Real, t.text)
		e.Num = new(big.Int).SetUint64(math.Float64bits(f))
		return e
	case 'c':
		p.needsText(t.pos)
		return characterOf(t)
	case 't':
		p.needsText(t.pos)
		return named(core.Text, t.text)
	case 'w':
		return p.format(t)
	case 'e':
		core.Fail(t.pos, "syntax", "expected an expression, found the end of the file")
	}
	switch t.text {
	case "(":
		p.out.apart(p.at - 1)
		return p.brackets(t)
	case "[":
		p.out.apart(p.at - 1)
		p.at--
		e := node(core.ListOf, t.pos)
		p.list("[", "]", func() {
			e.Args = append(e.Args, p.expr())
			if len(e.Args) == 1 && p.is("for") {
				e = p.rounds(core.Each, t.pos, e.Args[0])
			}
		})
		return e
	case "{":
		return p.braces(t)
	case "true", "false":
		return named(core.Truth, map[string]string{"true": "True", "false": "False"}[t.text])
	case "fn":
		return p.nameless(t)
	case "old":
		p.expect("(")
		n := p.name().text
		p.expect(")")
		p.reads(n)
		return named(core.Old, n)
	case "len":
		return node(core.Len, t.pos, p.args()...)
	case "f64":
		if _, of := core.Functions[p.ahead(1).text]; p.is(".") && !of {
			break // f64.parse(s) is what its home has
		}
		name := ""
		if p.accept(".") {
			name = p.next().text
			if _, ok := core.Functions[name]; !ok || name == "" {
				core.Fail(t.pos, "unknown-name", "there is no function f64.%s", name)
			}
		}
		return named(core.Math, name, p.args()...)
	case "all", "any":
		return p.quantifier(t)
	case "sum", "size", "set", "hash", "embed": // are names everywhere else
		if !p.is("(") || p.peek().newline {
			break
		}
		if t.text == "embed" {
			return p.embed(t)
		}
		if t.text == "sum" {
			return p.quantifier(t)
		}
		return node(map[string]core.Kind{"size": core.Size, "set": core.Set, "hash": core.Hash}[t.text], t.pos, p.args()...)
	}
	if textTypes[t.text] && (p.is(".") || p.src.declaresText()) {
		p.needsText(t.pos)
	} else if homes[t.text] != nil && t.kind == 'n' && p.is(".") {
		// List.sortHas(xs, y) names what the home of the type has
	} else if !t.names() && (foreign[t.text] != "" || !p.meansName(t)) {
		core.Fail(t.pos, "syntax", "expected an expression, found %q%s", t.text, foreign[t.text])
	}
	p.inCode(t)
	p.valued(t)
	p.needsTable(t)
	p.maySpeakOf(t)
	targs := p.typeArgs(t.text)
	if p.is("(") && !p.peek().newline {
		if makers[t.text] {
			core.Fail(t.pos, "syntax", "a value of %s is made with %s.%s(...)", t.text, t.text, creates)
		}
		p.reads(t.text)
		p.mayMean(t)
		p.mayLackType(t)
		e := named(core.Call, t.text)
		p.given(e)
		e.Targs = targs
		return e
	}
	p.reads(t.text)
	if capital(t.text) {
		p.mayLackType(t)
	}
	e := named(core.Var, t.text)
	e.Targs = targs
	return e
}

// typeNext says that the word n words later begins a type. One that begins the
// place of a function in a list, as in fs[i](x), has a small letter and is no
// type of the language.
func (p *parser) typeNext(n int) bool {
	for p.ahead(n+1).text == "." && p.ahead(n+1).kind == 's' {
		n += 2
	}
	t := p.ahead(n)
	return t.kind == 'n' && (capital(t.text) || t.text == "view" || t.text == "fn" || builtinTypes[t.text] != nil || textTypes[t.text])
}

// typeArgs parses type arguments where they are given: before a call, or
// before a function of a type, as in Map[bytes, i64].new(). Names of types
// start with a capital, so a bracket after any other name holds an index.
func (p *parser) typeArgs(of string) []*core.Type {
	if !p.is("[") || p.peek().newline || !p.typeNext(1) {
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
	var out []*core.Type
	p.list("[", "]", func() { out = append(out, p.typ()) })
	return out
}

func capital(name string) bool { return name[0] >= 'A' && name[0] <= 'Z' }

func (p *parser) quantifier(t token) *core.Expr {
	p.expect("(")
	p.out.open(p.at - 1)
	e := p.rounds(map[string]core.Kind{"all": core.All, "any": core.Any, "sum": core.Total}[t.text], t.pos, p.expr())
	p.expect(")")
	p.out.close(p.at - 1)
	return e
}

// rounds parses what follows the body of a quantifier, a sum or a list.
func (p *parser) rounds(k core.Kind, pos core.Pos, body *core.Expr) *core.Expr {
	p.expect("for")
	p.out.mayBreak(p.at - 1)
	e := node(k, pos)
	e.Name = p.fresh().text
	p.expect("in")
	if at := p.peek(); p.accept("move") {
		if k != core.Each {
			core.Fail(at.pos, "syntax", "this only looks at the elements, so it has no use for move")
		}
		if p.spec || p.ghost {
			core.Fail(at.pos, "syntax", "move is about memory, so it belongs in code that runs")
		}
		e.Move = true
	}
	switch {
	case e.Move:
		e.Args = []*core.Expr{p.or()}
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
		p.out.mayBreak(p.at - 1)
		switch c := p.or(); k {
		case core.All:
			body = node(core.Or, pos, node(core.Not, pos, c), body)
		case core.Any:
			body = node(core.And, pos, c, body)
		default:
			e.Args, e.Index = append(e.Args, c), core.Filtered
		}
	}
	e.Args = append(e.Args, body)
	return e
}
