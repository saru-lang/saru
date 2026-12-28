package frontend

import (
	"crypto/sha256"
	"fmt"
	"slices"
	"strconv"
	"unicode/utf8"

	"github.com/saru-lang/saru/pkg/core"
)

// string and char are records that the library declares in std::string, with an
// invariant that says that they are valid. So the kernel and the verifier know
// nothing of them, and whoever makes one shows that it is valid. What the language
// adds is here:
//
//   - the names of the two mean the same in every module,
//   - a literal is a string, bytes, a char or a number, as its place asks for,
//   - the bytes of a string stand where bytes are wanted,
//   - "for c in s" goes over the characters.
//
// The bytes of a string are its field, so giving them is no change of the type of a
// value: a List[string] is no List[bytes], and no method is found by the other name.

const (
	stringType = core.StringName
	charType   = "char"
	// stringUse stands for the module that declares them.
	stringUse  = "\"string"
	stringPath = "std/builtin/string"
	// oneByte and oneChar mark a number that is written as a character. Only the
	// first can be a byte.
	oneByte = "'"
	oneChar = "''"
	// bareText marks the text in the constant that a literal becomes.
	bareText = -3
	// byteText marks a constant text that its declaration says to be bytes.
	byteText = -4
)

var textTypes = map[string]bool{stringType: true, charType: true}

// declaresText says that the words of a file declare string or char.
func declaresText(toks []token) bool {
	for i, t := range toks[:max(0, len(toks)-2)] {
		if t.newline && (t.text == "type" || t.text == "impl") && textTypes[toks[i+1].text] && toks[i+2].text != "implements" {
			return true
		}
	}
	return false
}

// declaresText says that a module is the one that declares string and char.
func (m *module) declaresText() bool {
	return m.hasText || m.path == stringPath || m.path == "" && m.pkg != nil && m.pkg.Path == stringPath
}

// textModule gives that module, which may be the one that is checked.
func (c *checker) textModule() *module {
	if m := c.mods[stringPath]; m != nil {
		return m
	}
	return c.mods[""]
}

func (p *parser) needsText(pos core.Pos) {
	if !p.src.language {
		p.src.uses[stringUse] = token{text: stringPath, pos: pos}
	}
}

func isString(t *core.Type) bool {
	return t != nil && (t.Kind == core.Named && t.Name == stringType || t.Kind == core.Lent && isString(t.Elem))
}

func isChar(t *core.Type) bool { return t != nil && t.Kind == core.Named && t.Name == charType }

// isBytes says that t is bytes, in promises or in code.
func isBytes(t *core.Type) bool {
	return t != nil && t.IsSeq() && (t.Elem.Octet || t.Elem.Kind == core.U8)
}

// character says that a number is written as a character.
func character(e *core.Expr) bool {
	return e.Kind == core.Num && (e.Name == oneByte || e.Name == oneChar)
}

// characterOf reads what stands between two quotes ' ... '.
func characterOf(t token) *core.Expr {
	if len(t.text) == 1 {
		e := number(t.pos, int64(t.text[0]))
		e.Name = oneByte
		return e
	}
	r, _ := utf8.DecodeRuneInString(t.text)
	e := number(t.pos, int64(r))
	e.Name = oneChar
	return e
}

// aCharacter says that a text is one character, or a single byte.
func aCharacter(s string) bool {
	return len(s) == 1 || utf8.ValidString(s) && utf8.RuneCountInString(s) == 1
}

// textType gives one of the two types. It may be the first to ask for it, and what is
// looked up in the module of the type says nothing of the place at hand.
func (c *checker) textType(pos core.Pos, name string, machine bool) *core.Type {
	defer func(here core.Pos) { c.here = here }(c.here)
	return c.instance(pos, c.types[name], nil, machine)
}

// wording says that e is a text that is written out, whose type its place says.
func (c *checker) wording(e *core.Expr, machine bool) bool {
	if e.Type != nil {
		return false
	}
	if k := e.Kind; k == core.Var || k == core.Field {
		c.named(e, machine)
	}
	switch e.Kind {
	case core.Text:
		return e.Index != byteText
	case core.Format:
		return true
	case core.Cond:
		return c.wording(e.Args[1], machine) && c.wording(e.Args[2], machine)
	case core.Add, core.Concat:
		return c.wording(e.Args[0], machine) && c.wording(e.Args[1], machine)
	case core.Method:
		return e.Name == "clone" && len(e.Args) == 1 && c.wording(e.Args[0], machine)
	}
	return false
}

// listedText gives the type that is wanted of e where a list is asked for. A text
// that is written out is its bytes there.
func (c *checker) listedText(e *core.Expr, want *core.Type, machine bool) *core.Type {
	if want != nil || !c.wording(e, machine) {
		return want
	}
	if machine {
		return ownBytes
	}
	return text
}

// notListed refuses a value where a list is asked for.
func notListed(e *core.Expr) {
	noPositions(e.Pos, e.Type, "positions")
	core.Fail(e.Pos, "type", "expected a list, found %s", e.Type)
}

// follows gives the type of a literal that stands beside another value, or nil.
func (c *checker) follows(e, other *core.Expr, machine bool) *core.Type {
	switch {
	case character(e) && (!character(other) || e.Name == oneByte && other.Name == oneChar):
	case c.wording(e, machine) && !c.wording(other, machine):
	default:
		return nil
	}
	t, bad := c.attempt(duplicate(other), machine)
	if bad != nil {
		return nil
	}
	t = seenAs(t)
	if character(e) && isChar(t) || !character(e) && (isString(t) || isBytes(t)) {
		if t.Kind == core.Slice {
			return ownBytes
		}
		return t
	}
	return nil
}

// followsAll finds it among several values, which all have one type.
func (c *checker) followsAll(es []*core.Expr, machine bool) *core.Type {
	if len(es) == 0 || !character(es[0]) && !c.wording(es[0], machine) {
		return nil
	}
	for _, x := range es[1:] {
		if t := c.follows(es[0], x, machine); t != nil {
			return t
		}
	}
	return nil
}

// valid refuses a text that is written out and is no string.
func valid(e *core.Expr) {
	if !utf8.ValidString(e.Name) {
		core.Fail(e.Pos, "type", "this text is not valid UTF-8, so it is no string; where it is meant as bytes, say so, as in x: bytes = ...")
	}
}

// literalText gives a text that is written out its type.
func (c *checker) literalText(e *core.Expr, want *core.Type, machine bool) *core.Expr {
	if isBytes(want) || e.Index == byteText {
		if e.Type, e.Index = text, 0; machine {
			if e.Type = ownBytes; want == nil || !isBytes(want) || want.Kind == core.Slice {
				e.Type = peekText
			}
		}
		return e
	}
	valid(e)
	if !machine {
		e.Type = text
		return makes(stringType, c.textType(e.Pos, stringType, false), e)
	}
	if e.Index == bareText {
		e.Type, e.Index = ownBytes, 0
		return makes(stringType, c.textType(e.Pos, stringType, true), e)
	}
	// It lies in the program once, as a constant does, and is shown to be valid once.
	defer func(here core.Pos) { c.here = here }(c.here)
	k := c.texts[e.Name]
	if k == nil {
		is := node(core.Text, e.Pos)
		is.Name, is.Index = e.Name, bareText
		k = &constant{mod: c.mods[stringPath], name: fmt.Sprintf("text'%x", sha256.Sum256([]byte(e.Name))), is: is, typed: named(stringType)}
		c.texts[e.Name] = k
	}
	if want != nil && want.Kind == core.Lent {
		c.reads(e, k)
	} else {
		c.gives(e, k, true)
	}
	if want != nil && want.Kind != core.Lent && e.Kind != core.Method {
		call := *e
		*e = *node(core.Method, e.Pos, &call)
		e.Name = "clone"
	}
	return c.value(e, want)
}

func makes(name string, t *core.Type, of *core.Expr) *core.Expr {
	e := built(core.Make, of, t, of)
	e.Name = name
	return e
}

// literalChar gives a character that is written out its type: a char where one is
// wanted, and a number where it is one byte.
func (c *checker) literalChar(e *core.Expr, want *core.Type, machine bool) *core.Expr {
	wide := e.Name == oneChar
	if e.Name = ""; !wide && !isChar(want) {
		return nil // a number like any other
	}
	if want != nil && want.IsInt() {
		core.Fail(e.Pos, "type", "this character takes more than one byte, so it is a char and no number")
	}
	t := c.textType(e.Pos, charType, machine)
	if e.Type = integer; machine {
		e.Type = c.prog.Type(t.Name).Machine[0].Fields[0].Type
	}
	return makes(charType, t, e)
}

// bytesIn gives the bytes of a string, which e names or shows.
func bytesIn(e *core.Expr, machine bool) *core.Expr {
	out := built(core.Field, e, text, e)
	if out.Name = "bytes"; machine {
		out.Type = ownBytes
	}
	return out
}

// asBytes gives the bytes of a string where bytes are wanted, and nil for anything
// else. Whoever only looks at them gets a view of the field.
func (c *checker) asBytes(e *core.Expr, want *core.Type, machine bool) *core.Expr {
	if !isBytes(want) || !isString(e.Type) {
		return nil
	}
	if !machine {
		return bytesIn(e, false)
	}
	if want.Kind == core.Slice {
		if e = behind(e); e.Kind != core.Var && e.Kind != core.Field && e.Kind != core.Index && e.Kind != core.Shown {
			e = c.hoist(e)
		}
		return &core.Expr{Kind: core.Borrow, Pos: e.Pos, Type: want, Args: []*core.Expr{bytesIn(e, true)}}
	}
	if e.Type.Kind == core.Lent {
		core.Fail(e.Pos, "type", "expected bytes, found a view of a string; clone it first")
	}
	call := node(core.Call, e.Pos, e)
	call.Name, call.Index = c.fn(c.fns[stringType+".toBytes"], nil).Name, resolved
	return c.value(call, want)
}

// noPositions says why a string is no list.
func noPositions(pos core.Pos, t *core.Type, what string) {
	if isString(t) {
		core.Fail(pos, "type", "a string has no %s, because a character can take several bytes; its bytes have, as in b: bytes = s, and s.countBytes() and s.countChars() give both lengths", what)
	}
}

// overString makes "for c in s" a loop over the places where characters begin.
//
//	at = 0
//	proof: nth = 0
//	while at < len(s.bytes):
//	    invariant isPlace(s, at, nth)
//	    c = s.charFrom(at, nth)
//	    ...
//	    at += c.size()
//	    proof: nth += 1
//
// A loop with an index has that in the place of nth.
func (c *checker) overString(s *core.Stmt) {
	c.taken[listed]++
	n := strconv.Itoa(c.taken[listed])
	pos, x := s.Expr.Pos, s.Arms[0]
	v := func(name string) *core.Expr { return variableAt(pos, name) }
	call := func(name string, args ...*core.Expr) *core.Expr {
		e := node(core.Method, pos, args...)
		e.Name = name
		return e
	}
	over, at, nth, item := listed+n, ".at"+n, ".nth"+n, x.Binds[len(x.Binds)-1]
	ghost := len(x.Binds) == 1 || x.Binds[0] == unwanted
	if !ghost {
		nth = x.Binds[0]
	}
	named := item
	if item == unwanted {
		named = ".char" + n
	}
	let := func(name string, mut bool, t *core.Type, e *core.Expr) *core.Stmt {
		return &core.Stmt{Kind: core.Let, Pos: x.Pos, Name: name, Mut: mut, Type: t, Expr: e}
	}
	step := func(name string, by *core.Expr) *core.Stmt {
		return &core.Stmt{Kind: core.Assign, Counts: true, Pos: x.Pos, Place: v(name), Expr: node(core.Add, x.Pos, v(name), by)}
	}
	var out []*core.Stmt
	from := s.Expr
	switch from.Kind {
	case core.Var, core.Field, core.Index:
	default: // the string has no owner yet
		out = append(out, let(".made"+n, false, nil, from))
		from = v(".made" + n)
	}
	list := let(over, false, nil, from)
	list.Shows = true
	word := kind(core.I64)
	first := indexed(let(nth, true, word, number(pos, 0)))
	if first.Ghost = ghost; ghost {
		first.Type = nil
	}
	size := ".size" + n
	s.Then = append([]*core.Stmt{let(named, false, nil, call("charFrom", v(over), v(at), v(nth))), let(size, false, nil, call("countBytes", v(named)))}, s.Then...)
	s.Then = append(early(s.Then, func() *core.Stmt { return step(at, v(size)) }), step(at, v(size)))
	s.Then = append(early(s.Then, func() *core.Stmt { t := step(nth, number(x.Pos, 1)); t.Ghost = ghost; return t }), step(nth, number(x.Pos, 1)))
	s.Then[len(s.Then)-1].Ghost = ghost
	loop := *s
	*s = core.Stmt{Kind: core.Block, Pos: s.Pos}
	loop.Kind, loop.Arms = core.While, nil
	bytes := func() *core.Expr { e := node(core.Field, pos, v(over)); e.Name = "bytes"; return e }
	loop.Expr = node(core.Lt, pos, v(at), node(core.Len, pos, bytes()))
	place := node(core.Call, pos, v(over), v(at), v(nth))
	place.Name, place.Index = c.mods[stringPath].full("isPlace"), spelled
	loop.Invariants = append([]*core.Expr{place}, loop.Invariants...)
	loop.Decreases = []*core.Expr{node(core.Sub, pos, node(core.Len, pos, bytes()), v(at))}
	s.Then = append(out, list, let(at, true, word, number(pos, 0)), first, &loop)
	c.stmt(s)
}

// bytesOf gives a text that is written out its type where a list is asked for.
func (c *checker) bytesOf(e *core.Expr) *core.Expr {
	if !c.wording(e, true) {
		return e
	}
	if e.Kind == core.Text {
		return c.hoist(c.value(e, peekText))
	}
	return c.hoist(c.value(e, ownBytes))
}

// formats says that a text with values in it is part of e, which has to be made.
func formats(e *core.Expr) bool {
	return e.Kind == core.Format || slices.ContainsFunc(e.Args, formats)
}

// lentText gives what an "if" within a statement chooses between, which are views.
func lentText(t *core.Type) *core.Type {
	switch {
	case isString(t) && t.Kind == core.Named:
		return &core.Type{Kind: core.Lent, Elem: t}
	case isBytes(t):
		return peekText
	}
	return t
}

// beheld gives the type of a literal that is only looked at. A char holds no memory,
// so it is as good as a view of it.
func (c *checker) beheld(t *core.Type) *core.Type {
	if isChar(t) || t.IsView() {
		return t
	}
	return c.lent(t, true)
}

// joins says that a call makes the text that e is, or a side of it.
func joins(e *core.Expr) bool {
	return e.Kind == core.Add || e.Kind == core.Method || e.Kind == core.Cond && slices.ContainsFunc(e.Args[1:], joins)
}
