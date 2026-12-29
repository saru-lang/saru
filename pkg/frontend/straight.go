package frontend

import (
	"fmt"
	"slices"
	"strings"
)

// What follows writes the functions that read a type from the text of JSON, and write it
// there, without a json.Value in between. What they promise speaks of that value, and
// whatever they cannot read gives None, so that decode of json goes by the value and says
// what is wrong. The names are those of derived.go and
//
//	add'       appends a list, a Map, an Option, or a field to a text
//	read'      reads a list, a Map or an Option from it
//	take'      reads a field, which got' says of the part that a value has for it
//	one', more'  say what an element is, and what reads a list with one element more
//	seen'      goes from a part to the field of the value

// writeByTree writes them for a type that has the other functions itself.
func (c *checker) writeByTree(m *module, d *typeDecl, at token, a *asked) {
	w := c.deriverOf(m, d, at, a)
	if w.a.adds != "" && !w.offers(w.a.adds) {
		w.addsByTree()
	}
	if !w.offers(w.a.gets) {
		w.getsByTree()
	}
	w.parse()
}

func (w *deriver) offers(name string) bool {
	f := w.m.fnNamed(w.d.Name + "." + name)
	return f != nil && f.Pos.Made == 0
}

func (w *deriver) ofJSON(name string) string { return w.nameOf(w.a.of.mod, name) }

func (w *deriver) addsByTree() {
	b := &w.methods[inCode]
	w.put(b, 1, "%s %s(self, mut out: bytes):", w.first(inCode), w.a.adds)
	w.put(b, 2, "decreases size(self), 2")
	w.put(b, 2, "value' = self.%s()", w.a.write)
	w.put(b, 2, "%s(mut out, value')", w.ofJSON("appendValue"))
}

func (w *deriver) getsHead(b *strings.Builder) {
	w.put(b, 1, "%s %s(text: bytes, start: int, depth: int) -> Option[%s[%s]]:", w.first(inCode), w.a.gets, w.ofJSON("Read"), w.self)
	w.put(b, 2, "decreases len(text) - start, 1")
}

func (w *deriver) getsByTree() {
	b := &w.methods[inCode]
	w.getsHead(b)
	w.put(b, 2, "return %s[%s](text, start, depth)", w.ofJSON("readTree"), w.self)
}

// isPlainName says that JSON writes a name as it is.
func isPlainName(name string) bool {
	return !strings.ContainsFunc(name, func(c rune) bool { return c < ' ' || c >= 0x7f || c == '"' || c == '\\' })
}

func (w *deriver) straight(vs []kept, records []*form, sound string) {
	plain := !slices.ContainsFunc(vs, func(v kept) bool {
		return slices.ContainsFunc(v.fields, func(f keptField) bool { return !isPlainName(f.said) })
	})
	if w.d.Struct {
		w.parts(vs[0], *records[0])
	}
	if !w.d.Struct || !plain || len(vs[0].fields) > mostStraight {
		w.addsByTree()
		w.getsByTree()
		return
	}
	w.plain(vs[0])
	w.addsFields(vs[0], *records[0])
	w.getsFields(vs[0], *records[0], sound)
}

// names is the list of what the fields are called, plain the lemma that they can be walked over.
func (w *deriver) names() string { return fmt.Sprintf("names%s'0()", w.mark) }

func (w *deriver) plain(v kept) {
	code, names := &w.others[inCode], w.names()
	w.put(code, 0, "lemma plain%s'0():", w.mark)
	w.put(code, 1, "ensure %s(%s) and len(%s) == %d", w.ofJSON("areNames"), names, names, len(v.fields))
	for j, f := range v.fields {
		w.put(code, 1, "ensure %s[%d] == %s", names, j, inQuotes(f.said))
	}
	w.put(code, 1, "pass")
}

// shares says that a field of a shape is read, written and shown to come back by functions
// of the library that are there for every type. Those of a value that may have one of the
// type itself in it would go around, and the type of code that stores less than it promises
// is not the one that they know.
func (w *deriver) shares(f form, s *shape) bool {
	if w.a.gets == "" || w.a.back == "" || w.a.of.mod.fnNamed("fieldOf") == nil || narrow(s) || w.leadsHere(s) {
		return false
	}
	var fits func(s *shape) bool
	fits = func(s *shape) bool {
		switch s.kind {
		case bytesShape:
			return false
		case maybeShape:
			return s.elem.kind != maybeShape && fits(s.elem)
		case listShape, tableShape:
			return fits(s.elem)
		case namedShape, anyShape:
			return w.asks(f, s).of == w.a.of
		}
		return true
	}
	return fits(s)
}

// leadsHere says that a value of a shape may have one of the type at hand in it.
func (w *deriver) leadsHere(s *shape) bool {
	if s == nil {
		return false
	}
	if s.kind == namedShape {
		if s.mod == w.m && s.name == w.d.Name {
			return true
		}
		d, _ := s.mod.typeNamed(s.name)
		is := func(of *module, name string) bool { return of == w.m && name == w.d.Name }
		if s.mod.holds(d, is, map[*typeDecl]bool{}) {
			return true
		}
	}
	return w.leadsHere(s.elem) || slices.ContainsFunc(s.args, w.leadsHere)
}

// reader gives what reads field j of case i from a record of the format.
func (w *deriver) reader(i, j int, f keptField, from string) string {
	if !w.shares(*w.fieldForm(w.a.form, w.d.Struct), f.shape) {
		return fmt.Sprintf("at%s'%d'%d%s(%s)", w.mark, i, j, w.args, from)
	}
	if f.shape.kind == maybeShape {
		return fmt.Sprintf("%s[%s](%s, %s)", w.ofJSON("optionOf"), w.typed(f.shape.elem, inSpec), from, inQuotes(f.said))
	}
	return fmt.Sprintf("%s[%s](%s, %s)", w.ofJSON("fieldOf"), w.typed(f.shape, inSpec), from, inQuotes(f.said))
}

// comesOut shows that the record of some parts gives x for field j.
func (w *deriver) comesOut(b *strings.Builder, depth, i, j int, f keptField, parts, x string) {
	if !w.shares(*w.fieldForm(w.a.form, w.d.Struct), f.shape) {
		w.put(b, depth, "found%s'%d'%d%s(%s, %s)", w.mark, i, j, w.args, parts, x)
		return
	}
	law, T := "fieldComesBack", f.shape
	if T.kind == maybeShape {
		law, T = "optionComesBack", T.elem
	}
	names := fmt.Sprintf("names%s'%d()", w.mark, i)
	w.put(b, depth, "apart%s'%d()", w.mark, i)
	w.put(b, depth, "assert %s[%d] == %s", names, j, inQuotes(f.said))
	w.put(b, depth, "%s[%s](%s, %s, %d, %s)", w.ofJSON(law), w.typed(T, inSpec), names, parts, j, x)
}

// adds writes the statement that appends x of a shape to the text called out.
func (w *deriver) adds(b *strings.Builder, depth int, f form, s *shape, out, x string) {
	switch s.kind {
	case listShape, tableShape, maybeShape:
		w.put(b, depth, "add%s(mut %s, %s)", w.adder(f, s), out, x)
	case wholeShape:
		w.put(b, depth, "number'': int = %s + 0", x)
		w.put(b, depth, "number''.%s(mut %s)", w.a.adds, out)
	default:
		if s.mod != nil && s.mod != w.m {
			w.put(b, depth, "%s(mut %s, %s)", w.ofJSON("appendOf"), out, x)
			return
		}
		w.put(b, depth, "%s.%s(mut %s)", x, w.a.adds, out)
	}
}

func (w *deriver) isText(x string) string { return "string.isText(" + x + ")" }

// adder writes the function that appends a list, a Map or an Option once.
func (w *deriver) adder(f form, s *shape) string {
	n := w.helper(f, s)
	key := "add " + n
	if w.helpers[key] != "" {
		return n
	}
	w.helpers[key] = n
	code := &w.others[inCode]
	F, T := w.form(f), w.typed(s, inSpec)
	var b strings.Builder
	head := func(param string, rank int) {
		text := fmt.Sprintf("%s(to%s(%s))", w.ofJSON("written"), n, param)
		w.put(&b, 0, "fn add%s%s(mut out': bytes, %s: %s):", n, w.params, param, w.typed(s, inCode))
		w.put(&b, 1, "ensure out' == old(out') + %s and %s", text, w.isText(text))
		w.put(&b, 1, "decreases size(%s), %d", param, rank)
	}
	switch s.kind {
	case listShape:
		in := *w.itemsOf(f)
		each := "[" + w.writes(inSpec, in, s.elem, "x'") + " for x' in %s]"
		head("xs'", 2)
		all := w.meant(&b, s, T)
		done := fmt.Sprintf(each, all+"[:i']")
		w.put(&b, 1, "out'.push('[')")
		w.put(&b, 1, "for i' in range(len(xs')):")
		w.put(&b, 2, "invariant out' == old(out') + %s(%s) and %s", w.ofJSON("begun"), done, w.isText(w.ofJSON("begun")+"("+done+")"))
		w.put(&b, 2, "if i' > 0:")
		w.put(&b, 3, "out'.push(',')")
		w.adds(&b, 2, in, s.elem, "out'", "xs'[i']")
		w.put(&b, 2, "proof:")
		w.put(&b, 3, "%s(%s, %s)", w.ofJSON("begunGrows"), done, w.writes(inSpec, in, s.elem, all+"[i']"))
		w.put(&b, 3, "assert %s[:i' + 1] == %s[:i'] + [%s[i']]", all, all, all)
		w.put(&b, 1, "out'.push(']')")
		w.put(&b, 1, "proof:")
		w.put(&b, 2, "%s(%s)", w.ofJSON("arrayIsBegun"), fmt.Sprintf(each, all))
	case tableShape:
		in, M, maps := *w.membersOf(f), w.form(*w.memberOf(f)), w.module(w.c.mods[mapPath])
		each := "[" + M + "(x'.key, " + w.writes(inSpec, in, s.elem, "x'.value") + ") for x' in %s]"
		done := fmt.Sprintf(each, "xs'[:i']")
		head("xs'", 2)
		w.put(&b, 1, "out'.push('{')")
		w.put(&b, 1, "for i', k', y' in xs':")
		w.put(&b, 2, "invariant out' == old(out') + %s(%s) and %s", w.ofJSON("openObject"), done, w.isText(w.ofJSON("openObject")+"("+done+")"))
		w.put(&b, 2, "if i' > 0:")
		w.put(&b, 3, "out'.push(',')")
		w.put(&b, 2, "%s(mut out', k')", w.ofJSON("appendQuoted"))
		w.put(&b, 2, "out'.push(':')")
		w.adds(&b, 2, in, s.elem, "out'", "y'")
		w.put(&b, 2, "proof:")
		w.put(&b, 3, "%s(%s, %s(k', %s))", w.ofJSON("objectGrows"), done, M, w.writes(inSpec, in, s.elem, "y'"))
		w.put(&b, 3, "assert xs'[i'] == %s.Entry(k', y')", maps)
		w.put(&b, 3, "assert xs'[:i' + 1] == xs'[:i'] + [%s.Entry(k', y')]", maps)
		if len(w.d.params) == 0 && w.m.holdsItself(w.d) {
			w.put(&b, 3, "grows%s(xs', i')", n)
		}
		w.put(&b, 1, "out'.push('}')")
		w.put(&b, 1, "proof:")
		w.put(&b, 2, "%s(%s)", w.ofJSON("objectIsOpen"), fmt.Sprintf(each, "xs'"))
	default:
		head("x'", 3)
		w.put(&b, 1, "match x':")
		w.put(&b, 2, "case Some(y'):")
		w.adds(&b, 3, f, s.elem, "out'", "y'")
		w.put(&b, 2, "case None:")
		w.put(&b, 3, "none' = %s.none()", F)
		w.put(&b, 3, "%s(mut out', none')", w.ofJSON("appendValue"))
	}
	code.WriteString(b.String())
	return n
}

// parts writes the function that has the parts of a record.
func (w *deriver) parts(v kept, of form) {
	w.parted = true
	p := *w.partsOf(of)
	var parts []string
	for _, f := range v.fields {
		parts = append(parts, w.partOf(inSpec, p, f, "self'."+f.name))
	}
	code := &w.others[inCode]
	w.put(code, 0, "fn parts%s%s(self': %s) -> List[Option[%s]]:", w.mark, w.params, w.self, w.form(p))
	w.put(code, 1, "return [%s]", strings.Join(parts, ", "))
}

// addsFields writes one call for each field, of a function of the library if it can be one.
func (w *deriver) addsFields(v kept, of form) {
	method := &w.methods[inCode]
	p := *w.partsOf(of)
	names, whole := w.names(), fmt.Sprintf("parts%s%s(self)", w.mark, w.args)
	for j, f := range v.fields {
		if !w.shares(p, f.shape) {
			w.addsOwn(j, f, p)
		}
	}
	w.put(method, 1, "%s %s(self, mut out: bytes):", w.first(inCode), w.a.adds)
	w.put(method, 2, "decreases size(self), 1")
	w.put(method, 2, "proof:")
	w.put(method, 3, "base' = out")
	w.put(method, 3, "names'' = %s", names)
	w.put(method, 3, "parts'' = %s", whole)
	w.put(method, 3, "plain%s'0()", w.mark)
	w.put(method, 2, "%s(mut out, names'', parts'')", w.ofJSON("beginRecord"))
	w.put(method, 2, "mut isMore' = false")
	for j, f := range v.fields {
		switch {
		case !w.shares(p, f.shape):
			w.put(method, 2, "add%s'0'%d%s(mut out, mut isMore', self.%s, base', names'', parts'')", w.mark, j, w.args, f.name)
		case f.shape.kind == maybeShape:
			w.put(method, 2, "%s(mut out, mut isMore', %s, self.%s, base', names'', parts'', %d)", w.ofJSON("appendOption"), inQuotes(f.said), f.name, j)
		default:
			w.put(method, 2, "%s(mut out, mut isMore', %s, self.%s, base', names'', parts'', %d)", w.ofJSON("appendField"), inQuotes(f.said), f.name, j)
		}
	}
	w.put(method, 2, "%s(mut out, isMore', base', names'', parts'')", w.ofJSON("endRecord"))
}

// addsOwn writes the function that appends a field which the library cannot: one that may
// have a value of the type itself in it, or that stores less than it promises.
func (w *deriver) addsOwn(j int, f keptField, p form) {
	var b strings.Builder
	w.put(&b, 0, "fn add%s'0'%d%s(mut out': bytes, mut isMore': bool, x': %s, ghost base': bytes, ghost names': List[string], ghost parts': List[Option[%s]]):", w.mark, j, w.params, w.typed(f.shape, inCode), w.form(p))
	w.put(&b, 1, "require %d < len(names') and names'[%d] == %s", j, j, inQuotes(f.said))
	w.put(&b, 1, "require %s(out', base', names', parts', %d, isMore') and parts'[%d] == %s", w.ofJSON("isBegun"), j, j, w.partOf(inSpec, p, f, "x'"))
	w.put(&b, 1, "ensure %s(out', base', names', parts', %d, isMore')", w.ofJSON("isBegun"), j+1)
	w.put(&b, 1, "decreases size(x'), 4")
	value := func(depth int, s *shape, x string) {
		w.put(&b, depth, "proof:")
		w.put(&b, depth+1, "was' = out'")
		w.put(&b, depth+1, "given' = isMore'")
		w.put(&b, depth, "%s(mut out', isMore', %s)", w.ofJSON("appendName"), inQuotes(f.said))
		w.adds(&b, depth, p, s, "out'", x)
		w.put(&b, depth, "isMore' = true")
		w.put(&b, depth, "proof:")
		w.put(&b, depth+1, "%s(was', base', names', parts', %d, given', %s)", w.ofJSON("recordGrows"), j, w.writes(inSpec, p, s, x))
	}
	if f.shape.kind == maybeShape {
		w.put(&b, 1, "match x':")
		w.put(&b, 2, "case Some(y'):")
		value(3, f.shape.elem, "y'")
		w.put(&b, 2, "case None:")
		w.put(&b, 3, "proof:")
		w.put(&b, 4, "%s(out', base', names', parts', %d, isMore')", w.ofJSON("recordStays"), j)
	} else {
		value(1, f.shape, "x'")
	}
	w.others[inCode].WriteString(b.String())
}

// mostStraight is how many fields a type may have that goes to the text and back without a
// json.Value. What each call takes from the one before it is shown among all that the function
// knows, so a check costs more than one by way of the value from here on.
const mostStraight = 32

// gets writes the statements that read a value of a shape at a place into x' and its end
// into end'.
func (w *deriver) gets(b *strings.Builder, depth int, f form, s *shape, text, place, level string) {
	of := fmt.Sprintf("%s[%s]", w.ofJSON("readOf"), w.typed(s, inSpec))
	switch s.kind {
	case listShape, tableShape, maybeShape:
		of = "read" + w.getter(f, s) + w.args
	case namedShape, anyShape:
		if s.mod != nil && s.mod != w.m {
			break // spec.sa of another module does not say that a type has it
		}
		of = w.typed(s, inCode) + "." + w.a.gets
	}
	w.put(b, depth, "read' = try %s(%s, %s, %s)", of, text, place, level)
	w.put(b, depth, "end' = read'.end")
	if s.most > 0 {
		w.put(b, depth, "if not 0 <= read'.value <= %d:", s.most)
		w.put(b, depth+1, "return None")
	}
	w.put(b, depth, "x' = read'.value")
	w.put(b, depth, "proof:")
	w.put(b, depth+1, "value'' = %s(%s, %s, %s)", w.ofJSON("valueIn"), text, place, level)
	switch s.kind {
	case wholeShape, truthShape, floatShape, stringShape, timeShape, lengthShape:
		law := map[shapeKind]string{wholeShape: "int", truthShape: "bool", floatShape: "float", stringShape: "string", timeShape: "time", lengthShape: "duration"}[s.kind]
		w.put(b, depth+1, "%s(%s, %s, %s, read')", w.ofJSON(law+"IsRead"), text, place, level)
	case listShape, tableShape, maybeShape:
		w.put(b, depth+1, "assert of%s%s(value'') == Ok(read'.value)", w.helper(f, s), w.args)
	default:
		w.put(b, depth+1, "assert %s.%s(value'') == Ok(read'.value)", w.typed(s, inSpec), w.asks(f, s).read)
	}
}

// gives says that v of a form stands for x of a shape.
func (w *deriver) gives(f form, s *shape, v, x string) string {
	switch s.kind {
	case wholeShape, truthShape, floatShape, stringShape, timeShape, lengthShape:
		out := fmt.Sprintf("%s.to%s() == Some(%s)", v, f.kind(s), x)
		if s.most > 0 {
			out += fmt.Sprintf(" and 0 <= %s <= %d", x, s.most)
		}
		return out
	case listShape, tableShape, maybeShape:
		return fmt.Sprintf("of%s%s(%s) == Ok(%s)", w.helper(f, s), w.args, v, x)
	}
	return fmt.Sprintf("%s.%s(%s) == Ok(%s)", w.typed(s, inSpec), w.asks(f, s).read, v, x)
}

// one writes what a form stands for at one place, as reads has it.
func (w *deriver) one(b *strings.Builder, name string, f form, s *shape) {
	var body strings.Builder // reads may write helpers in between
	w.reads(&body, inSpec, 1, f, s, "v'", "x'", "")
	w.put(b, 0, "fn %s%s(v': %s) -> Result[%s, %s.Mismatch]:", name, w.params, w.form(f), w.typed(s, inSpec), w.enc())
	b.WriteString(body.String())
	w.put(b, 1, "return Ok(x')")
}

// getter writes the function that reads a list, a Map or an Option once.
func (w *deriver) getter(f form, s *shape) string {
	n := w.helper(f, s)
	key := "read " + n
	if w.helpers[key] != "" {
		return n
	}
	w.helpers[key] = n
	code := &w.others[inCode]
	T := [2]string{w.typed(s, inSpec), w.typed(s, inCode)}
	var b strings.Builder
	w.put(&b, 0, "fn read%s%s(text': bytes, start': int, depth': int) -> Option[%s[%s]]:", n, w.params, w.ofJSON("Read"), T[inCode])
	w.put(&b, 1, "require 0 <= start' <= len(text')")
	w.put(&b, 1, "ensure result is None or %s(text', start', depth', result.value.end)", w.ofJSON("hasValue"))
	w.put(&b, 1, "ensure result is None or of%s%s(%s(text', start', depth')) == Ok(result.value.value)", n, w.args, w.ofJSON("valueIn"))
	w.put(&b, 1, "decreases len(text') - start', %d", map[bool]int{true: 3, false: 2}[s.kind == maybeShape])
	enc := w.enc()
	switch s.kind {
	case listShape:
		in := *w.itemsOf(f)
		P := w.form(in)
		w.one(code, "one"+n, in, s.elem)
		w.put(code, 0, "lemma more%s%s(items': List[%s], v': %s, x': %s, i': int, done': %s, out': %s):", n, w.params, P, P, w.typed(s.elem, inSpec), T[inSpec], T[inSpec])
		w.put(code, 1, "require 0 <= i' <= len(items') and from%s%s(items', i', done') == Ok(out')", n, w.args)
		w.put(code, 1, "require one%s%s(v') == Ok(x')", n, w.args)
		w.put(code, 1, "ensure from%s%s(items' + [v'], i', done') == Ok(out' + [x'])", n, w.args)
		w.put(code, 1, "decreases len(items') - i'")
		w.put(code, 1, "if i' < len(items'):")
		w.put(code, 2, "assert (items' + [v'])[i'] == items'[i']")
		w.put(code, 2, "assert one%s%s(items'[i']) is Ok", n, w.args)
		w.put(code, 2, "y' = one%s%s(items'[i']).value", n, w.args)
		w.put(code, 2, "more%s%s(items', v', x', i' + 1, done' + [y'], out')", n, w.args)
		w.put(code, 1, "else:")
		w.put(code, 2, "assert (items' + [v'])[i'] == v'")
		w.put(code, 2, "assert from%s%s(items' + [v'], i' + 1, done' + [x']) == Ok(done' + [x'])", n, w.args)
		w.put(&b, 1, "mut items' = try %s.open(text', start', depth')", w.ofJSON("Items"))
		w.put(&b, 1, "mut out': %s = []", T[inCode])
		w.put(&b, 1, "while not items'.isDone():")
		w.put(&b, 2, "invariant items'.isOf(text', start', depth') and start' < items'.at <= len(text')")
		w.put(&b, 2, "invariant from%s%s(items'.items, 0, []) == Ok(out')", n, w.args)
		w.put(&b, 2, "decreases len(text') - items'.at")
		w.put(&b, 2, "proof:")
		w.put(&b, 3, "before' = items'.items")
		w.put(&b, 3, "done' = out'")
		w.put(&b, 3, "given' = %s(text', items'.at, depth' - 1)", w.ofJSON("valueIn"))
		w.gets(&b, 2, in, s.elem, "text'", "items'.next()", "depth' - 1")
		w.put(&b, 2, "isTaken' = items'.hasTaken(text', end')")
		w.put(&b, 2, "if not isTaken':")
		w.put(&b, 3, "return None")
		w.put(&b, 2, "proof:")
		w.put(&b, 3, "assert one%s%s(given') == Ok(x')", n, w.args)
		w.put(&b, 3, "more%s%s(before', given', x', 0, done'[:0], done')", n, w.args)
		w.put(&b, 2, "out'.push(x')")
		w.put(&b, 1, "whole' = items'.close()")
		w.put(&b, 1, "return Some(%s(out', whole'))", w.ofJSON("Read"))
	case tableShape:
		in, M, maps := *w.membersOf(f), w.form(*w.memberOf(f)), w.module(w.c.mods[mapPath])
		w.one(code, "one"+n, in, s.elem)
		w.put(code, 0, "lemma more%s%s(items': List[%s], v': %s, i': int, done': %s, out': %s):", n, w.params, M, M, T[inSpec], T[inSpec])
		w.put(code, 1, "require 0 <= i' <= len(items') and from%s%s(items', i', done') == Ok(out')", n, w.args)
		w.put(code, 1, "require one%s%s(v'.value) is Ok and not v'.name in out'", n, w.args)
		w.put(code, 1, "ensure from%s%s(items' + [v'], i', done') == Ok(out' + [%s.Entry(v'.name, one%s%s(v'.value).value)])", n, w.args, maps, n, w.args)
		w.put(code, 1, "decreases len(items') - i'")
		w.put(code, 1, "if i' < len(items'):")
		w.put(code, 2, "assert (items' + [v'])[i'] == items'[i']")
		w.put(code, 2, "assert not items'[i'].name in done'")
		w.put(code, 2, "assert one%s%s(items'[i'].value) is Ok", n, w.args)
		w.put(code, 2, "y' = one%s%s(items'[i'].value).value", n, w.args)
		w.put(code, 2, "more%s%s(items', v', i' + 1, done' + [%s.Entry(items'[i'].name, y')], out')", n, w.args, maps)
		w.put(code, 1, "else:")
		w.put(code, 2, "assert (items' + [v'])[i'] == v'")
		w.put(code, 2, "next' = done' + [%s.Entry(v'.name, one%s%s(v'.value).value)]", maps, n, w.args)
		w.put(code, 2, "assert from%s%s(items' + [v'], i' + 1, next') == Ok(next')", n, w.args)
		w.put(&b, 1, "mut items' = try %s.open(text', start', depth')", w.ofJSON("Pairs"))
		w.put(&b, 1, "mut out': %s = Map.new()", T[inCode])
		w.put(&b, 1, "while not items'.isDone():")
		w.put(&b, 2, "invariant items'.isOf(text', start', depth') and start' < items'.at <= len(text')")
		w.put(&b, 2, "invariant from%s%s(items'.members, 0, []) == Ok(out')", n, w.args)
		w.put(&b, 2, "decreases len(text') - items'.at")
		w.put(&b, 2, "name' = try items'.name(text')")
		w.put(&b, 2, "if name' in out':")
		w.put(&b, 3, "return None")
		w.put(&b, 2, "proof:")
		w.put(&b, 3, "before' = items'.members")
		w.put(&b, 3, "done' = out'")
		w.put(&b, 3, "given' = %s(text', items'.place, depth' - 1)", w.ofJSON("valueIn"))
		w.gets(&b, 2, in, s.elem, "text'", "items'.next()", "depth' - 1")
		w.put(&b, 2, "isTaken' = items'.hasTaken(text', end')")
		w.put(&b, 2, "if not isTaken':")
		w.put(&b, 3, "return None")
		w.put(&b, 2, "proof:")
		w.put(&b, 3, "assert one%s%s(given') == Ok(x')", n, w.args)
		w.put(&b, 3, "more%s%s(before', %s(name', given'), 0, done'[:0], done')", n, w.args, M)
		w.put(&b, 2, "out'.add(name', x')")
		w.put(&b, 1, "whole' = items'.close()")
		w.put(&b, 1, "return Some(%s(out', whole'))", w.ofJSON("Read"))
	default:
		w.put(&b, 1, "match %s(text', start'):", w.ofJSON("isNull"))
		w.put(&b, 2, "case Some(none'):")
		w.put(&b, 3, "proof:")
		w.put(&b, 4, "%s(text', start', depth')", w.ofJSON("nullIsRead"))
		w.put(&b, 3, "return Some(%s(None, none'))", w.ofJSON("Read"))
		w.put(&b, 2, "case None: pass")
		w.gets(&b, 1, f, s.elem, "text'", "start'", "depth'")
		w.put(&b, 1, "proof:")
		w.put(&b, 2, "%s(text', start', depth', end')", w.ofJSON("othersAreNotNull"))
		w.put(&b, 1, "return Some(%s(Some(x'), end'))", w.ofJSON("Read"))
	}
	_ = enc
	code.WriteString(b.String())
	return n
}

// getsFields writes one call for each field, of a function of the library if it can be one.
func (w *deriver) getsFields(v kept, of form, sound string) {
	code, method := &w.others[inCode], &w.methods[inCode]
	p, names := *w.partsOf(of), w.names()
	params := []string{"text': bytes", "start': int", "depth': int"}
	for j, f := range v.fields {
		params = append(params, f.local()+"': "+w.typed(f.shape, inSpec))
		if !w.shares(p, f.shape) {
			w.getsOwn(j, f, p)
		}
	}
	made := func(x func(keptField) string) string {
		if len(v.fields) == 0 {
			return v.name
		}
		return w.call(v.name, v, x)
	}
	inner := func(f keptField) string { return f.local() + "'" }
	value := w.ofJSON("valueIn") + "(text', start', depth')"
	w.put(code, 0, "lemma whole%s'0%s(%s):", w.mark, w.params, strings.Join(params, ", "))
	w.put(code, 1, "require 0 <= start' <= len(text') and %s.isRecord() and %s(%s, %s)", value, w.ofJSON("areOnce"), value, names)
	given := []string{value}
	for j, f := range v.fields {
		w.put(code, 1, "require %s", w.isRead(j, f, p, "text', start', depth'", inner(f)))
		given = append(given, inner(f))
	}
	if sound != "" {
		w.put(code, 1, "require %s", w.call(sound, v, inner))
	}
	w.put(code, 1, "ensure %s.%s(%s) == Ok(%s)", w.self, w.a.read, value, made(inner))
	w.put(code, 1, "plain%s'0()", w.mark)
	for j, f := range v.fields {
		switch {
		case !w.shares(p, f.shape):
			w.put(code, 1, "seen%s'0'%d%s(text', start', depth', %s)", w.mark, j, w.args, inner(f))
		case f.shape.kind == maybeShape:
			w.put(code, 1, "%s[%s](text', start', depth', %s, %d, %s)", w.ofJSON("optionIsRead"), w.typed(f.shape.elem, inSpec), names, j, inner(f))
		default:
			w.put(code, 1, "%s[%s](text', start', depth', %s, %d, %s)", w.ofJSON("fieldIsRead"), w.typed(f.shape, inSpec), names, j, inner(f))
		}
	}
	w.put(code, 1, "together%s%s(%s)", w.mark, w.args, strings.Join(given, ", "))

	w.getsHead(method)
	w.put(method, 2, "proof:")
	w.put(method, 3, "plain%s'0()", w.mark)
	w.put(method, 2, "names'' = %s", names)
	w.put(method, 2, "mut w'' = try %s.open(text, start, depth, names'')", w.ofJSON("Walk"))
	for j, f := range v.fields {
		switch {
		case !w.shares(p, f.shape):
			w.put(method, 2, "%s = try take%s'0'%d%s(mut w'', text, names'', start, depth)", f.local(), w.mark, j, w.args)
		case f.shape.kind == maybeShape:
			w.put(method, 2, "%s = try %s[%s](mut w'', text, names'', %d, start, depth)", f.local(), w.ofJSON("optional"), w.typed(f.shape.elem, inCode), j)
		default:
			w.put(method, 2, "%s = try %s[%s](mut w'', text, names'', %d, start, depth)", f.local(), w.ofJSON("needed"), w.typed(f.shape, inCode), j)
		}
	}
	if sound != "" {
		is := sound
		if w.narrowed(v) {
			is = "is" + sound
		}
		w.put(method, 2, "if not %s:", w.call(is, v, keptField.local))
		w.put(method, 3, "return None")
	}
	w.put(method, 2, "end'' = try w''.finish(text, names'', start, depth)")
	w.put(method, 2, "proof:")
	w.put(method, 3, "whole%s'0%s(%s)", w.mark, w.args, strings.Join(append([]string{"text", "start", "depth"}, w.locals(v)...), ", "))
	whole := made(keptField.local)
	if sound != "" {
		w.makes(v, sound, made(func(f keptField) string { return f.local() }))
		whole = fmt.Sprintf("made%s'0%s(%s)", w.mark, w.args, strings.Join(w.locals(v), ", "))
	}
	w.put(method, 2, "return Some(%s(%s, end''))", w.ofJSON("Read"), whole)
}

// isRead says that x is what a text has for a field, if the record in it can be read.
func (w *deriver) isRead(j int, f keptField, p form, from, x string) string {
	at := from + ", " + inQuotes(f.said) + ", " + x
	switch {
	case !w.shares(p, f.shape):
		return fmt.Sprintf("is%s'0'%d%s(%s, %s)", w.mark, j, w.args, from, x)
	case f.shape.kind == maybeShape:
		return fmt.Sprintf("%s[%s](%s)", w.ofJSON("isOption"), w.typed(f.shape.elem, inSpec), at)
	}
	return fmt.Sprintf("%s[%s](%s)", w.ofJSON("isField"), w.typed(f.shape, inSpec), at)
}

// getsOwn writes for a field which the library cannot read what does so.
func (w *deriver) getsOwn(j int, f keptField, p form) {
	s, at := f.shape, fmt.Sprintf("%s'0'%d", w.mark, j)
	T, value := w.typed(s, inSpec), w.ofJSON("valueIn")+"(text', start', depth')"
	part := value + ".part(" + inQuotes(f.said) + ")"
	var b strings.Builder // gets may write helpers in between
	w.put(&b, 0, "fn is%s%s(text': bytes, start': int, depth': int, x': %s) -> bool:", at, w.params, T)
	w.put(&b, 1, "require 0 <= start' <= len(text')")
	w.put(&b, 1, "return not %s.isRecord() or %s is Err or %s == Ok(x')", value, part, w.reader(0, j, f, value))
	w.put(&b, 0, "lemma seen%s%s(text': bytes, start': int, depth': int, x': %s):", at, w.params, T)
	w.put(&b, 1, "require 0 <= start' <= len(text') and is%s%s(text', start', depth', x')", at, w.args)
	w.put(&b, 1, "require %s.isRecord() and %s(%s, %s)", value, w.ofJSON("areOnce"), value, w.names())
	w.put(&b, 1, "ensure %s == Ok(x')", w.reader(0, j, f, value))
	w.put(&b, 1, "%s(text', start', depth', %s, %d)", w.ofJSON("isThereOnce"), w.names(), j)
	w.put(&b, 0, "lemma stands%s%s(text': bytes, start': int, depth': int, part': Option[%s], x': %s):", at, w.params, w.form(p), T)
	w.put(&b, 1, "require 0 <= start' <= len(text') and got%s%s(part') == Ok(x')", at, w.args)
	w.put(&b, 1, "require %s(text', start', depth', %s, part')", w.ofJSON("isFirst"), inQuotes(f.said))
	w.put(&b, 1, "ensure is%s%s(text', start', depth', x')", at, w.args)
	w.put(&b, 1, "%s(text', start', depth', %s, part')", w.ofJSON("firstIsRead"), inQuotes(f.said))
	inner := s
	if s.kind == maybeShape {
		inner = s.elem
	}
	w.put(&b, 0, "lemma gives%s%s(v': %s, x': %s):", at, w.params, w.form(p), w.typed(inner, inSpec))
	w.put(&b, 1, "require %s", w.gives(p, inner, "v'", "x'"))
	if s.kind == maybeShape {
		w.put(&b, 1, "require not v'.isNone()")
		w.put(&b, 1, "ensure got%s%s(Some(v')) == Ok(Some(x'))", at, w.args)
	} else {
		w.put(&b, 1, "ensure got%s%s(Some(v')) == Ok(x')", at, w.args)
	}
	w.put(&b, 1, "pass")
	w.put(&b, 0, "fn take%s%s(mut w': %s, text': bytes, names': List[string], ghost start': int, depth': int) -> Option[%s]:", at, w.params, w.ofJSON("Walk"), w.typed(s, inCode))
	w.put(&b, 1, "require w'.isAt(text', start', depth', names', %d) and %d < len(names') and names'[%d] == %s", j, j, j, inQuotes(f.said))
	w.put(&b, 1, "ensure result is None or w'.isAt(text', start', depth', names', %d)", j+1)
	w.put(&b, 1, "ensure result is None or is%s%s(text', start', depth', result.value)", at, w.args)
	w.put(&b, 1, "decreases len(text') - start', 0")
	w.put(&b, 1, "place' = try w'.seek(text', names', %d, start', depth')", j)
	w.put(&b, 1, "if place' < 0:")
	first := func(depth int, part, x string) {
		w.put(&b, depth, "proof:")
		w.put(&b, depth+1, "stands%s%s(text', start', depth', %s, %s)", at, w.args, part, x)
	}
	if s.kind == maybeShape {
		first(2, "None", "None")
		w.put(&b, 2, "return Some(None)")
		w.put(&b, 1, "match %s(text', place'):", w.ofJSON("isNull"))
		w.put(&b, 2, "case Some(none'):")
		w.put(&b, 3, "proof:")
		w.put(&b, 4, "given' = %s(text', place', depth' - 1)", w.ofJSON("valueIn"))
		w.put(&b, 4, "%s(text', place', depth' - 1)", w.ofJSON("nullIsRead"))
		w.put(&b, 3, "isTaken' = w'.hasTaken(text', none', names', %d, start', depth', place')", j)
		w.put(&b, 3, "if not isTaken':")
		w.put(&b, 4, "return None")
		first(3, "Some(given')", "None")
		w.put(&b, 3, "return Some(None)")
		w.put(&b, 2, "case None: pass")
	} else {
		w.put(&b, 2, "return None")
	}
	w.gets(&b, 1, p, inner, "text'", "place'", "depth' - 1")
	if s.kind == maybeShape {
		w.put(&b, 1, "proof:")
		w.put(&b, 2, "%s(text', place', depth' - 1, end')", w.ofJSON("othersAreNotNull"))
		w.put(&b, 2, "assert not value''.isNone()")
	} else {
		w.put(&b, 1, "proof:")
	}
	w.put(&b, 2, "gives%s%s(value'', x')", at, w.args)
	w.put(&b, 1, "isTaken' = w'.hasTaken(text', end', names', %d, start', depth', place')", j)
	w.put(&b, 1, "if not isTaken':")
	w.put(&b, 2, "return None")
	if s.kind == maybeShape {
		first(1, "Some(value'')", "Some(x')")
		w.put(&b, 1, "return Some(Some(x'))")
	} else {
		first(1, "Some(value'')", "x'")
		w.put(&b, 1, "return Some(x')")
	}
	w.others[inCode].WriteString(b.String())
}

// makes writes the function that puts a value with an invariant together, where the proof
// that it holds knows nothing of the text.
func (w *deriver) makes(v kept, sound, value string) {
	var params []string
	for _, f := range v.fields {
		move := "move "
		switch f.shape.kind {
		case wholeShape, truthShape, floatShape, timeShape, lengthShape:
			move = ""
		}
		params = append(params, move+f.local()+": "+w.typed(f.shape, inCode))
	}
	if w.narrowed(v) {
		sound = "is" + sound
	}
	code := &w.others[inCode]
	w.put(code, 0, "fn made%s'0%s(%s) -> %s:", w.mark, w.params, strings.Join(params, ", "), w.self)
	w.put(code, 1, "require %s", w.call(sound, v, keptField.local))
	w.put(code, 1, "ensure result == %s", value)
	w.put(code, 1, "return %s", value)
}
