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
	if !w.d.Struct || !plain {
		w.addsByTree()
		w.getsByTree()
		return
	}
	w.addsFields(vs[0], *records[0])
	if len(vs[0].fields) > mostTaken {
		w.getsByTree()
		return
	}
	w.getsFields(vs[0], *records[0], sound)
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

func (w *deriver) addsFields(v kept, of form) {
	code, method := &w.others[inCode], &w.methods[inCode]
	p := *w.partsOf(of)
	names := fmt.Sprintf("names%s'0()", w.mark)
	whole := fmt.Sprintf("parts%s%s(self)", w.mark, w.args)
	var parts []string
	for j, f := range v.fields {
		part := w.partOf(inSpec, p, f, "x'")
		text := fmt.Sprintf("%s(old(isMore'), %s, %s)", w.ofJSON("fieldText"), inQuotes(f.said), part)
		parts = append(parts, w.partOf(inSpec, p, f, "self."+f.name))
		var b strings.Builder
		w.put(&b, 0, "fn add%s'0'%d%s(mut out': bytes, mut isMore': bool, x': %s):", w.mark, j, w.params, w.typed(f.shape, inCode))
		w.put(&b, 1, "ensure out' == old(out') + %s and %s", text, w.isText(text))
		w.put(&b, 1, "ensure isMore' == (old(isMore') or %s is Some)", part)
		w.put(&b, 1, "decreases size(x'), 4")
		value := func(depth int, s *shape, x string) {
			head := func(more string) string { return inQuotes(more + "\"" + f.said + "\":") }
			w.put(&b, depth, "if isMore':")
			w.put(&b, depth+1, "out'.append(%s)", head(","))
			w.put(&b, depth, "else:")
			w.put(&b, depth+1, "out'.append(%s)", head(""))
			w.adds(&b, depth, p, s, "out'", x)
			w.put(&b, depth, "proof:")
			w.put(&b, depth+1, "assert all(%s(c') for c' in %s)", w.ofJSON("isPlain"), inQuotes(f.said))
			w.put(&b, depth+1, "string.asciiIsText(%s)", inQuotes(f.said))
			w.put(&b, depth+1, "%s(isMore', %s, %s)", w.ofJSON("fieldIsText"), inQuotes(f.said), w.writes(inSpec, p, s, x))
			w.put(&b, depth, "isMore' = true")
		}
		if f.shape.kind == maybeShape {
			w.put(&b, 1, "match x':")
			w.put(&b, 2, "case Some(y'):")
			value(3, f.shape.elem, "y'")
			w.put(&b, 2, "case None: pass")
		} else {
			value(1, f.shape, "x'")
		}
		code.WriteString(b.String())
	}
	for j := range parts {
		parts[j] = strings.ReplaceAll(parts[j], "self.", "self'.")
	}
	own := strings.ReplaceAll(whole, "(self)", "(self')")
	fields := func(n int) string { return fmt.Sprintf("%s(%s, %s, %d)", w.ofJSON("fieldsText"), names, own, n) }
	w.put(code, 0, "fn parts%s%s(self': %s) -> List[Option[%s]]:", w.mark, w.params, w.self, w.form(p))
	w.put(code, 1, "return [%s]", strings.Join(parts, ", "))
	var calls strings.Builder
	for from := 0; from < len(v.fields); from += together {
		to := min(from+together, len(v.fields))
		stands := func(word string, n int) {
			w.put(code, 1, "%s out' == base' + \"{\" + %s and isMore' == (%s != \"\")", word, fields(n), fields(n))
			w.put(code, 1, "%s %s", word, w.isText("\"{\" + "+fields(n)))
		}
		w.put(code, 0, "fn adds%s'%d%s(mut out': bytes, mut isMore': bool, self': %s, ghost base': bytes):", w.mark, from, w.params, w.self)
		stands("require", from)
		stands("ensure", to)
		w.put(code, 1, "decreases size(self'), 0")
		for j := from; j < to; j++ {
			f := v.fields[j]
			w.put(code, 1, "proof:")
			w.put(code, 2, "before'%d = out'", j)
			w.put(code, 1, "add%s'0'%d%s(mut out', mut isMore', self'.%s)", w.mark, j, w.args, f.name)
			w.put(code, 1, "proof:")
			w.put(code, 2, "assert %s[%d] == %s and %s[%d] == %s", names, j, inQuotes(f.said), own, j, parts[j])
			more := fmt.Sprintf("%s(%s != \"\", %s[%d], %s[%d])", w.ofJSON("fieldText"), fields(j), names, j, own, j)
			w.put(code, 2, "assert %s and out' == before'%d + %s", w.isText(more), j, more)
			w.put(code, 2, "%s(%s, %s, %d)", w.ofJSON("fieldGrows"), names, own, j)
			w.put(code, 1, "assert out' == base' + \"{\" + %s and isMore' == (%s != \"\")", fields(j+1), fields(j+1))
			w.put(code, 1, "assert %s", w.isText("\"{\" + "+fields(j+1)))
		}
		w.put(&calls, 2, "adds%s'%d%s(mut out, mut isMore', self, base')", w.mark, from, w.args)
	}
	fields = func(n int) string { return fmt.Sprintf("%s(%s, %s, %d)", w.ofJSON("fieldsText"), names, whole, n) }
	w.put(method, 1, "%s %s(self, mut out: bytes):", w.first(inCode), w.a.adds)
	w.put(method, 2, "decreases size(self), 1")
	w.put(method, 2, "proof:")
	w.put(method, 3, "base' = out")
	w.put(method, 3, "string.asciiIsText(\"{\")")
	w.put(method, 3, "assert \"{\" + %s == \"{\"", fields(0))
	w.put(method, 2, "out.push('{')")
	if len(v.fields) > 0 {
		w.put(method, 2, "mut isMore' = false")
	}
	method.WriteString(calls.String())
	w.put(method, 2, "out.push('}')")
	w.put(method, 2, "proof:")
	w.put(method, 3, "assert len(%s) == %d and len(%s) == %d", names, len(v.fields), whole, len(v.fields))
	w.put(method, 3, "%s(%s, %s)", w.ofJSON("recordIsFields"), names, whole)
	w.put(method, 3, "assert self.%s() == %s.fromRecord(%s, %s)", w.a.write, w.form(of), names, whole)
	w.put(method, 3, "assert %s(self.%s()) == \"{\" + %s + \"}\"", w.ofJSON("written"), w.a.write, fields(len(v.fields)))
}

// mostTaken is how many fields a type may have to be read straight from the text. The function
// that puts them together has to know of all of them, and the proofs of one with more need
// more than one check can spend.
const mostTaken = 32

// together is how many fields one function appends, so that its proofs know of few others.
const together = 8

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

func (w *deriver) getsFields(v kept, of form, sound string) {
	code, method := &w.others[inCode], &w.methods[inCode]
	p := *w.partsOf(of)
	P, names := w.form(p), fmt.Sprintf("names%s'0()", w.mark)
	for j, f := range v.fields {
		s, step := f.shape, w.field(f.said)
		got := fmt.Sprintf("got%s'0'%d", w.mark, j)
		var spec, b strings.Builder // reads and gets may write helpers in between
		w.put(&spec, 0, "fn %s%s(p': Option[%s]) -> Result[%s, %s.Mismatch]:", got, w.params, P, w.typed(s, inSpec), w.enc())
		w.put(&b, 0, "fn take%s'0'%d%s(mut w': %s, text': bytes, names': List[string]) -> Option[%s]:", w.mark, j, w.params, w.ofJSON("Walk"), w.typed(s, inCode))
		w.put(&b, 1, "require text' == w'.text and names' == w'.names and names' == %s and len(w'.parts) == %d", names, j)
		w.put(&b, 1, "ensure w'.isOf(text', old(w').start, old(w').depth, names')")
		w.put(&b, 1, "ensure result is None or len(w'.parts) == %d and w'.parts == old(w').parts + [w'.parts[%d]]", j+1, j)
		w.put(&b, 1, "ensure result is None or %s%s(w'.parts[%d]) == Ok(result.value)", got, w.args, j)
		w.put(&b, 1, "decreases len(text') - w'.start, 0")
		w.put(&b, 1, "isThere' = try w'.seek(text', names', %d)", j)
		w.put(&b, 1, "if not isThere':")
		if s.kind == maybeShape {
			w.put(&b, 2, "return Some(None)")
			w.put(&b, 1, "match %s(text', w'.next()):", w.ofJSON("isNull"))
			w.put(&b, 2, "case Some(none'):")
			w.put(&b, 3, "proof:")
			w.put(&b, 4, "%s(text', w'.next(), w'.level())", w.ofJSON("nullIsRead"))
			w.put(&b, 4, "assert %s%s(Some(%s(text', w'.next(), w'.level()))) == Ok(None)", got, w.args, w.ofJSON("valueIn"))
			w.put(&b, 3, "isTaken' = w'.hasTaken(text', none')")
			w.put(&b, 3, "return Some(None) if isTaken' else None")
			w.put(&b, 2, "case None: pass")
			w.gets(&b, 1, p, s.elem, "text'", "w'.next()", "w'.level()")
			w.put(&b, 1, "proof:")
			w.put(&b, 2, "%s(text', w'.next(), w'.level(), end')", w.ofJSON("othersAreNotNull"))
			w.put(&b, 2, "assert %s%s(Some(value'')) == Ok(Some(x'))", got, w.args)
			w.put(&spec, 1, "w' = try p' else Ok(None)")
			w.put(&spec, 1, "if w'.isNone():")
			w.put(&spec, 2, "return Ok(None)")
			w.reads(&spec, inSpec, 1, p, s.elem, "w'", "x'", step)
			w.put(&spec, 1, "return Ok(Some(x'))")
		} else {
			w.put(&b, 2, "return None")
			w.gets(&b, 1, p, s, "text'", "w'.next()", "w'.level()")
			w.put(&b, 1, "assert %s%s(Some(value'')) == Ok(x')", got, w.args)
			w.put(&spec, 1, "w' = try p' else %s", w.fail(step, w.enc()+".Missing"))
			w.reads(&spec, inSpec, 1, p, s, "w'", "x'", step)
			w.put(&spec, 1, "return Ok(x')")
		}
		w.put(&b, 1, "isTaken' = w'.hasTaken(text', end')")
		w.put(&b, 1, "if not isTaken':")
		w.put(&b, 2, "return None")
		if s.kind == maybeShape {
			w.put(&b, 1, "return Some(Some(x'))")
		} else {
			w.put(&b, 1, "return Some(x')")
		}
		w.put(&spec, 0, "lemma seen%s'0'%d%s(v': %s, p': Option[%s], x': %s):", w.mark, j, w.params, w.form(of), P, w.typed(s, inSpec))
		w.put(&spec, 1, "require v'.part(%s) == Ok(p') and %s%s(p') == Ok(x')", inQuotes(f.said), got, w.args)
		w.put(&spec, 1, "ensure at%s'0'%d%s(v') == Ok(x')", w.mark, j, w.args)
		w.put(&spec, 1, "pass")
		code.WriteString(spec.String())
		code.WriteString(b.String())
	}
	w.put(code, 0, "lemma plain%s'0():", w.mark)
	w.put(code, 1, "ensure %s(%s) and len(%s) == %d", w.ofJSON("areNames"), names, names, len(v.fields))
	w.put(code, 1, "pass")

	made := func(x func(keptField) string) string {
		if len(v.fields) == 0 {
			return v.name
		}
		return w.call(v.name, v, x)
	}
	// What the parts say of the value is shown without all that the reader knows.
	params, given := []string{"v': " + w.form(of), "parts': List[Option[" + P + "]]"}, []string{"v'"}
	var held []string
	for j := range v.fields {
		held = append(held, fmt.Sprintf("p'%d", j))
		params = append(params, held[j]+": Option["+P+"]")
	}
	for _, f := range v.fields {
		params, given = append(params, f.local()+"': "+w.typed(f.shape, inSpec)), append(given, f.local()+"'")
	}
	list := "[" + strings.Join(held, ", ") + "]"
	var listed []string
	for from := 0; from < len(held); from += together {
		name := fmt.Sprintf("listed%s'%d", w.mark, from)
		listed = append(listed, name)
		w.put(code, 0, "lemma %s%s(%s):", name, w.params, strings.Join(params[1:2+len(held)], ", "))
		w.put(code, 1, "require parts' == %s", list)
		for j := from; j < min(from+together, len(held)); j++ {
			w.put(code, 1, "ensure parts'[%d] == %s", j, held[j])
		}
		w.put(code, 1, "pass")
	}
	w.put(code, 0, "lemma whole%s'0%s(%s):", w.mark, w.params, strings.Join(params, ", "))
	w.put(code, 1, "require v'.isRecord()")
	w.put(code, 1, "require parts' == %s and all(v'.part(%s[k']) == Ok(parts'[k']) for k' in range(%d))", list, names, len(v.fields))
	for j, x := range given[1:] {
		w.put(code, 1, "require got%s'0'%d%s(p'%d) == Ok(%s)", w.mark, j, w.args, j, x)
	}
	if sound != "" {
		w.put(code, 1, "require %s(%s)", sound, strings.Join(given[1:], ", "))
	}
	w.put(code, 1, "ensure %s.%s(v') == Ok(%s)", w.self, w.a.read, made(func(f keptField) string { return f.local() + "'" }))
	for _, name := range listed {
		w.put(code, 1, "%s%s(%s)", name, w.args, strings.Join(append([]string{"parts'"}, held...), ", "))
	}
	for j, f := range v.fields {
		w.put(code, 1, "assert v'.part(%s[%d]) == Ok(parts'[%d])", names, j, j)
		w.put(code, 1, "assert %s[%d] == %s", names, j, inQuotes(f.said))
		w.put(code, 1, "seen%s'0'%d%s(v', p'%d, %s)", w.mark, j, w.args, j, given[j+1])
	}
	w.put(code, 1, "together%s%s(%s)", w.mark, w.args, strings.Join(given, ", "))

	w.getsHead(method)
	w.put(method, 2, "proof:")
	w.put(method, 3, "plain%s'0()", w.mark)
	w.put(method, 2, "names'' = %s", names)
	w.put(method, 2, "mut w'' = try %s.open(text, start, depth, names'')", w.ofJSON("Walk"))
	var parts []string
	for j, f := range v.fields {
		w.put(method, 2, "%s = try take%s'0'%d%s(mut w'', text, names'')", f.local(), w.mark, j, w.args)
		parts = append(parts, fmt.Sprintf("p''%d", j))
		w.put(method, 2, "proof:")
		w.put(method, 3, "p''%d = w''.parts[%d]", j, j)
		w.put(method, 2, "assert w''.parts == [%s]", strings.Join(parts, ", "))
		w.put(method, 2, "assert w''.isOf(text, start, depth, names'')")
	}
	if sound != "" {
		is := sound
		if w.narrowed(v) {
			is = "is" + sound
		}
		w.put(method, 2, "if not %s:", w.call(is, v, keptField.local))
		w.put(method, 3, "return None")
	}
	w.put(code, 0, "fn end%s'0(w': %s, text': bytes, names': List[string], ghost start': int, ghost depth': int) -> Option[int]:", w.mark, w.ofJSON("Walk"))
	w.put(code, 1, "require w'.isOf(text', start', depth', names') and names' == %s and len(w'.parts) == %d", names, len(v.fields))
	w.put(code, 1, "require 0 <= start' <= len(text')")
	w.put(code, 1, "ensure result is None or %s(text', start', depth', result.value)", w.ofJSON("hasValue"))
	w.put(code, 1, "ensure result is None or %s(text', start', depth').isRecord()", w.ofJSON("valueIn"))
	w.put(code, 1, "ensure result is None or all(%s(text', start', depth').part(%s[k']) == Ok(w'.parts[k']) for k' in range(%d))", w.ofJSON("valueIn"), names, len(v.fields))
	w.put(code, 1, "proof:")
	w.put(code, 2, "plain%s'0()", w.mark)
	w.put(code, 1, "return w'.close(text', names')")
	w.put(method, 2, "end'' = try end%s'0(w'', text, names'', start, depth)", w.mark)
	w.put(method, 2, "proof:")
	w.put(method, 3, "v'' = %s(text, start, depth)", w.ofJSON("valueIn"))
	w.put(method, 3, "assert %s(text, start, depth, end'') and v''.isRecord()", w.ofJSON("hasValue"))
	w.put(method, 3, "whole%s'0%s(%s)", w.mark, w.args, strings.Join(append(append([]string{"v''", "w''.parts"}, parts...), w.locals(v)...), ", "))
	value := made(keptField.local)
	if sound != "" {
		w.makes(v, sound, made(func(f keptField) string { return f.local() }))
		value = fmt.Sprintf("made%s'0%s(%s)", w.mark, w.args, strings.Join(w.locals(v), ", "))
	}
	w.put(method, 2, "return Some(%s(%s, end''))", w.ofJSON("Read"), value)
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
