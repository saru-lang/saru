package frontend

import (
	"fmt"
	"slices"
	"strconv"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// What follows writes the functions of a type for a format. Those that are only
// there for others have a name with a mark in it:
//
//	parts'     the parts of a record or of a case, as the format has them
//	at'        reads one of them
//	to', of'   write and read a list, a Map or an Option
//	from'      reads a list or a Map from some element on
//	held', sure'  say of a list, a Map or an Option what isKeptInJson and hasJson of json.Coded do
//	put', suits'  do what to' and sure' do for numbers with less room than those promise
//	back', next'  prove that a list, a Map or an Option comes back
//	sound'     has the invariants of the type
//
// Those that read and write text without a value of the format are in straight.go.

// enc names the module that says why a value does not fit. What only writes does
// not need it.
func (w *deriver) enc() string {
	if m := w.c.mods[encodingPath]; m != nil {
		return w.module(m)
	}
	return ""
}

func (w *deriver) unlike(what string) string {
	return w.enc() + ".Unlike(" + strconv.Quote(what) + ")"
}

// fail gives the answer for a value that does not fit at a step, or right here.
func (w *deriver) fail(step, why string) string {
	return fmt.Sprintf("Err(%s.Mismatch([%s], %s))", w.enc(), step, why)
}

func (w *deriver) field(name string) string {
	return fmt.Sprintf("%s.Field(%s)", w.enc(), inQuotes(name))
}

// inQuotes writes a text as a program has it.
func inQuotes(s string) string {
	var b strings.Builder
	b.WriteByte('"')
	for i := range len(s) {
		switch c := s[i]; {
		case c == '"' || c == '\\':
			b.WriteByte('\\')
			b.WriteByte(c)
		case c < ' ' || c >= 0x7f:
			fmt.Fprintf(&b, "\\x%02x", c)
		default:
			b.WriteByte(c)
		}
	}
	b.WriteByte('"')
	return b.String()
}

// itemsOf and partsOf give the form that a list and a record have for what is in them.
func (w *deriver) itemsOf(f form) *form { return f.inner("fromList", 0, "toList", w.a) }
func (w *deriver) partsOf(f form) *form { return f.inner("fromRecord", 1, "part", w.a) }

// memberOf gives the type that a form has for a name and its value in what stands for
// a Map. It is a record of the two, called name and value.
func (w *deriver) memberOf(f form) *form { return f.inner("fromMembers", 0, "toMembers", w.a) }

// membersOf gives the form of the values there.
func (w *deriver) membersOf(f form) *form {
	m := w.memberOf(f)
	if m == nil {
		return nil
	}
	d, _ := m.mod.typeNamed(m.name)
	if len(d.params) == 0 && d.Struct && len(d.Machine) == 1 && len(d.Machine[0].Fields) == 2 {
		if a, b := d.Machine[0].Fields[0], d.Machine[0].Fields[1]; a.Name == "name" && b.Name == "value" && a.Type.Name == stringType {
			if of, ok := m.of(b.Type); ok {
				return &of
			}
		}
	}
	return nil
}

// names gives the type that a form has for the names of fields.
func (f form) names() string {
	if g := f.method("fromRecord"); g != nil && len(g.Params) > 0 {
		if t := g.Params[0].Type; t.Kind == core.Vec && t.Elem.Kind == core.Named && t.Elem.Name == stringType {
			return stringType
		}
	}
	return "bytes"
}

// writes gives what stands for x in a form.
func (w *deriver) writes(part int, f form, s *shape, x string) string {
	switch s.kind {
	case bytesShape, stringShape:
		if part == inCode {
			x += ".clone()"
		}
		fallthrough
	case wholeShape, truthShape, floatShape, timeShape, lengthShape:
		return w.form(f) + ".from" + f.kind(s) + "(" + x + ")"
	case listShape, tableShape, maybeShape:
		return w.to(part, s) + w.helper(f, s) + "(" + x + ")"
	}
	return x + "." + w.asks(f, s).write + "()"
}

// narrow says that what a shape stores has less room than what it promises.
func narrow(s *shape) bool { return s != nil && (s.most > 0 || narrow(s.elem)) }

// to begins the name of what writes a list or an Option. The code of a promise
// takes all that this admits, so code for narrow numbers has a name of its own.
func (w *deriver) to(part int, s *shape) string {
	if part == inCode && narrow(s) {
		return "put"
	}
	return "to"
}

// sure begins the name of what says whether the format has a list, a Map or an Option,
// in the same way.
func (w *deriver) sure(part int, s *shape) string {
	if part == inCode && narrow(s) {
		return "suits"
	}
	return "sure"
}

// asker writes the first lines of the code of that.
func (w *deriver) asker(b *strings.Builder, s *shape, n, param string, rank int) {
	name, first := w.sure(inCode, s), firsts[inCode]
	if name != "sure" {
		first = "fn"
	}
	w.put(b, 0, "%s %s%s%s(%s: %s) -> bool:", first, name, n, w.params, param, w.typed(s, inCode))
	if name != "sure" {
		w.put(b, 1, "ensure result == sure%s(%s)", n, param)
	}
	w.put(b, 1, "decreases size(%s), %d", param, rank)
}

// writer writes the first lines of what writes a list or an Option.
func (w *deriver) writer(b *strings.Builder, part int, s *shape, n, param, result string, rank int) {
	name, first := w.to(part, s), firsts[part]
	if name != "to" {
		first = "fn"
	}
	w.put(b, 0, "%s %s%s%s(%s: %s) -> %s:", first, name, n, w.params, param, w.typed(s, part), result)
	if name != "to" {
		w.put(b, 1, "ensure result == to%s(%s)", n, param)
	}
	w.put(b, 1, "decreases size(%s), %d", param, rank)
}

// reads writes the statements that name what v of a form stands for.
func (w *deriver) reads(b *strings.Builder, part, depth int, f form, s *shape, v, name, step string) {
	nested := func(call string) {
		if step == "" {
			w.put(b, depth, "%s = try %s", name, call)
			return
		}
		w.put(b, depth, "%s = try %s else why': Err(%s.within(%s, why'))", name, call, w.enc(), step)
	}
	switch s.kind {
	case wholeShape, truthShape, floatShape, bytesShape, stringShape, timeShape, lengthShape:
		k := kinds[s.kind]
		wanted := f.wanted(k.wanted)
		if s.most > 0 {
			wanted += fmt.Sprintf(" from 0 to %d", s.most)
		}
		look := name
		if part == inCode && (s.kind == bytesShape || s.kind == stringShape) || s.kind == stringShape && !f.hasStrings(s) {
			look += "'look"
		}
		w.put(b, depth, "%s = try %s.to%s() else %s", look, v, f.kind(s), w.fail(step, w.unlike(wanted)))
		if s.most > 0 {
			w.put(b, depth, "if not 0 <= %s <= %d:", name, s.most)
			w.put(b, depth+1, "return %s", w.fail(step, w.unlike(wanted)))
		}
		if s.kind == stringShape && !f.hasStrings(s) { // the format may hold what is no text
			w.put(b, depth, "%s = try string.from(%s.clone()) else %s", name, look, w.fail(step, w.unlike(wanted)))
		} else if look != name {
			w.put(b, depth, "%s = %s.clone()", name, look)
		}
	case listShape, tableShape, maybeShape:
		nested("of" + w.helper(f, s) + w.args + "(" + v + ")")
	default:
		nested(w.typed(s, part) + "." + w.asks(f, s).read + "(" + v + ")")
	}
}

// holds says whether the law holds for x.
func (w *deriver) holds(f form, s *shape, x string) string {
	switch s.kind {
	case truthShape:
		return "true"
	case wholeShape:
		out := w.enc() + ".isInWord(" + x + ")"
		if s.most > 0 {
			out = fmt.Sprintf("0 <= %s <= %d", x, s.most)
		}
		return w.also(f, s, x, out)
	case floatShape:
		return w.also(f, s, x, "")
	case bytesShape:
		return w.also(f, s, x, w.enc()+".areBytes("+x+")")
	case stringShape:
		if f.hasStrings(s) {
			return w.also(f, s, x, "")
		}
		return w.also(f, s, x, w.enc()+".areBytes("+x+") and string.isText("+x+")")
	case timeShape:
		return w.also(f, s, x, x+".isValid()")
	case lengthShape:
		return w.also(f, s, x, w.nameOf(s.mod, "isDuration")+"("+x+")")
	case listShape, tableShape, maybeShape:
		return "held" + w.helper(f, s) + "(" + x + ")"
	}
	return x + "." + w.asks(f, s).held + "()"
}

// also adds to a condition on a simple value the one that the form has.
func (w *deriver) also(f form, s *shape, x, out string) string {
	n := "has" + f.kind(s)
	if f.method(n) == nil {
		if out == "" {
			return "true"
		}
		return out
	}
	more := w.form(f) + "." + n + "(" + x + ")"
	if out == "" {
		return more
	}
	return out + " and " + more
}

// fits says whether the format has something for x.
func (w *deriver) fits(part int, f form, s *shape, x string) string {
	if !w.frail(f, s, map[string]bool{}) {
		return "true"
	}
	switch s.kind {
	case wholeShape, truthShape, floatShape, bytesShape, stringShape, timeShape, lengthShape:
		return w.also(f, s, x, "")
	case listShape, tableShape, maybeShape:
		return w.sure(part, s) + w.helper(f, s) + "(" + x + ")"
	}
	return x + "." + w.asks(f, s).sure + "()"
}

// comesBack writes the steps that show it of x.
func (w *deriver) comesBack(b *strings.Builder, depth int, f form, s *shape, x string) {
	switch s.kind {
	case wholeShape, truthShape, floatShape, bytesShape, stringShape, timeShape, lengthShape:
		w.put(b, depth, "assert %s.to%s() == Some(%s)", w.writes(inSpec, f, s, x), f.kind(s), f.plainOf(s, x))
		if s.kind == stringShape && !f.hasStrings(s) {
			w.put(b, depth, "assert string.from(%s.bytes) == Some(%s)", x, x)
		}
	case listShape, tableShape, maybeShape:
		w.put(b, depth, "back%s(%s)", w.helper(f, s), x)
	default:
		w.put(b, depth, "%s.%s()", x, w.asks(f, s).back)
	}
}

// plainOf gives what a form holds for x: of a string, that can be its bytes.
func (f form) plainOf(s *shape, x string) string {
	if s.kind == stringShape && !f.hasStrings(s) {
		return x + ".bytes"
	}
	return x
}

func all(parts []string) string {
	parts = slices.DeleteFunc(parts, func(p string) bool { return p == "true" })
	if len(parts) == 0 {
		return "true"
	}
	return strings.Join(parts, " and ")
}

// helper writes the functions for a list or an Option once, and gives the end of
// their names.
func (w *deriver) helper(f form, s *shape) string {
	key := w.form(f) + " " + w.typed(s, inCode)
	if n := w.helpers[key]; n != "" {
		return n
	}
	n := fmt.Sprintf("%s'%d", w.mark, len(w.helpers))
	w.helpers[key] = n
	switch s.kind {
	case listShape:
		w.list(f, s, n)
	case tableShape:
		w.table(f, s, n)
	default:
		w.maybe(f, s, n)
	}
	return n
}

// holdsMap says that a value of a shape may have a Map in it.
func (w *deriver) holdsMap(s *shape) bool {
	switch s.kind {
	case listShape, maybeShape:
		return w.holdsMap(s.elem)
	case tableShape:
		return true
	case namedShape:
		d, _ := s.mod.typeNamed(s.name)
		return slices.ContainsFunc(s.args, w.holdsMap) || d != nil && s.mod.holdsMap(d)
	}
	return false
}

// meant gives the name that promises within the code for a list xs' have for it.
func (w *deriver) meant(b *strings.Builder, s *shape, t string) string {
	if !w.holdsMap(s.elem) {
		return "xs'"
	}
	// They have each element in another way than code.
	w.put(b, 1, "proof:")
	w.put(b, 2, "all': %s = xs'", t)
	return "all'"
}

func (w *deriver) list(f form, s *shape, n string) {
	w.needs(f, s, "a list", "fromList", "toList")
	in := w.itemsOf(f)
	if in == nil {
		w.refuse("%s has a list, and %s does not say what its items are", s.where, f.name)
	}
	w.simple(*in, s.elem)
	spec, code := &w.others[inSpec], &w.others[inCode]
	F, P, enc := w.form(f), w.form(*in), w.enc()
	T := [2]string{w.typed(s, inSpec), w.typed(s, inCode)}
	var b strings.Builder
	if w.a.write != "" {
		each := "[" + w.writes(inSpec, *in, s.elem, "x'") + " for x' in %s]"
		w.writer(&b, inSpec, s, n, "xs'", F, 2)
		w.put(&b, 1, "return %s.fromList(%s)", F, fmt.Sprintf(each, "xs'"))
		spec.WriteString(b.String())
		b.Reset()
		w.writer(&b, inCode, s, n, "xs'", F, 2)
		all := w.meant(&b, s, T[inSpec])
		w.put(&b, 1, "mut out': List[%s] = []", P)
		w.put(&b, 1, "out'.reserve(len(xs'))")
		w.put(&b, 1, "for i' in range(len(xs')):")
		w.put(&b, 2, "invariant out' == "+each, all+"[:i']")
		w.put(&b, 2, "out'.push(%s)", w.writes(inCode, *in, s.elem, "xs'[i']"))
		w.put(&b, 1, "return %s.fromList(out')", F)
		code.WriteString(b.String())
		b.Reset()
	}
	item := enc + ".Item(i')"
	list := func(part int, first string) {
		w.put(&b, 0, "%s of%s%s(v': %s) -> Result[%s, %s.Mismatch]:", first, n, w.params, F, T[part], enc)
		w.put(&b, 1, "decreases size(v'), 2")
		w.put(&b, 1, "items' = try v'.toList() else %s", w.fail("", w.unlike(w.a.form.wanted("a list"))))
	}
	if w.a.read != "" {
		list(inSpec, "fn")
		w.put(&b, 1, "return from%s%s(items', 0, [])", n, w.args)
		w.put(&b, 0, "fn from%s%s(items': List[%s], i': int, done': %s) -> Result[%s, %s.Mismatch]:", n, w.params, P, T[inSpec], T[inSpec], enc)
		w.put(&b, 1, "decreases size(items'), len(items') - i'")
		w.put(&b, 1, "if i' < 0 or i' >= len(items'):")
		w.put(&b, 2, "return Ok(done')")
		w.reads(&b, inSpec, 1, *in, s.elem, "items'[i']", "x'", item)
		w.put(&b, 1, "return from%s%s(items', i' + 1, done' + [x'])", n, w.args)
		spec.WriteString(b.String())
		b.Reset()
		list(inCode, "impl")
		w.put(&b, 1, "mut out': %s = []", T[inCode])
		w.put(&b, 1, "out'.reserve(len(items'))")
		w.put(&b, 1, "for i' in range(len(items')):")
		w.put(&b, 2, "invariant from%s%s(items', i', out') == from%s%s(items', 0, [])", n, w.args, n, w.args)
		w.reads(&b, inCode, 2, *in, s.elem, "items'[i']", "x'", item)
		w.put(&b, 2, "out'.push(x')")
		w.put(&b, 1, "return Ok(out')")
		code.WriteString(b.String())
		b.Reset()
	}
	if w.a.held != "" {
		w.put(&b, 0, "fn held%s%s(xs': %s) -> bool:", n, w.params, T[inSpec])
		w.put(&b, 1, "decreases size(xs'), 2")
		w.put(&b, 1, "return all(%s for x' in xs')", w.holds(*in, s.elem, "x'"))
		spec.WriteString(b.String())
		b.Reset()
	}
	if w.a.sure != "" && w.frail(f, s, map[string]bool{}) {
		w.put(&b, 0, "fn sure%s%s(xs': %s) -> bool:", n, w.params, T[inSpec])
		w.put(&b, 1, "decreases size(xs'), 2")
		fits := w.fits(inSpec, *in, s.elem, "x'")
		w.put(&b, 1, "return all(%s for x' in xs')", fits)
		spec.WriteString(b.String())
		b.Reset()
		if narrow(s) {
			w.asker(&b, s, n, "xs'", 2)
			all := w.meant(&b, s, T[inSpec])
			w.put(&b, 1, "for i' in range(len(xs')):")
			w.put(&b, 2, "invariant all(%s for x' in %s[:i'])", fits, all)
			w.put(&b, 2, "if not %s:", w.fits(inCode, *in, s.elem, "xs'[i']"))
			w.put(&b, 3, "return false")
			w.put(&b, 1, "return true")
			code.WriteString(b.String())
			b.Reset()
		}
	}
	if w.a.back != "" {
		w.put(&b, 0, "lemma back%s%s(xs': %s):", n, w.params, T[inSpec])
		w.put(&b, 1, "require held%s(xs')", n)
		w.put(&b, 1, "ensure of%s%s(to%s(xs')) == Ok(xs')", n, w.args, n)
		w.put(&b, 1, "decreases size(xs'), len(xs') + 2")
		w.put(&b, 1, "assert xs'[:0] == []")
		w.put(&b, 1, "next%s(xs', 0)", n)
		items := "[" + w.writes(inSpec, *in, s.elem, "x'") + " for x' in xs']"
		w.put(&b, 1, "assert %s.fromList(%s).toList() == Some(%s)", F, items, items)
		w.put(&b, 0, "lemma next%s%s(xs': %s, i': int):", n, w.params, T[inSpec])
		w.put(&b, 1, "require held%s(xs') and 0 <= i' <= len(xs')", n)
		w.put(&b, 1, "ensure from%s%s(%s, i', xs'[:i']) == Ok(xs')", n, w.args, items)
		w.put(&b, 1, "decreases size(xs'), len(xs') - i'")
		w.put(&b, 1, "if i' < len(xs'):")
		w.comesBack(&b, 2, *in, s.elem, "xs'[i']")
		w.put(&b, 2, "next%s(xs', i' + 1)", n)
		w.put(&b, 2, "assert xs'[:i' + 1] == xs'[:i'] + [xs'[i']]")
		code.WriteString(b.String())
	}
}

// table writes the functions for a Map. A name that is there twice is refused, as that
// of a field is.
func (w *deriver) table(f form, s *shape, n string) {
	w.needs(f, s, "a Map", "fromMembers", "toMembers")
	in := w.membersOf(f)
	if in == nil {
		w.refuse("%s has a Map, and fromMembers of %s does not take a list of records with a name, which is a string, and a value", s.where, f.name)
	}
	w.simple(*in, s.elem)
	spec, code := &w.others[inSpec], &w.others[inCode]
	F, M, enc, maps := w.form(f), w.form(*w.memberOf(f)), w.enc(), w.module(w.c.mods[mapPath])
	T := [2]string{w.typed(s, inSpec), w.typed(s, inCode)}
	members := "[" + M + "(x'.key, " + w.writes(inSpec, *in, s.elem, "x'.value") + ") for x' in %s]"
	if w.a.write != "" {
		w.writer(spec, inSpec, s, n, "xs'", F, 2)
		w.put(spec, 1, "return %s.fromMembers(%s)", F, fmt.Sprintf(members, "xs'"))
		w.writer(code, inCode, s, n, "xs'", F, 2)
		w.put(code, 1, "mut out': List[%s] = []", M)
		w.put(code, 1, "for i', k', y' in xs':")
		w.put(code, 2, "invariant out' == "+members, "xs'[:i']")
		w.put(code, 2, "assert xs'[i'] == %s.Entry(k', y')", maps)
		w.put(code, 2, "assert xs'[:i' + 1] == xs'[:i'] + [%s.Entry(k', y')]", maps)
		w.put(code, 2, "out'.push(%s(k'.clone(), %s))", M, w.writes(inCode, *in, s.elem, "y'"))
		grown := "(xs'[:i'] + [" + maps + ".Entry(k', y')])"
		itself := len(w.d.params) == 0 && w.m.holdsItself(w.d)
		if itself {
			w.put(code, 2, "proof:")
			w.put(code, 3, "grows%s(xs', i')", n)
		}
		w.put(code, 2, "assert out' == "+members, grown)
		w.put(code, 1, "return %s.fromMembers(out')", F)
		if itself {
			w.put(code, 0, "lemma grows%s(xs': %s, i': int):", n, T[inSpec])
			w.put(code, 1, "require 0 <= i' < len(xs')")
			w.put(code, 1, "ensure %s == %s + [%s(xs'[i'].key, %s)]", fmt.Sprintf(members, "xs'[:i' + 1]"), fmt.Sprintf(members, "xs'[:i']"), M, w.writes(inSpec, *in, s.elem, "xs'[i'].value"))
			w.put(code, 1, "assert xs'[:i' + 1] == xs'[:i'] + [xs'[i']]")
		}
	}
	if w.a.read != "" {
		for part, b := range []*strings.Builder{spec, code} {
			w.put(b, 0, "%s of%s%s(v': %s) -> Result[%s, %s.Mismatch]:", firsts[part], n, w.params, F, T[part], enc)
			w.put(b, 1, "decreases size(v'), 2")
			w.put(b, 1, "items' = try v'.toMembers() else %s", w.fail("", w.unlike(w.a.form.wanted("a record"))))
		}
		step, twice := enc+".Field(n')", w.fail(enc+".Field(n')", enc+".Twice")
		w.put(spec, 1, "return from%s%s(items', 0, [])", n, w.args)
		w.put(spec, 0, "fn from%s%s(items': List[%s], i': int, done': %s) -> Result[%s, %s.Mismatch]:", n, w.params, M, T[inSpec], T[inSpec], enc)
		w.put(spec, 1, "decreases size(items'), len(items') - i'")
		w.put(spec, 1, "if i' < 0 or i' >= len(items'):")
		w.put(spec, 2, "return Ok(done')")
		w.put(spec, 1, "n' = items'[i'].name")
		w.put(spec, 1, "if n' in done':")
		w.put(spec, 2, "return %s", twice)
		w.reads(spec, inSpec, 1, *in, s.elem, "items'[i'].value", "x'", step)
		w.put(spec, 1, "return from%s%s(items', i' + 1, done' + [%s.Entry(n', x')])", n, w.args, maps)

		step, twice = enc+".Field(items'[i'].name.clone())", w.fail(enc+".Field(items'[i'].name.clone())", enc+".Twice")
		w.put(code, 1, "mut out': %s = Map.new()", T[inCode])
		w.put(code, 1, "for i' in range(len(items')):")
		w.put(code, 2, "invariant from%s%s(items', i', out') == from%s%s(items', 0, [])", n, w.args, n, w.args)
		w.put(code, 2, "if items'[i'].name in out':")
		w.put(code, 3, "return %s", twice)
		w.reads(code, inCode, 2, *in, s.elem, "items'[i'].value", "x'", step)
		w.put(code, 2, "out'.add(items'[i'].name.clone(), x')")
		w.put(code, 1, "return Ok(out')")
	}
	says := func(b *strings.Builder, name string, holds ...string) {
		w.put(b, 0, "fn %s%s%s(xs': %s) -> bool:", name, n, w.params, T[inSpec])
		w.put(b, 1, "decreases size(xs'), 2")
		w.put(b, 1, "return %s", strings.Join(holds, " and "))
	}
	if w.a.held != "" {
		says(spec, "held", maps+".isUnique(xs')", fmt.Sprintf("all(%s for x' in xs')", w.holds(*in, s.elem, "x'.value")))
	}
	if w.a.sure != "" && w.frail(f, s, map[string]bool{}) {
		fits := w.fits(inSpec, *in, s.elem, "x'.value")
		says(spec, "sure", fmt.Sprintf("all(%s for x' in xs')", fits))
		w.asker(code, s, n, "xs'", 2)
		w.put(code, 1, "for i', _, y' in xs':")
		w.put(code, 2, "invariant all(%s for x' in xs'[:i'])", fits)
		w.put(code, 2, "if not %s:", w.fits(inCode, *in, s.elem, "y'"))
		w.put(code, 3, "return false")
		w.put(code, 1, "return true")
	}
	if w.a.back != "" {
		var b strings.Builder // the steps may write helpers in between
		items := fmt.Sprintf(members, "xs'")
		w.put(&b, 0, "lemma back%s%s(xs': %s):", n, w.params, T[inSpec])
		w.put(&b, 1, "require held%s(xs')", n)
		w.put(&b, 1, "ensure of%s%s(to%s(xs')) == Ok(xs')", n, w.args, n)
		w.put(&b, 1, "decreases size(xs'), len(xs') + 2")
		w.put(&b, 1, "assert xs'[:0] == []")
		w.put(&b, 1, "next%s(xs', 0)", n)
		w.put(&b, 1, "assert %s.fromMembers(%s).toMembers() == Some(%s)", F, items, items)
		w.put(&b, 0, "lemma next%s%s(xs': %s, i': int):", n, w.params, T[inSpec])
		w.put(&b, 1, "require held%s(xs') and 0 <= i' <= len(xs')", n)
		w.put(&b, 1, "ensure from%s%s(%s, i', xs'[:i']) == Ok(xs')", n, w.args, items)
		w.put(&b, 1, "decreases size(xs'), len(xs') - i'")
		w.put(&b, 1, "if i' < len(xs'):")
		w.comesBack(&b, 2, *in, s.elem, "xs'[i'].value")
		w.put(&b, 2, "next%s(xs', i' + 1)", n)
		w.put(&b, 2, "assert not xs'[:i'].has(xs'[i'].key)")
		w.put(&b, 2, "assert %s.Entry(xs'[i'].key, xs'[i'].value) == xs'[i']", maps)
		w.put(&b, 2, "assert xs'[:i' + 1] == xs'[:i'] + [xs'[i']]")
		code.WriteString(b.String())
	}
}

// simple refuses what a form cannot hold at a place.
func (w *deriver) simple(f form, s *shape) {
	switch s.kind {
	case wholeShape, truthShape, floatShape, bytesShape, stringShape, timeShape, lengthShape:
		k := kinds[s.kind]
		w.needs(f, s, k.what, "from"+f.kind(s), "to"+f.kind(s))
	case listShape, tableShape, maybeShape:
		w.helper(f, s)
	default:
		w.asks(f, s)
	}
}

// maybe writes the functions for an Option that is no field, but stands in a list
// or as the whole.
func (w *deriver) maybe(f form, s *shape, n string) {
	if s.elem.kind == maybeShape {
		w.refuse("%s has an Option in an Option, and nothing tells their None apart", s.where)
	}
	w.needs(f, s, "an Option that is no field", "none", "isNone")
	w.simple(f, s.elem)
	spec, code := &w.others[inSpec], &w.others[inCode]
	F, enc := w.form(f), w.enc()
	T := [2]string{w.typed(s, inSpec), w.typed(s, inCode)}
	for part, b := range []*strings.Builder{spec, code} {
		word := []string{"fn", "impl"}[part]
		if w.a.write != "" {
			w.writer(b, part, s, n, "x'", F, 3)
			w.put(b, 1, "match x':")
			w.put(b, 2, "case Some(y'): return %s", w.writes(part, f, s.elem, "y'"))
			w.put(b, 2, "case None: return %s.none()", F)
		}
		if w.a.read != "" {
			w.put(b, 0, "%s of%s%s(v': %s) -> Result[%s, %s.Mismatch]:", word, n, w.params, F, T[part], enc)
			w.put(b, 1, "decreases size(v'), 3")
			w.put(b, 1, "if v'.isNone():")
			w.put(b, 2, "return Ok(None)")
			w.reads(b, part, 1, f, s.elem, "v'", "x'", "")
			w.put(b, 1, "return Ok(Some(x'))")
		}
	}
	w.says(f, s, n)
	if w.a.back != "" {
		w.put(code, 0, "lemma back%s%s(x': %s):", n, w.params, T[inSpec])
		w.put(code, 1, "require held%s(x')", n)
		w.put(code, 1, "ensure of%s%s(to%s(x')) == Ok(x')", n, w.args, n)
		w.put(code, 1, "decreases size(x'), 3")
		w.put(code, 1, "match x':")
		w.put(code, 2, "case Some(y'):")
		w.comesBack(code, 3, f, s.elem, "y'")
		w.put(code, 2, "case None: pass")
	}
}

// says writes what tells of an Option whether the law holds for it, and whether
// the format has it. What is in it must not look like None.
func (w *deriver) says(f form, s *shape, n string) {
	doubt := f.method("isNone") != nil && w.empty(f, s.elem)
	write := func(name string, says func(part int) string) {
		for part, b := range []*strings.Builder{&w.others[inSpec], &w.others[inCode]} {
			if part == inCode && (name == "held" || !doubt && !narrow(s)) {
				break // code that runs can do what the promise says
			}
			holds := says(part)
			if part == inCode {
				w.asker(b, s, n, "x'", 3)
			} else {
				w.put(b, 0, "fn %s%s%s(x': %s) -> bool:", name, n, w.params, w.typed(s, part))
				w.put(b, 1, "decreases size(x'), 3")
			}
			w.put(b, 1, "match x':")
			w.put(b, 2, "case Some(y'):")
			if doubt {
				w.put(b, 3, "w' = %s", w.writes(part, f, s.elem, "y'"))
				w.put(b, 3, "return %s", all([]string{holds, "not w'.isNone()"}))
			} else {
				w.put(b, 3, "return %s", holds)
			}
			w.put(b, 2, "case None: return true")
		}
	}
	if w.a.held != "" {
		write("held", func(int) string { return w.holds(f, s.elem, "y'") })
	}
	if w.a.sure != "" && w.frail(f, s, map[string]bool{}) {
		write("sure", func(part int) string { return w.fits(part, f, s.elem, "y'") })
	}
}

// part writes the functions for a field that may be missing once, and gives the
// end of their names. What they make is a part of a record.
func (w *deriver) part(f form, s *shape) string {
	key := "part " + w.form(f) + " " + w.typed(s, inCode)
	if n := w.helpers[key]; n != "" {
		return n
	}
	if s.elem.kind == maybeShape {
		w.refuse("%s is an Option of an Option, and nothing tells their None apart", s.where)
	}
	n := fmt.Sprintf("%s'%d", w.mark, len(w.helpers))
	w.helpers[key] = n
	w.simple(f, s.elem)
	spec, code := &w.others[inSpec], &w.others[inCode]
	for part, b := range []*strings.Builder{spec, code} {
		if w.a.write == "" {
			break
		}
		w.writer(b, part, s, n, "x'", "Option["+w.form(f)+"]", 3)
		w.put(b, 1, "match x':")
		w.put(b, 2, "case Some(y'): return Some(%s)", w.writes(part, f, s.elem, "y'"))
		w.put(b, 2, "case None: return None")
	}
	w.says(f, s, n)
	if w.a.back != "" {
		w.put(code, 0, "lemma back%s%s(x': %s):", n, w.params, w.typed(s, inSpec))
		w.put(code, 1, "require held%s(x')", n)
		w.put(code, 1, "ensure x' is None or %s", w.law(f, s.elem, "x'.value"))
		w.put(code, 1, "decreases size(x'), 3")
		w.put(code, 1, "match x':")
		w.put(code, 2, "case Some(y'):")
		w.comesBack(code, 3, f, s.elem, "y'")
		w.put(code, 2, "case None: pass")
	}
	return n
}

// law says of x that it comes back.
func (w *deriver) law(f form, s *shape, x string) string {
	to := w.writes(inSpec, f, s, x)
	out := ""
	switch s.kind {
	case wholeShape, truthShape, floatShape, bytesShape, stringShape, timeShape, lengthShape:
		return fmt.Sprintf("%s.to%s() == Some(%s)", to, f.kind(s), f.plainOf(s, x))
	case listShape, tableShape, maybeShape:
		out = fmt.Sprintf("of%s%s(%s) == Ok(%s)", w.helper(f, s), w.args, to, x)
	default:
		out = fmt.Sprintf("%s.%s(%s) == Ok(%s)", w.typed(s, inSpec), w.asks(f, s).read, to, x)
	}
	if f.method("isNone") != nil {
		out += " and not " + to + ".isNone()"
	}
	return out
}

// kept is one case of a choice, or the one that a record has.
type kept struct {
	name   string // in the program
	said   string // outside of it
	fields []keptField
}

type keptField struct {
	name, said string
	shape      *shape
}

// variants gives what a type holds, with the types of the fields as they are stored.
func (w *deriver) variants() (out []kept) {
	of := w.d.Machine
	if w.impl != nil && !w.impl.bare {
		of = w.impl.Machine
	}
	params := map[string]*shape{}
	for _, p := range w.d.params {
		params[p.name] = &shape{kind: anyShape, name: p.name}
	}
	names := map[string]string{}
	for i, v := range of {
		first := v
		if i < len(w.d.Machine) {
			first = w.d.Machine[i]
		}
		k := kept{name: v.Name, said: or(first.Said, v.Said, v.Name)}
		if old, ok := names[k.said]; ok && !w.d.Struct {
			w.refuse("its cases %s and %s have the same name %q outside of the program", old, k.name, k.said)
		}
		names[k.said] = k.name
		inside := map[string]string{}
		for j, q := range v.Fields {
			f := keptField{name: q.Name, said: or(q.Said, q.Name)}
			if j < len(first.Fields) {
				f.said = or(first.Fields[j].Said, f.said)
			}
			if q.Ghost {
				w.refuse("%s is only there for proofs, so it needs methods of its own", q.Name)
			}
			if old, ok := inside[f.said]; ok {
				w.refuse("its fields %s and %s have the same name %q outside of the program", old, f.name, f.said)
			}
			inside[f.said] = f.name
			f.shape = w.shapeOf(w.m, q.Type, params, "its field "+q.Name)
			k.fields = append(k.fields, f)
		}
		out = append(out, k)
	}
	return out
}

func or(names ...string) string {
	for _, n := range names {
		if n != "" {
			return n
		}
	}
	return ""
}

// local is the name of what the code has for a field. Other names beside these end
// with two marks.
func (f keptField) local() string { return f.name + "'" }

// firsts is how a promise begins, and how its code does.
var firsts = [2]string{"fn", "impl"}

// first is how a method begins. Its code is for others if the type is.
func (w *deriver) first(part int) string {
	if _, ok := w.m.pubs[w.d.Name]; part == inCode && (ok || w.impl != nil && w.impl.public) {
		return "pub impl"
	}
	return firsts[part]
}

// whole writes what the interface asks for.
func (w *deriver) whole() {
	vs := w.variants()
	choice := !w.d.Struct
	spec, code := &w.methods[inSpec], &w.methods[inCode]
	F, enc := w.form(w.a.form), w.enc()
	records := make([]*form, len(vs)) // what holds the fields of each
	for i, v := range vs {
		of := w.a.form
		if choice {
			w.needs(of, &shape{where: "it"}, "several cases", "fromCase", "caseName")
			if len(v.fields) == 0 {
				continue
			}
			c := of.inner("fromCase", 1, "caseFields", w.a)
			if c == nil {
				w.refuse("its case %s has fields, and %s can hold only cases without them", v.name, of.name)
			}
			of = *c
		}
		s := &shape{where: "it"}
		if choice {
			s.where = "its case " + v.name
		}
		w.needs(of, s, "fields", "fromRecord", "part")
		if w.a.read != "" {
			w.needs(of, s, "fields", "", "isRecord")
		}
		if w.partsOf(of) == nil {
			w.refuse("%s has fields, and %s does not say what they are", s.where, of.name)
		}
		records[i] = &of
		w.fields(i, v, of)
	}
	sound := w.sound(vs)
	if w.a.read != "" && w.joins(vs[0]) {
		w.joining(vs[0], sound)
	}
	each := func(b *strings.Builder, line func(depth, i int, v kept, x func(keptField) string)) {
		if !choice {
			line(1, 0, vs[0], func(f keptField) string { return "self." + f.name })
			return
		}
		w.put(b, 2, "match self:")
		for i, v := range vs {
			var binds []string
			for _, f := range v.fields {
				binds = append(binds, f.local())
			}
			arm := v.name
			if len(binds) > 0 {
				arm += "(" + strings.Join(binds, ", ") + ")"
			}
			w.put(b, 3, "case %s:", arm)
			line(3, i, v, keptField.local)
		}
	}
	for part, b := range []*strings.Builder{spec, code} {
		if w.a.write != "" {
			w.put(b, 1, "%s %s(self) -> %s:", w.first(part), w.a.write, F)
			w.put(b, 2, "decreases size(self), 1")
			each(b, func(depth, i int, v kept, x func(keptField) string) {
				made := w.record(part, i, v, records[i], x)
				if choice {
					made = fmt.Sprintf("%s.fromCase(%s%s)", F, inQuotes(v.said), w.caseOf(made))
				}
				if w.a.read == "" && !choice && w.a.form.method("fromType") != nil {
					made = fmt.Sprintf("%s.fromType(%s, %s)", F, inQuotes(v.said), made)
				}
				w.put(b, depth+1, "return %s", made)
			})
		}
		if w.a.read != "" {
			w.put(b, 1, "%s %s(%s: %s) -> Result[%s, %s.Mismatch]:", w.first(part), w.a.read, w.a.param, F, w.self, enc)
			w.put(b, 2, "decreases size(%s), 1", w.a.param)
			if choice {
				w.readCase(b, part, vs, sound)
			} else {
				w.put(b, 2, "if not %s.isRecord():", w.a.param)
				w.put(b, 3, "return %s", w.fail("", w.unlike(w.a.form.wanted("a record"))))
				if part == inCode && sound != "" && w.narrowed(vs[0]) {
					w.readFields(b, 2, 0, vs[0], w.a.param, "", "is"+sound)
				} else {
					w.readFields(b, 2, 0, vs[0], w.a.param, "", sound)
				}
			}
		}
	}
	says := func(part int, name string, parts func(v kept, x func(keptField) string) []string) {
		b := &w.methods[part]
		w.put(b, 1, "%s %s(self) -> bool:", w.first(part), name)
		w.put(b, 2, "decreases size(self), 1")
		each(b, func(depth, i int, v kept, x func(keptField) string) {
			w.put(b, depth+1, "return %s", all(parts(v, x)))
		})
	}
	if w.a.held != "" {
		says(inSpec, w.a.held, func(v kept, x func(keptField) string) (out []string) {
			for _, f := range v.fields {
				out = append(out, w.fieldSays(w.holds, "held", f, x(f)))
			}
			if sound != "" {
				out = append(out, w.call(sound, v, x))
			}
			return out
		})
	}
	if w.a.sure != "" {
		self := &shape{kind: namedShape, mod: w.m, name: w.d.Name}
		for _, p := range w.d.params {
			self.args = append(self.args, &shape{kind: anyShape, name: p.name})
		}
		if w.frail(w.a.form, self, map[string]bool{}) {
			for part := range w.methods {
				if part == inCode && !w.asksNarrow(vs) {
					break // code that runs can do what the promise says
				}
				says(part, w.a.sure, func(v kept, x func(keptField) string) (out []string) {
					for _, f := range v.fields {
						fits := func(p form, s *shape, x string) string { return w.fits(part, p, s, x) }
						out = append(out, w.fieldSays(fits, w.sure(part, f.shape), f, x(f)))
					}
					return out
				})
			}
		} else {
			w.put(spec, 1, "fn %s(self) -> bool:", w.a.sure)
			w.put(spec, 2, "return true")
		}
	}
	if w.a.gets != "" {
		w.straight(vs, records, sound)
	}
	if w.a.back != "" {
		w.put(code, 1, "proof %s(self):", w.a.back)
		w.put(code, 2, "decreases size(self), 1")
		if !choice {
			w.wholeRecord(vs[0], *records[0], sound)
			return
		}
		w.put(code, 2, "v'' = self.%s()", w.a.write)
		each(code, func(depth, i int, v kept, x func(keptField) string) {
			w.shown(code, depth+1, i, v, records[i], x)
		})
	}
}

func (w *deriver) caseOf(made string) string {
	if g := w.a.form.method("fromCase"); g != nil && len(g.Params) < 2 {
		return ""
	}
	if made == "" {
		return ", None"
	}
	return ", Some(" + made + ")"
}

// record writes what makes the record of a variant.
func (w *deriver) record(part, i int, v kept, of *form, x func(keptField) string) string {
	if of == nil {
		return ""
	}
	var parts []string
	for _, f := range v.fields {
		parts = append(parts, w.partOf(part, *w.partsOf(*of), f, x(f)))
	}
	return fmt.Sprintf("%s.fromRecord(names%s'%d(), [%s])", w.form(*of), w.mark, i, strings.Join(parts, ", "))
}

func (w *deriver) partOf(part int, p form, f keptField, x string) string {
	if w.shares(p, f.shape) {
		if f.shape.kind == maybeShape {
			return w.ofJSON("optionPart") + "(" + x + ")"
		}
		return "Some(" + x + "." + w.a.write + "())"
	}
	if f.shape.kind == maybeShape {
		return w.to(part, f.shape) + w.part(p, f.shape) + "(" + x + ")"
	}
	return "Some(" + w.writes(part, p, f.shape, x) + ")"
}

// fieldSays gives a condition on a field.
func (w *deriver) fieldSays(of func(form, *shape, string) string, name string, f keptField, x string) string {
	p := *w.fieldForm(w.a.form, w.d.Struct)
	if w.shares(p, f.shape) {
		if name == "held" && f.shape.kind == truthShape {
			return "true"
		}
		if name == "held" {
			return x + "." + w.a.held + "()"
		}
		if !w.frail(p, f.shape, map[string]bool{}) {
			return "true"
		}
		return x + "." + w.a.sure + "()"
	}
	if f.shape.kind != maybeShape {
		return of(p, f.shape, x)
	}
	if name != "held" && !w.frail(p, f.shape, map[string]bool{}) {
		return "true"
	}
	return name + w.part(p, f.shape) + "(" + x + ")"
}

// asksNarrow says that a field has numbers with less room in a list, a Map or an Option,
// and that the format may not have all of them.
func (w *deriver) asksNarrow(vs []kept) bool {
	p := *w.fieldForm(w.a.form, w.d.Struct)
	return slices.ContainsFunc(vs, func(v kept) bool {
		return slices.ContainsFunc(v.fields, func(f keptField) bool {
			return narrow(f.shape.elem) && w.frail(p, f.shape, map[string]bool{})
		})
	})
}

// fieldForm is the form that a field of a type has whose own form is of.
func (w *deriver) fieldForm(of form, record bool) *form {
	if !record {
		of = *of.inner("fromCase", 1, "caseFields", w.a)
	}
	return w.partsOf(of)
}

// fields writes the names of the fields of a variant, and what reads each.
func (w *deriver) fields(i int, v kept, of form) {
	spec, code := &w.others[inSpec], &w.others[inCode]
	p := *w.partsOf(of)
	var names []string
	for _, f := range v.fields {
		names = append(names, inQuotes(f.said))
	}
	w.put(spec, 0, "fn names%s'%d() -> List[%s]:", w.mark, i, of.names())
	w.put(spec, 1, "return [%s]", strings.Join(names, ", "))
	for j, f := range v.fields {
		s, step := f.shape, w.field(f.said)
		if w.shares(p, s) {
			continue
		}
		if s.kind == maybeShape {
			w.part(p, s)
		} else {
			w.simple(p, s)
		}
		if w.a.read == "" {
			continue
		}
		var bs [2]strings.Builder // reads may write helpers in between
		for part := range bs {
			b := &bs[part]
			end := fmt.Sprintf("%s'%d'%d%s", w.mark, i, j, w.params)
			gives := fmt.Sprintf("Result[%s, %s.Mismatch]:", w.typed(s, part), w.enc())
			from := b.Len()
			w.put(b, 0, "%s at%s(v': %s) -> %s", firsts[part], end, w.form(of), gives)
			w.put(b, 1, "decreases size(v'), 0")
			w.put(b, 1, "p' = try v'.part(%s) else why': Err(%s.Mismatch([%s], why'))", inQuotes(f.said), w.enc(), step)
			head := b.Len() - from
			if s.kind == maybeShape {
				w.put(b, 1, "w' = try p' else Ok(None)")
				if p.method("isNone") != nil {
					w.put(b, 1, "if w'.isNone():")
					w.put(b, 2, "return Ok(None)")
				}
				w.reads(b, part, 1, p, s.elem, "w'", "x'", step)
				w.put(b, 1, "return Ok(Some(x'))")
			} else {
				w.put(b, 1, "w' = try p' else %s", w.fail(step, w.enc()+".Missing"))
				w.reads(b, part, 1, p, s, "w'", "x'", step)
				w.put(b, 1, "return Ok(x')")
			}
			if part == inSpec && w.a.gets != "" { // what reads the text knows the part alone
				rest := b.String()[from+head:]
				w.put(b, 0, "opaque fn got%s(p': Option[%s]) -> %s", end, w.form(p), gives)
				b.WriteString(rest)
			}
		}
		spec.WriteString(bs[inSpec].String())
		code.WriteString(bs[inCode].String())
	}
	if w.a.back != "" {
		w.found(i, v, of)
	}
}

// readFields writes the end of a reader, which makes a variant of its fields.
func (w *deriver) readFields(b *strings.Builder, depth, i int, v kept, from, step, sound string) {
	for j, f := range v.fields {
		call := w.reader(i, j, f, from)
		if step != "" {
			call += fmt.Sprintf(" else why'': Err(%s.within(%s, why''))", w.enc(), step)
		}
		w.put(b, depth, "%s = try %s", f.local(), call)
	}
	w.made(b, depth, v, from, sound)
}

// made writes the end of what makes a variant of its fields, for each of which there is a local.
func (w *deriver) made(b *strings.Builder, depth int, v kept, from, sound string) {
	if sound != "" {
		w.put(b, depth, "if not %s:", w.call(sound, v, keptField.local))
		if b == &w.methods[inCode] && w.joins(v) {
			w.joinedBy("refuses", b, depth+1, v, from)
		}
		w.put(b, depth+1, "return %s", w.fail("", w.enc()+".Refused"))
	}
	made := v.name
	if len(v.fields) > 0 {
		made = w.call(made, v, keptField.local)
	}
	if b == &w.methods[inCode] && w.joins(v) {
		w.joinedBy("joins", b, depth, v, from)
	}
	w.put(b, depth, "return Ok(%s)", made)
}

// joins says that a record has so many truths, or so many fields, that the proofs look at what
// its fields give and not at the values themselves. Two values are known to be equal from one
// fact, but two truths are compared by cases, which are twice as many with each further one.
func (w *deriver) joins(v kept) bool {
	truths := 0
	for _, f := range v.fields {
		if f.shape.kind == truthShape {
			truths++
		}
	}
	return w.d.Struct && (truths > 8 || w.a.gets != "" && len(v.fields) > mostStraight)
}

// joinedBy shows with the lemma of the name what is read from a record of the format.
func (w *deriver) joinedBy(name string, b *strings.Builder, depth int, v kept, from string) {
	w.put(b, depth, "proof:")
	w.put(b, depth+1, "parted%s%s(%s)", w.mark, w.args, from)
	w.put(b, depth+1, "%s%s%s(%s)", name, w.mark, w.args, strings.Join(append(w.given(v, from), w.locals(v)...), ", "))
}

func (w *deriver) locals(v kept) (names []string) {
	for _, f := range v.fields {
		names = append(names, f.local())
	}
	return names
}

// given calls what reads the fields of a record from one of the format.
func (w *deriver) given(v kept, from string) (calls []string) {
	for j, f := range v.fields {
		calls = append(calls, w.reader(0, j, f, from))
	}
	return calls
}

// joining writes the function that makes a record of what each of its fields gives, that the
// reader is this function, and what it gives if each of the fields is there.
func (w *deriver) joining(v kept, sound string) {
	spec, code := &w.others[inSpec], &w.others[inCode]
	xs := w.locals(v)
	var params, typed, rs, oks []string
	for j, f := range v.fields {
		r, t := fmt.Sprintf("r'%d", j), w.typed(f.shape, inSpec)
		rs, oks = append(rs, r), append(oks, "Ok("+xs[j]+")")
		params = append(params, fmt.Sprintf("%s: Result[%s, %s.Mismatch]", r, t, w.enc()))
		typed = append(typed, xs[j]+": "+t)
	}
	joined := func(of []string) string { return "joined" + w.mark + w.args + "(" + strings.Join(of, ", ") + ")" }
	made := fmt.Sprintf("Ok(%s(%s))", v.name, strings.Join(xs, ", "))
	w.put(spec, 0, "fn joined%s%s(%s) -> Result[%s, %s.Mismatch]:", w.mark, w.params, strings.Join(params, ", "), w.self, w.enc())
	for j, x := range xs {
		w.put(spec, 1, "%s = try r'%d", x, j)
	}
	w.made(spec, 1, v, "", sound)

	w.put(code, 0, "lemma parted%s%s(v': %s):", w.mark, w.params, w.form(w.a.form))
	w.put(code, 1, "require v'.isRecord()")
	w.put(code, 1, "ensure %s.%s(v') == %s", w.self, w.a.read, joined(w.given(v, "v'")))
	w.put(code, 1, "pass")
	lemma := func(name string, params []string, ensured string, asks ...string) {
		w.put(code, 0, "lemma %s%s%s(%s):", name, w.mark, w.params, strings.Join(params, ", "))
		for _, a := range asks {
			w.put(code, 1, "require %s", a)
		}
		w.put(code, 1, "ensure %s", ensured)
	}
	var asks []string
	for j, r := range rs {
		asks = append(asks, r+" == "+oks[j])
	}
	both := append(slices.Clone(params), typed...)
	lemma("alike", both, joined(rs)+" == "+joined(oks), asks...)
	w.put(code, 1, "pass")
	gives := func(name, whole, result string, holds ...string) {
		lemma(whole, typed, joined(oks)+" == "+result, holds...)
		w.put(code, 1, "pass")
		lemma(name, both, joined(rs)+" == "+result, append(slices.Clone(asks), holds...)...)
		w.put(code, 1, "alike%s%s(%s)", w.mark, w.args, strings.Join(append(slices.Clone(rs), xs...), ", "))
		w.put(code, 1, "%s%s%s(%s)", whole, w.mark, w.args, strings.Join(xs, ", "))
	}
	if sound == "" {
		gives("joins", "whole", made)
		return
	}
	holds := sound + "(" + strings.Join(xs, ", ") + ")"
	gives("joins", "whole", made, holds)
	gives("refuses", "unsound", w.fail("", w.enc()+".Refused"), "not "+holds)
}

func (w *deriver) readCase(b *strings.Builder, part int, vs []kept, sound string) {
	w.put(b, 2, "name'' = try %s.caseName() else %s", w.a.param, w.fail("", w.unlike("one of its cases")))
	for i, v := range vs {
		w.put(b, 2, "if name'' == %s:", inQuotes(v.said))
		if len(v.fields) == 0 {
			w.put(b, 3, "return Ok(%s)", v.name)
			continue
		}
		step := w.field(v.said)
		w.put(b, 3, "c'' = try %s.caseFields() else %s", w.a.param, w.fail(step, w.enc()+".Missing"))
		w.put(b, 3, "if not c''.isRecord():")
		w.put(b, 4, "return %s", w.fail(step, w.unlike(w.a.form.wanted("a record"))))
		w.readFields(b, 3, i, v, "c''", step, sound)
	}
	name := "name''"
	if part == inCode {
		name += ".clone()"
	}
	w.put(b, 2, "return %s", w.fail("", w.enc()+".Unknown("+name+")"))
}

// shown writes the proof that one variant comes back.
func (w *deriver) shown(b *strings.Builder, depth, i int, v kept, of *form, x func(keptField) string) {
	if !w.d.Struct {
		w.put(b, depth, "assert v''.caseName() == Some(%s)", inQuotes(v.said))
	}
	if of == nil {
		return
	}
	r := "v''"
	if !w.d.Struct {
		r = fmt.Sprintf("c''%d", i)
		w.put(b, depth, "c''%d = %s", i, w.record(inSpec, i, v, of, x))
		w.put(b, depth, "assert v''.caseFields() == Some(%s)", r)
	}
	p := *w.partsOf(*of)
	w.put(b, depth, "assert %s.isRecord()", r)
	var parts []string
	for _, f := range v.fields {
		parts = append(parts, w.partOf(inSpec, p, f, x(f)))
	}
	w.put(b, depth, "parts''%d: List[Option[%s]] = [%s]", i, w.form(p), strings.Join(parts, ", "))
	w.put(b, depth, "assert %s == %s.fromRecord(names%s'%d(), parts''%d)", r, w.form(*of), w.mark, i, i)
	for j, f := range v.fields {
		w.comesOut(b, depth, i, j, f, fmt.Sprintf("parts''%d", i), x(f))
		w.put(b, depth, "assert %s == Ok(%s)", w.reader(i, j, f, r), x(f))
	}
}

// wholeRecord writes the proof that a record comes back. It has a lemma for each field,
// which knows nothing of the others, and one that puts them together. So a record with
// many fields takes no longer for each.
func (w *deriver) wholeRecord(v kept, of form, sound string) {
	b, proof := &w.others[inCode], &w.methods[inCode]
	p, F := *w.partsOf(of), w.form(of)
	params, asks := []string{"r': " + F}, []string{"r'.isRecord()"}
	given := []string{"self." + w.a.write + "()"}
	var names, parts, own []string
	for _, f := range v.fields {
		own = append(own, "self."+f.name)
	}
	w.put(proof, 2, "assert self == %s(%s)", v.name, strings.Join(own, ", "))
	for _, f := range v.fields {
		parts = append(parts, w.partOf(inSpec, p, f, "self'."+f.name))
	}
	for j, f := range v.fields {
		w.put(b, 0, "lemma back%s'0'%d%s(self': %s):", w.mark, j, w.params, w.self)
		w.put(b, 1, "require self'.%s()", w.a.held)
		w.put(b, 1, "ensure %s == Ok(self'.%s)", w.reader(0, j, f, "self'."+w.a.write+"()"), f.name)
		w.put(b, 1, "decreases size(self'), 0")
		if w.parted {
			w.put(b, 1, "parts' = parts%s%s(self')", w.mark, w.args)
			w.put(b, 1, "assert parts'[%d] == %s", j, parts[j])
		} else {
			w.put(b, 1, "parts': List[Option[%s]] = [%s]", w.form(p), strings.Join(parts, ", "))
		}
		w.put(b, 1, "assert self'.%s() == %s.fromRecord(names%s'0(), parts')", w.a.write, F, w.mark)
		w.comesOut(b, 1, 0, j, f, "parts'", "self'."+f.name)
		w.put(proof, 2, "back%s'0'%d%s(self)", w.mark, j, w.args)
		n := fmt.Sprintf("x'%d", j)
		params, names, given = append(params, n+": "+w.typed(f.shape, inSpec)), append(names, n), append(given, "self."+f.name)
		asks = append(asks, fmt.Sprintf("%s == Ok(%s)", w.reader(0, j, f, "r'"), n))
	}
	if sound != "" {
		asks = append(asks, sound+"("+strings.Join(names, ", ")+")")
	}
	w.put(b, 0, "lemma together%s%s(%s):", w.mark, w.params, strings.Join(params, ", "))
	for _, a := range asks {
		w.put(b, 1, "require %s", a)
	}
	w.put(b, 1, "ensure %s.%s(r') == Ok(%s(%s))", w.self, w.a.read, v.name, strings.Join(names, ", "))
	if w.joins(v) {
		w.put(b, 1, "parted%s%s(r')", w.mark, w.args)
		w.put(b, 1, "joins%s%s(%s)", w.mark, w.args, strings.Join(append(w.given(v, "r'"), names...), ", "))
	} else {
		w.put(b, 1, "pass")
	}
	w.put(proof, 2, "together%s%s(%s)", w.mark, w.args, strings.Join(given, ", "))
}

// found writes for each field of a variant the proof that it comes back. That
// knows no more of the others than that they are there, so a record with many
// fields takes no longer for each.
func (w *deriver) found(i int, v kept, of form) {
	b := &w.others[inCode]
	p := *w.partsOf(of)
	names := fmt.Sprintf("names%s'%d()", w.mark, i)
	w.put(b, 0, "lemma apart%s'%d():", w.mark, i)
	w.put(b, 1, "ensure %s.areApart(%s) and len(%s) == %d", w.enc(), names, names, len(v.fields))
	for j, f := range v.fields {
		if w.shares(p, f.shape) {
			continue
		}
		var proof strings.Builder // the steps may write helpers in between
		held, rank := "", "4"
		if f.shape.kind == listShape || f.shape.kind == tableShape {
			rank = "len(x') + 3" // above that of the proof for the list
		}
		if f.shape.kind == maybeShape {
			end := w.part(p, f.shape)
			held = "held" + end + "(x')"
			w.put(&proof, 1, "back%s(x')", end)
		} else {
			held = w.holds(p, f.shape, "x'")
			w.comesBack(&proof, 1, p, f.shape, "x'")
		}
		part := w.partOf(inSpec, p, f, "x'")
		w.put(b, 0, "lemma found%s'%d'%d%s(parts': List[Option[%s]], x': %s):", w.mark, i, j, w.params, w.form(p), w.typed(f.shape, inSpec))
		w.put(b, 1, "require len(parts') == %d and parts'[%d] == %s and %s", len(v.fields), j, part, held)
		w.put(b, 1, "ensure at%s'%d'%d%s(%s.fromRecord(%s, parts')) == Ok(x')", w.mark, i, j, w.args, w.form(of), names)
		w.put(b, 1, "decreases size(x'), %s", rank)
		b.WriteString(proof.String())
		w.put(b, 1, "apart%s'%d()", w.mark, i)
		w.put(b, 1, "v' = %s.fromRecord(%s, parts')", w.form(of), names)
		w.put(b, 1, "assert v'.part(%s[%d]) == Ok(parts'[%d])", names, j, j)
		w.put(b, 1, "assert v'.part(%s) == Ok(%s)", inQuotes(f.said), part)
		if f.shape.kind == maybeShape { // one case by itself is easier than both
			w.put(b, 1, "if x' is Some:")
			w.put(b, 2, "assert at%s'%d'%d%s(v') == Ok(x')", w.mark, i, j, w.args)
		}
	}
}

// sound writes a function that has the invariants of the type, and gives its
// name, or nothing if there are none.
func (w *deriver) sound(vs []kept) string {
	always := slices.Clone(w.d.Always)
	if w.impl != nil {
		always = append(always, w.impl.Always...)
	}
	if len(always) == 0 || w.a.read == "" {
		return ""
	}
	if !w.d.Struct {
		w.refuse("it is a choice with an invariant, so it needs methods of its own")
	}
	locals := map[string]string{}
	name := "sound" + w.mark
	for part, b := range []*strings.Builder{&w.others[inSpec], &w.others[inCode]} {
		var params, names []string
		for _, f := range vs[0].fields {
			params, names = append(params, f.local()+": "+w.typed(f.shape, part)), append(names, f.local())
			locals[f.name] = f.local()
		}
		if part == inCode && !w.narrowed(vs[0]) {
			break
		}
		w.put(b, 0, "fn %s%s%s(%s) -> bool:", []string{"", "is"}[part], name, w.params, strings.Join(params, ", "))
		if part == inCode {
			w.put(b, 1, "ensure result == %s(%s)", name, strings.Join(names, ", "))
		}
		w.put(b, 1, "return true")
	}
	w.fill = func(f *fnDecl) {
		if f.Name != name && f.Name != "is"+name {
			return
		}
		var is *core.Expr
		for _, e := range always {
			e = w.ofFields(duplicate(e), locals)
			if is != nil {
				both := node(core.And, e.Pos)
				both.Args = []*core.Expr{is, e}
				e = both
			}
			is = e
		}
		*f.pure, *f.Body[0].Expr = *is, *is // in place, for the promise has it as well
	}
	return name
}

// narrowed says that code for a variant needs functions of its own beside those of
// the promises, because it stores less than these admit.
func (w *deriver) narrowed(v kept) bool {
	return w.d.spec && slices.ContainsFunc(v.fields, func(f keptField) bool { return narrow(f.shape) })
}

// call gives a call of a function of all fields.
func (w *deriver) call(name string, v kept, x func(keptField) string) string {
	var args []string
	for _, f := range v.fields {
		args = append(args, x(f))
	}
	return name + "(" + strings.Join(args, ", ") + ")"
}

// ofFields makes an invariant one of the fields, which are there before the value is.
func (w *deriver) ofFields(e *core.Expr, locals map[string]string) *core.Expr {
	if e == nil {
		return nil
	}
	if e.Kind == core.Field && e.Args[0].Kind == core.Var && e.Args[0].Name == "self" && locals[e.Name] != "" {
		out := node(core.Var, e.Pos)
		out.Name = locals[e.Name]
		return out
	}
	if e.Kind == core.Var && e.Name == "self" {
		w.refuse("its invariant speaks of more than the fields of self, so it needs methods of its own")
	}
	for i, a := range e.Args {
		e.Args[i] = w.ofFields(a, locals)
	}
	for _, a := range e.Arms {
		a.Result, a.Guard = w.ofFields(a.Result, locals), w.ofFields(a.Guard, locals)
	}
	return e
}
