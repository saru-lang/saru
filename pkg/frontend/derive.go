package frontend

import (
	"fmt"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// An interface with "by FORM" asks for what follows from the declaration of a
// type: what a value is in some format, such as JSON, and which value that stands
// for. FORM is the type of what the format has, and its methods say how it holds
// a number, a list, a record or a choice. For each type that implements the
// interface and has none of its functions, the compiler writes them here as text
// of the language, with the proofs of the laws. That goes the way of all other
// text, so nothing rests on this file.

const (
	byWord       = "by"
	encodingPath = "std/encoding"
	jsonPath     = "std/encoding/json"
	mismatchType = "Mismatch"
	// encodingUse names the module whose types say why a value does not fit.
	encodingUse = "encoding'"
)

// form is a type that says how a format holds values.
type form struct {
	mod  *module
	name string
}

// asked says which function of an interface has which part. Those that it does
// not ask for are empty.
type asked struct {
	of          *interfaceDecl
	form        form
	write, read string
	sure, held  string
	back        string
	param       string // of read, as the interface calls it
	// adds and gets write and read the text of the format itself, see straight.go.
	adds, gets string
}

// shape is the type of a field, with other names for types put in place.
type shape struct {
	kind  shapeKind
	most  uint64  // of a whole number that is stored in fewer than 64 bits
	elem  *shape  // of a list, an Option, or the values of a Map
	mod   *module // of a declared type
	name  string
	args  []*shape
	where string // how the program has it, for messages
}

type shapeKind uint8

const (
	wholeShape shapeKind = iota
	truthShape
	floatShape
	bytesShape
	stringShape // the type of the language, which a format without fromString holds as its bytes
	timeShape   // a Time of std::time
	lengthShape // a Duration of it
	listShape
	maybeShape
	tableShape // a Map from strings
	namedShape
	anyShape // a type parameter
)

func (c *checker) derive(order []*module) {
	for _, m := range order {
		m.aliases()
	}
	for _, m := range order {
		for _, d := range m.interfaces {
			if d.by != nil {
				c.asksOf(d)
			}
		}
	}
	for _, m := range order {
		seen := map[string]bool{}
		for _, d := range slices.Concat(m.machine, m.logic) {
			if d.stores || seen[d.Name] {
				continue
			}
			seen[d.Name] = true
			for _, n := range d.implements {
				of := m.interfaceNamed(n.text)
				if of == nil || of.by == nil {
					continue
				}
				c.tried(func() {
					a := c.asksOf(of)
					if !m.has(d, a) {
						if !d.spec && !d.derived && m.holdsMap(d) {
							m.promise(d)
						}
						c.write(m, d, n, a)
					} else if a.gets != "" {
						c.writeByTree(m, d, n, a)
					}
				})
			}
		}
	}
}

// holds says that a value of a declared type may have one of a type somewhere in it.
func (m *module) holds(d *typeDecl, is func(m *module, name string) bool, seen map[*typeDecl]bool) bool {
	if d == nil || seen[d] {
		return false
	}
	seen[d] = true
	var in func(t *core.Type) bool
	in = func(t *core.Type) bool {
		if t == nil {
			return false
		}
		if in(t.Elem) || slices.ContainsFunc(t.Args, in) {
			return true
		}
		if t.Kind != core.Named {
			return false
		}
		of, name := m.reach(t.Name)
		if is(of, name) {
			return true
		}
		inner, _ := of.typeNamed(name)
		return of.holds(inner, is, seen)
	}
	return slices.ContainsFunc(d.types(), in)
}

func (m *module) holdsMap(d *typeDecl) bool {
	return m.holds(d, func(_ *module, name string) bool { return name == mapType }, map[*typeDecl]bool{})
}

func (m *module) holdsItself(d *typeDecl) bool {
	return m.holds(d, func(of *module, name string) bool { return of == m && name == d.Name }, map[*typeDecl]bool{})
}

// promise lets a type of a file with code have a declaration of its own for promises,
// as one of spec.sa has. They see a Map as a list, so what fromJson of json.Coded
// gives there cannot be the value that is stored.
func (m *module) promise(d *typeDecl) {
	logic := &typeDecl{decl: d.decl, TypeDecl: &core.TypeDecl{Pos: d.Pos, Name: d.Name, Struct: d.Struct}, implements: d.implements, clone: d.clone}
	for _, v := range d.Machine {
		logic.Logic = append(logic.Logic, core.Variant{Name: v.Name, Fields: meantFields(v.Fields)})
	}
	m.logic = append(m.logic, logic)
	d.derived = true
}

// reach finds the module and the short name that a name in the text of m means.
func (m *module) reach(name string) (*module, string) {
	if of, rest, ok := strings.Cut(name, "."); ok && m.seen[of] != nil {
		return m.seen[of], rest
	}
	return m, name
}

func (m *module) interfaceNamed(name string) *interfaceDecl {
	of, short := m.reach(name)
	if own := m.ofLanguage(name); own != nil {
		of = own
	}
	for _, d := range of.interfaces {
		if d.name == short {
			return d
		}
	}
	return nil
}

// typeNamed gives the declaration of a type and its impl, if it has one.
func (m *module) typeNamed(name string) (d, impl *typeDecl) {
	for _, x := range slices.Concat(m.logic, m.machine) {
		if x.Name != name {
			continue
		}
		if x.stores {
			impl = x
		} else {
			d = x
		}
	}
	return d, impl
}

// fnNamed gives what is promised of a function, or else its code.
func (m *module) fnNamed(name string) (out *fnDecl) {
	for _, f := range slices.Concat(m.contracts, m.fns) {
		if f.Name == name && (out == nil || out.carries) {
			out = f
		}
	}
	return out
}

// has says whether the program gives a type any of the functions itself.
func (m *module) has(d *typeDecl, a *asked) bool {
	for _, n := range []string{a.write, a.read, a.sure, a.held} {
		if f := m.fnNamed(d.Name + "." + n); n != "" && f != nil && f.Pos.Made == 0 {
			return true
		}
	}
	return false
}

// asksOf finds what an interface asks for by the types of its functions.
func (c *checker) asksOf(d *interfaceDecl) *asked {
	m := d.mod
	a := &asked{of: d}
	a.form.mod, a.form.name = m.reach(d.by.text)
	if of, _ := a.form.mod.typeNamed(a.form.name); of == nil || len(of.params) > 0 {
		core.Fail(d.by.pos, "unknown-type", "by names a declared type without type parameters, whose methods say how a format holds values, and %s is none", d.by.text)
	}
	is := func(t *core.Type) bool {
		if t == nil || t.Kind != core.Named {
			return false
		}
		mod, name := m.reach(t.Name)
		return form{mod, name} == a.form
	}
	self := func(ps []core.Param) bool { return len(ps) == 1 && ps[0].Name == "self" && ps[0].Mode != core.MutRef }
	for _, f := range d.fns {
		part := (*string)(nil)
		switch r := f.Result; {
		case len(f.Params) == 2 && f.Params[1].Mode == core.MutRef && self(f.Params[:1]):
			part = &a.adds
		case len(f.Params) == 3 && f.Params[0].Name != "self":
			part = &a.gets
		case f.Proof && self(f.Params):
			part = &a.back
		case f.Proof || len(f.Params) != 1:
		case self(f.Params) && is(r):
			part = &a.write
		case self(f.Params) && r.Kind == core.Bool:
			part = &a.sure
		case f.Params[0].Name != "self" && is(f.Params[0].Type) && r.Kind == core.Named && r.Name == "Result" && r.Args[0].Name == selfType:
			if mod, name := m.reach(r.Args[1].Name); mod.path == encodingPath && name == mismatchType {
				part, a.param = &a.read, f.Params[0].Name
			}
		}
		if part == nil || *part != "" {
			core.Fail(f.Pos, "derive", "the compiler cannot make %s of %s: by %s, it makes one fn(self) -> %s, one fn(v: %s) -> Result[Self, encoding.Mismatch], one fn(self) -> bool, one ghost fn(self) -> bool and one law of self", f.Name, d.name, d.by.text, d.by.text, d.by.text)
		}
		*part = f.Name
	}
	for _, f := range d.defs {
		if slices.ContainsFunc(d.fns, func(g *fnDecl) bool { return g.Name == f.Name }) {
			continue
		}
		if !self(f.Params) || f.Result.Kind != core.Bool || a.held != "" {
			core.Fail(f.Pos, "derive", "the compiler cannot make %s of %s: the only ghost fn that it makes is one that says of self whether the law holds for it", f.Name, d.name)
		}
		a.held = f.Name
	}
	if a.back != "" && (a.write == "" || a.read == "" || a.held == "") {
		core.Fail(d.pos, "derive", "a law of %s that the compiler proves needs a function that writes, one that reads, and a ghost fn that says for which values the law holds", d.name)
	}
	return a
}

// method gives a function of a form, or nil.
func (f form) method(name string) *fnDecl { return f.mod.fnNamed(f.name + "." + name) }

// of finds the form that a type within the signature of a method of f names.
func (f form) of(t *core.Type) (form, bool) {
	for t != nil {
		if t.Kind == core.Named && len(t.Args) > 0 {
			t = t.Args[0]
		} else if t.Elem != nil {
			t = t.Elem
		} else {
			break
		}
	}
	if t == nil || t.Kind != core.Named {
		return form{}, false
	}
	mod, name := f.mod.reach(t.Name)
	d, _ := mod.typeNamed(name)
	return form{mod, name}, d != nil
}

// inner gives the form of the parts that two methods, of which one writes and one
// reads, take and give. It is nil if the format does not offer them.
func (f form) inner(write string, param int, read string, a *asked) *form {
	var out *form
	see := func(t *core.Type) {
		if of, ok := f.of(t); ok {
			out = &of
		}
	}
	if a.write != "" {
		g := f.method(write)
		if g == nil || len(g.Params) <= param {
			return nil
		}
		see(g.Params[param].Type)
	}
	if a.read != "" {
		g := f.method(read)
		if g == nil {
			return nil
		}
		see(g.Result)
	}
	return out
}

// deriver writes what one type needs for one interface.
type deriver struct {
	c    *checker
	m    *module
	d    *typeDecl // as the type is declared
	impl *typeDecl // how it is stored, if an impl says so
	a    *asked
	at   token
	// params and args are the type parameters of d, as a declaration and a call have them.
	params, args string
	self         string
	mark         string // of the names that are made
	// fill puts the invariants into the function that has them.
	fill    func(*fnDecl)
	helpers map[string]string
	parted  bool // parts' has the parts of the record
	// methods and others are the text for the block of the type and for its file,
	// each for the promises, or else for the code.
	methods, others [2]strings.Builder
}

const (
	inSpec = iota
	inCode
)

func (w *deriver) put(b *strings.Builder, depth int, form string, args ...any) {
	b.WriteString(strings.Repeat("    ", depth))
	fmt.Fprintf(b, form, args...)
	b.WriteByte('\n')
}

func (w *deriver) refuse(form string, args ...any) {
	core.Fail(w.at.pos, "derive", "the compiler cannot make %s for %s: %s", w.at.text, w.d.Name, fmt.Sprintf(form, args...))
}

// module gives the name by which the text at hand can speak of a module.
func (w *deriver) module(m *module) string {
	use := encodingUse
	if m.path != encodingPath {
		use = strings.ReplaceAll(m.path, "/", "'") + "'"
		if use == "'" {
			use = "root'"
		}
	}
	w.m.uses[use], w.m.seen[use] = token{text: m.path, pos: w.at.pos}, m
	return use
}

func (w *deriver) nameOf(m *module, name string) string {
	if m == w.m || m.language {
		return name
	}
	return w.module(m) + "." + name
}

func (w *deriver) form(f form) string { return w.nameOf(f.mod, f.name) }

func (c *checker) write(m *module, d *typeDecl, at token, a *asked) {
	w := c.deriverOf(m, d, at, a)
	if d.alias != nil || d.Machine == nil || w.impl != nil && w.impl.Model != nil {
		w.refuse("its impl stores it in another way than it is declared, so it needs methods of its own")
	}
	w.whole()
	w.parse()
}

func (c *checker) deriverOf(m *module, d *typeDecl, at token, a *asked) *deriver {
	w := &deriver{c: c, m: m, d: d, a: a, at: at, helpers: map[string]string{}}
	w.at.pos = d.pos
	_, w.impl = m.typeNamed(d.Name)
	c.coded++
	w.mark = fmt.Sprintf("'%s'%d", d.Name, c.coded)
	if len(d.params) > 0 {
		var names, whole []string
		for _, p := range d.params {
			names, whole = append(names, p.name), append(whole, p.name)
			sign := ": "
			for _, n := range []*token{p.bound, p.clone} {
				if n != nil {
					whole[len(whole)-1] += sign + n.text
					sign = " + "
				}
			}
		}
		w.args, w.params = "["+strings.Join(names, ", ")+"]", "["+strings.Join(whole, ", ")+"]"
	}
	w.self = d.Name + w.args
	return w
}

// parse reads what was written as text of the module.
func (w *deriver) parse() {
	words := func(text string, part int, spec bool) *parser {
		toks := slices.Clone(scan(w.at.pos.File, text, true, func(Comment) {}))
		for i := range toks {
			w.c.words++
			toks[i].pos = w.at.pos
			toks[i].pos.Made = w.c.words
			if part == inCode {
				toks[i].pos.Made = -w.c.words
			}
		}
		return &parser{toks: toks, src: w.m, spec: spec}
	}
	for part := range w.methods {
		spec := part == inSpec && w.d.spec
		words(w.others[part].String(), part, spec).file()
		if w.fill != nil {
			for _, f := range w.m.fns {
				w.fill(f)
			}
		}
		of, stores := w.d, false
		if part == inCode {
			if stores = true; w.impl != nil {
				of = w.impl
			}
		}
		if w.methods[part].Len() == 0 {
			continue
		}
		p := words(":\n"+w.methods[part].String(), part, spec)
		p.inside(w.d.Name, w.d.params, func() {
			p.block(1, func() { p.member(of, stores) })
		})
	}
}

// shapeOf tells what a field of the type holds.
func (w *deriver) shapeOf(m *module, t *core.Type, by map[string]*shape, where string) *shape {
	out := &shape{where: where}
	switch t.Kind {
	case core.I64:
		out.kind = wholeShape
		return out
	case core.U8, core.U16, core.U32:
		out.kind = wholeShape
		out.most = map[core.TypeKind]uint64{core.U8: 1<<8 - 1, core.U16: 1<<16 - 1, core.U32: 1<<32 - 1}[t.Kind]
		return out
	case core.Bool:
		out.kind = truthShape
		return out
	case core.Float:
		out.kind = floatShape
		return out
	case core.Vec:
		if t.Elem.Kind == core.U8 {
			out.kind = bytesShape
			return out
		}
		out.kind, out.elem = listShape, w.shapeOf(m, t.Elem, by, where)
		return out
	case core.Named:
		if s := by[t.Name]; s != nil {
			out = new(*s)
			out.where = where
			return out
		}
		if t.Name == "Option" && len(t.Args) == 1 {
			out.kind, out.elem = maybeShape, w.shapeOf(m, t.Args[0], by, where)
			return out
		}
		if t.Name == stringType {
			out.kind = stringShape
			return out
		}
		if t.Name == mapType && len(t.Args) == 2 {
			if k := w.shapeOf(m, t.Args[0], by, where); k.kind != stringShape {
				w.refuse("%s is a Map with keys of the type %s, and only a string can be a name in %s; use Map[string, ...]", where, w.typed(k, inSpec), w.a.form.name)
			}
			out.kind, out.elem = tableShape, w.shapeOf(m, t.Args[1], by, where)
			return out
		}
		out.kind = namedShape
		out.mod, out.name = m.reach(t.Name)
		if out.mod.path == timePath && len(t.Args) == 0 {
			switch out.name {
			case momentType:
				out.kind = timeShape
				return out
			case lengthType:
				out.kind = lengthShape
				return out
			}
		}
		for _, a := range t.Args {
			out.args = append(out.args, w.shapeOf(m, a, by, where))
		}
		d, impl := out.mod.typeNamed(out.name)
		if d != nil && d.alias != nil && impl == nil && len(d.params) == len(t.Args) {
			inner := map[string]*shape{}
			for i, p := range d.params {
				inner[p.name] = out.args[i]
			}
			return w.shapeOf(out.mod, d.alias, inner, where)
		}
		return out
	}
	w.refuse("%s is a %s, which no value outside of the program can stand for", where, t)
	return nil
}

// typed writes the type of a shape, as promises or as code that runs have it.
func (w *deriver) typed(s *shape, part int) string {
	switch s.kind {
	case wholeShape:
		if part == inCode {
			if n := map[uint64]string{1<<8 - 1: "u8", 1<<16 - 1: "u16", 1<<32 - 1: "u32"}[s.most]; n != "" {
				return n
			}
		}
		return "int"
	case truthShape:
		return "bool"
	case floatShape:
		return "f64"
	case bytesShape:
		return "bytes"
	case stringShape:
		return stringType
	case listShape:
		return "List[" + w.typed(s.elem, part) + "]"
	case tableShape:
		return mapType + "[" + stringType + ", " + w.typed(s.elem, part) + "]"
	case maybeShape:
		return "Option[" + w.typed(s.elem, part) + "]"
	case anyShape:
		return s.name
	}
	name := w.nameOf(s.mod, s.name)
	if len(s.args) > 0 {
		var args []string
		for _, a := range s.args {
			args = append(args, w.typed(a, part))
		}
		name += "[" + strings.Join(args, ", ") + "]"
	}
	return name
}

// kinds has for each simple shape the methods of a form for it, and what a
// Mismatch says that it wants.
var kinds = map[shapeKind]struct{ name, wanted, what string }{
	wholeShape:  {"Int", "a whole number", "whole numbers"},
	truthShape:  {"Bool", "true or false", "truths"},
	floatShape:  {"Float", "a number", "floats"},
	bytesShape:  {"Bytes", "a text", "texts"},
	stringShape: {"Bytes", "a text", "texts"},
	timeShape:   {"Time", "a time such as 2026-12-23T19:04:05Z", "times"},
	lengthShape: {"Duration", "a length of time such as 1m30s", "lengths of time"},
}

// wordsOfJSON has what JSON calls something that has another name in general.
var wordsOfJSON = map[string]string{"a text": "a string", "a list": "an array", "a record": "an object"}

// wanted gives what a Mismatch says that it wants, in the words of the form.
func (f form) wanted(what string) string {
	if word := wordsOfJSON[what]; word != "" && f.mod.path == jsonPath {
		return word
	}
	return what
}

// kind gives what the methods of a form for a simple shape are called.
func (f form) kind(s *shape) string {
	if f.hasStrings(s) {
		return "String"
	}
	return kinds[s.kind].name
}

// hasStrings says that s is a string and that a form holds it as one. A form that has
// no methods for that holds the bytes, and may hold others that are no text.
func (f form) hasStrings(s *shape) bool {
	return s.kind == stringShape && (f.method("fromString") != nil || f.method("toString") != nil)
}

const insteadOfBytes = "use string, or for bytes that are no text what base64.encode gives of them"

// onlyText says that a form has something for a string and nothing for bytes.
func (f form) onlyText() bool {
	return f.hasStrings(&shape{kind: stringShape}) && f.method("fromBytes") == nil && f.method("toBytes") == nil
}

// needs refuses a shape that a form cannot hold.
func (w *deriver) needs(f form, s *shape, what string, write, read string) {
	if s.kind == bytesShape && f.onlyText() {
		w.refuse("%s is bytes, and %s can hold only text; %s", s.where, f.name, insteadOfBytes)
	}
	for _, n := range []struct {
		asked, name string
	}{{w.a.write, write}, {w.a.read, read}} {
		if n.asked != "" && n.name != "" && f.method(n.name) == nil {
			w.refuse("%s has %s, and %s cannot hold those, because it has no %s", s.where, what, f.name, n.name)
		}
	}
}

// asks finds the interface by which a declared type has the form f, or refuses
// the type if it implements none.
func (w *deriver) asks(f form, s *shape) *asked {
	if f == w.a.form && s.mod == w.m && s.name == w.d.Name {
		return w.a // the type itself, within itself
	}
	fits := func(m *module, name string) *asked {
		if of := m.interfaceNamed(name); of != nil && of.by != nil {
			if a := w.c.asksOf(of); a.form == f && (f != w.a.form || of == w.a.of) {
				for _, n := range [][2]string{{w.a.write, a.write}, {w.a.read, a.read}, {w.a.sure, a.sure}, {w.a.held, a.held}, {w.a.back, a.back}} {
					if n[0] != "" && n[1] == "" {
						return nil
					}
				}
				return a
			}
		}
		return nil
	}
	if s.kind == anyShape {
		for _, p := range w.d.params {
			if p.name != s.name {
				continue
			}
			if p.bound != nil {
				if a := fits(w.m, p.bound.text); a != nil {
					return a
				}
			}
			w.refuse("%s is of any type, so write %s: %s", s.where, s.name, w.wanted(f, s))
		}
	}
	d, impl := s.mod.typeNamed(s.name)
	for _, x := range []*typeDecl{d, impl} {
		if x == nil {
			continue
		}
		for _, n := range x.implements {
			if a := fits(x.mod, n.text); a != nil {
				return a
			}
		}
	}
	w.refuse("%s is a %s, which does not implement %s", s.where, w.said(s), w.wanted(f, s))
	return nil
}

// wanted names the interface that a type needs to stand where the form is f.
func (w *deriver) wanted(f form, s *shape) string {
	if f == w.a.form {
		return w.at.text
	}
	var out []string
	for _, m := range []*module{w.a.of.mod, f.mod} {
		for _, d := range m.interfaces {
			if d.by != nil && w.c.asksOf(d).form == f {
				name := m.path[strings.LastIndexByte(m.path, '/')+1:] + "." + d.name
				if !slices.Contains(out, name) {
					out = append(out, name)
				}
			}
		}
	}
	if len(out) == 0 {
		w.refuse("%s is a %s, and %s can hold only simple values there", s.where, w.said(s), w.a.form.name)
	}
	return strings.Join(out, " or ")
}

// said gives the name of a declared type for a message.
func (w *deriver) said(s *shape) string {
	if s.mod == w.m || s.mod.language {
		return s.name
	}
	return s.mod.path[strings.LastIndexByte(s.mod.path, '/')+1:] + "." + s.name
}

// frail says whether some value of a shape may have nothing that stands for it in
// the format, although it is of the type.
func (w *deriver) frail(f form, s *shape, seen map[string]bool) bool {
	switch s.kind {
	case wholeShape, truthShape, floatShape, bytesShape, stringShape, timeShape, lengthShape:
		return f.method("has"+f.kind(s)) != nil
	case listShape:
		return w.frail(*w.itemsOf(f), s.elem, seen)
	case tableShape:
		return w.frail(*w.membersOf(f), s.elem, seen)
	case maybeShape:
		return w.frail(f, s.elem, seen) || w.empty(f, s.elem)
	case anyShape:
		return true
	}
	d, impl := s.mod.typeNamed(s.name)
	if d == nil || s.mod.has(d, w.asks(f, s)) {
		return true
	}
	key := w.typed(s, inCode)
	if seen[key] {
		return false
	}
	if seen[key] = true; len(seen) > 1000 {
		return true // a type that has ever larger ones of its own kind in it
	}
	of := d
	if impl != nil && !impl.bare {
		of = impl
	}
	params := map[string]*shape{}
	for i, p := range d.params {
		params[p.name] = s.args[i]
	}
	return slices.ContainsFunc(of.Machine, func(v core.Variant) bool {
		return slices.ContainsFunc(v.Fields, func(q core.Param) bool {
			return w.frail(*w.fieldForm(f, d.Struct), w.shapeOf(d.mod, q.Type, params, q.Name), seen)
		})
	})
}

// empty says that a value of a shape may look like None in the format, so that
// an Option of it does not come back.
func (w *deriver) empty(f form, s *shape) bool {
	if s.kind == anyShape {
		return true
	}
	if s.kind != namedShape {
		return false
	}
	d, _ := s.mod.typeNamed(s.name)
	return d == nil || s.mod.has(d, w.asks(f, s))
}
