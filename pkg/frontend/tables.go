package frontend

import (
	"strconv"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// Map and Set are types that the library declares, in std/builtin/map and std/builtin/set. To
// promises, a Map is the list of its entries and a Set the list of its values, so
// the kernel and the verifier know nothing of them. What the language adds is here:
//
//   - the names of the two mean the same in every module,
//   - {k: v} and {x} make one,
//   - "k in m", "len(m)" and "for k, v in m" are for them what they are for lists,
//   - a method such as m.getOr(k, 0) reads the same in promises, where it is found by
//     the type of the entries.

const (
	mapType = "Map"
	setType = "Set"
	mapPath = "std/builtin/map"
	setPath = "std/builtin/set"
	// The module with a Map in the order of its keys, whose name has the module ahead of
	// it, and that with a Deque.
	sortedPath = "std/collections/sorted"
	sortedType = "sorted.Map"
	dequePath  = "std/collections/deque"
	dequeType  = "deque.Deque"
	// tableUse stands, with the name of a type behind it, for its module.
	tableUse = "{"
)

// mapPaths has the modules with a Map. What a method of theirs is in promises is found by the
// type of the entries.
var mapPaths = []string{mapPath, sortedPath}

// tables has the modules that declare the two types.
var tables = map[string]string{mapType: mapPath, setType: setPath}

// tableOf gives the name of the type that a full name begins with, if it is one of
// the two.
func tableOf(name string) string {
	name, _, _ = strings.Cut(name, ".")
	if name = strings.TrimSuffix(name, stored); tables[name] == "" {
		return ""
	}
	return name
}

// is says whether the module at hand is the one of the library with a path.
func (m *module) is(path string) bool {
	return m.path == path || m.path == "" && m.pkg != nil && m.pkg.Path == path
}

func (p *parser) needsTable(t token) {
	if path := tables[t.text]; path != "" && !p.src.hasOwn(t.text) {
		p.src.uses[tableUse+t.text] = token{text: path, pos: t.pos}
	}
}

// braces reads {k: v, ...} or {x, ...}. In Args, each value comes behind its key.
func (p *parser) braces(t token) *core.Expr {
	p.out.apart(p.at - 1)
	e := node(core.Table, t.pos)
	p.at--
	p.list("{", "}", func() {
		at := p.peek()
		e.Args = append(e.Args, p.expr())
		pair := p.is(":")
		switch {
		case p.is("for"):
			core.Fail(p.peek().pos, "syntax", "a Map or a Set is written out in braces, or made in a loop with put or add")
		case e.Name == "":
			if e.Name = setType; pair {
				e.Name = mapType
			}
		case pair != (e.Name == mapType):
			core.Fail(at.pos, "syntax", "in braces, a Map has a colon between each key and its value, and a Set has none")
		}
		if pair {
			p.next()
			e.Args = append(e.Args, p.expr())
		}
	})
	if len(e.Args) == 0 {
		core.Fail(t.pos, "type", "{} could be a Map or a Set, so write Map.new() or Set.new()")
	}
	p.needsTable(token{text: e.Name, pos: t.pos})
	return e
}

// table gives the name of a type that is a Map or a Set in code, and its type
// arguments.
func (c *checker) table(t *core.Type) (string, []*core.Type) {
	if t == nil {
		return "", nil
	}
	if t = seenAs(t); t.Kind != core.Named {
		return "", nil
	}
	m := c.made[t.Name]
	if m.of == nil {
		return "", nil
	}
	return tableOf(m.of.name), m.args
}

// goesOverAll gives the name of what a loop goes over, len counts and in looks into beside a
// list: one of the two, or a Map or a Deque of std::collections.
func (c *checker) goesOverAll(t *core.Type) string {
	if name, _ := c.table(t); name != "" || t == nil {
		return name
	}
	if t = seenAs(t); t.Kind != core.Named {
		return ""
	}
	for name, path := range map[string]string{sortedType: sortedPath, dequeType: dequePath} {
		_, short, _ := strings.Cut(name, ".")
		if m := c.mods[path]; m != nil && c.made[t.Name].of != nil && c.made[t.Name].of == c.types[m.full(short)+stored] {
			return name
		}
	}
	return ""
}

// entriesOf gives the types of the keys and the values if t is a list of the entries
// of a Map, which is what a Map is in promises.
func (c *checker) entriesOf(t *core.Type) []*core.Type { return c.entriesIn(mapPath, t) }

// entriesIn does it for the Map of the module at a path.
func (c *checker) entriesIn(path string, t *core.Type) []*core.Type {
	mod := c.mods[path]
	if mod == nil || t == nil || !t.IsSeq() || t.Elem.Kind != core.Named {
		return nil
	}
	if m := c.made[t.Elem.Name]; m.of != nil && m.of == c.types[mod.full("Entry")] {
		return m.args
	}
	return nil
}

// entriesOfAny does it for every Map, and gives the module that says what promises know of it.
func (c *checker) entriesOfAny(t *core.Type) (*module, []*core.Type) {
	for _, path := range mapPaths {
		if args := c.entriesIn(path, t); args != nil {
			return c.mods[path], args
		}
	}
	return nil, nil
}

// mapOf gives the type that a Map is in promises.
func (c *checker) mapOf(pos core.Pos, args []*core.Type) *core.Type {
	entry := c.types[c.mods[mapPath].full("Entry")]
	return &core.Type{Kind: core.List, Elem: c.instance(pos, entry, args, false)}
}

// writtenTable gives a Map or a Set that is written out. In promises, it is the list
// of its entries or values. Code makes one of that list, by a function that requires
// that nothing is there twice.
func (c *checker) writtenTable(e *core.Expr, want *core.Type, machine bool) *core.Expr {
	c.twice(e, machine)
	columns := 1
	if e.Name == mapType {
		columns = 2
	}
	mod := c.mods[tables[e.Name]]
	var args []*core.Type
	if name, of := c.table(want); machine && name == e.Name {
		args = of
	} else if !machine && want != nil && want.IsSeq() {
		if args = c.entriesOf(want); e.Name == setType {
			args = []*core.Type{want.Elem}
		}
	}
	for i := len(args); i < columns; i++ {
		var column []*core.Expr
		for k := i; k < len(e.Args); k += columns {
			column = append(column, e.Args[k])
		}
		args = append(args, c.columnType(column, machine))
	}
	for i, a := range e.Args {
		if machine && a.Kind == core.Text && isString(args[i%columns]) {
			a.Index = bareText // a proof sees the text itself, and no name for it
		}
	}
	items, elem := node(core.ListOf, e.Pos, e.Args...), args[0]
	if e.Name == mapType {
		elem = c.instance(e.Pos, c.types[mod.full("Entry")], args, machine)
		items.Args = nil
		for i := 0; i < len(e.Args); i += columns {
			entry := node(core.Call, e.Args[i].Pos, e.Args[i], e.Args[i+1])
			entry.Name, entry.Index = mod.full("Entry"), spelled
			items.Args = append(items.Args, entry)
		}
	}
	if !machine {
		return c.ghost(items, &core.Type{Kind: core.List, Elem: elem})
	}
	out := node(core.Call, e.Pos, items)
	from, asks := "fromUnique", "the values of this Set are all different"
	if e.Name == mapType {
		from, asks = "from", "the keys of this Map are all different"
	}
	of := c.fn(c.methodOf(c.types[e.Name+stored], from), args)
	of.Asks = asks
	out.Name, out.Index = of.Name, resolved
	return c.value(out, nil)
}

// columnType finds the type of the keys or the values that are written out.
func (c *checker) columnType(es []*core.Expr, machine bool) *core.Type {
	if t := c.followsAll(es, machine); t != nil {
		return c.ofItsOwn(t)
	}
	var bad *core.Diagnostic
	for _, e := range es { // the type of None or [] is known by another one
		t, wrong := c.attempt(duplicate(e), machine)
		if wrong == nil {
			if !machine {
				return c.stands(t)
			}
			return c.ofItsOwn(t)
		}
		if bad == nil {
			bad = wrong
		}
	}
	panic(bad)
}

// ofItsOwn gives the type of a value of its own for what may be a view.
func (c *checker) ofItsOwn(t *core.Type) *core.Type {
	switch t = seenAs(t); {
	case t.Kind == core.Slice:
		return &core.Type{Kind: core.Vec, Elem: t.Elem}
	case t.Narrow() > 0:
		return word64
	}
	return t
}

// twice refuses a key that is seen to be there twice.
func (c *checker) twice(e *core.Expr, machine bool) {
	step := 1
	if e.Name == mapType {
		step = 2
	}
	seen := map[string]bool{}
	for i := 0; i < len(e.Args); i += step {
		key := duplicate(e.Args[i])
		if k := key.Kind; k == core.Var || k == core.Field {
			c.named(key, machine)
		}
		says := spelling(key)
		if says != "" && seen[says] {
			what := "this key is there twice, and a Map has one value for each"
			if e.Name == setType {
				what = "this value is there twice, and a Set has each once"
			}
			core.Fail(e.Args[i].Pos, "duplicate", "%s", what)
		}
		seen[says] = true
	}
}

// spelling gives one text for expressions that are seen to have one value, or none.
func spelling(e *core.Expr) string {
	out := strconv.Itoa(int(e.Kind)) + " " + strconv.Quote(e.Name)
	switch e.Kind {
	case core.Num, core.Real:
		return "0 " + e.Num.String()
	case core.Truth, core.Text, core.Var:
		return out
	case core.Neg, core.Field, core.ListOf, core.Call:
		if len(e.Arms)+len(e.Targs) > 0 || e.Kind == core.Call && !capital(e.Name[strings.LastIndexByte(e.Name, '.')+1:]) {
			return "" // a function may give another value each time
		}
	default:
		return ""
	}
	for _, a := range e.Args {
		is := spelling(a)
		if is == "" {
			return ""
		}
		out += "(" + is + ")"
	}
	return out
}

// member is the name of an element in what the parser makes of "x in xs".
const member = "each'0"

// hasIn gives the call that "k in m" is in code, or nil if m is no Map or Set that
// has a place of its own.
func (c *checker) hasIn(e *core.Expr) *core.Expr {
	if e.Kind != core.Any || e.Name != member || c.mods[mapPath] == nil && c.mods[sortedPath] == nil {
		return nil
	}
	if of := e.Args[0]; of.Kind == core.Table && of.Name == setType {
		c.twice(of, true)
		of.Kind, of.Name = core.ListOf, "" // to look at each is faster than to make a Set
		return nil
	}
	t, _ := c.attempt(duplicate(e.Args[0]), true)
	if name := c.goesOverAll(t); name == "" || name == dequeType {
		return nil
	}
	out := node(core.Method, e.Pos, e.Args[0], e.Args[1].Args[1])
	out.Name = "has"
	return out
}

// hasMeans gives the call that it is in promises, where m was checked. An entry may
// be in the list of entries as well, and that is no key.
func (c *checker) hasMeans(e *core.Expr) *core.Expr {
	if e.Name != member {
		return nil
	}
	mod, args := c.entriesOfAny(e.Args[0].Type)
	if args == nil {
		return nil
	}
	key := e.Args[1].Args[1]
	if t, bad := c.attempt(duplicate(key), false); bad == nil && core.Same(c.stands(t), e.Args[0].Type.Elem) {
		return nil
	}
	d := c.def(c.defs[mod.full("has")], args)
	c.spoken(e, d)
	out := built(core.Call, e, boolean, e.Args[0], c.ghost(key, d.Params[1].Type))
	out.Name, out.Index = d.Name, resolved
	return out
}

// tableMeans has the methods of a Map that promises know.
var tableMeans = map[string]bool{"get": true, "getOr": true, "has": true, "put": true, "remove": true}

// meansOfTable gives the call that a method of a Map is in promises: the function of
// its home with its name, which takes the Map and gives what it is then.
func (c *checker) meansOfTable(e *core.Expr, t *core.Type) bool {
	mod, args := c.entriesOfAny(c.stands(t))
	if args == nil {
		return false
	}
	if !tableMeans[e.Name] {
		return false
	}
	c.here = e.Pos
	d := c.defs[mod.full(e.Name)]
	ordered(e, d.Params)
	e.Kind, e.Name, e.Index = core.Call, c.def(d, args).Name, resolved
	return true
}

// overTable makes a loop over a Map or a Set one that goes over places.
//
//	for i, k, v in m:    for i, x in s:
//
// is
//
//	for i, entry in m.entries():    while i < s.len():
//	    k = entry.key                   x = s.at(i)
//	    v = entry.value                 ...
//
// where i may be left out. One of std::collections is gone over like a Set, and an entry
// of its Map gives the key and the value.
func (c *checker) overTable(s *core.Stmt, name string) {
	c.taken[listed]++
	n := strconv.Itoa(c.taken[listed])
	pos, x := s.Expr.Pos, s.Arms[0]
	v := func(name string) *core.Expr { return variableAt(pos, name) }
	call := func(name string, args ...*core.Expr) *core.Expr {
		e := node(core.Method, pos, args...)
		e.Name = name
		return e
	}
	let := func(name string, mut bool, t *core.Type, e *core.Expr) *core.Stmt {
		return &core.Stmt{Kind: core.Let, Pos: x.Pos, Name: name, Mut: mut, Type: t, Expr: e}
	}
	var out []*core.Stmt
	from := s.Expr
	switch from.Kind {
	case core.Var, core.Field, core.Index:
	default: // it has no owner yet
		out = append(out, let(".made"+n, false, nil, from))
		from = v(".made" + n)
	}
	parts := 1
	if name == mapType || name == sortedType {
		parts = 2
	}
	if len(x.Binds) < parts {
		core.Fail(x.Pos, "syntax", "a Map gives a key and its value, as in for k, v in m; _ stands for one that is not needed")
	}
	at := unwanted
	if len(x.Binds) > parts {
		at = x.Binds[0]
	}
	binds := x.Binds[len(x.Binds)-parts:]
	loop := *s
	*s = core.Stmt{Kind: core.Block, Pos: s.Pos}
	entry := binds[0]
	if parts == 2 {
		entry = ".entry" + n
		var first []*core.Stmt
		for i, field := range []string{"key", "value"} {
			if binds[i] == unwanted {
				continue
			}
			e := node(core.Field, pos, v(entry))
			e.Name = field
			show := let(binds[i], false, nil, e)
			show.Shows = true
			first = append(first, show)
		}
		if len(first) == 0 {
			entry = unwanted
		}
		loop.Then = append(first, loop.Then...)
	}
	if name == mapType {
		loop.Expr = call("entries", from)
		loop.Arms = []*core.Arm{{Pos: x.Pos, Binds: []string{at, entry}}}
		s.Then = append(out, &loop)
		c.stmt(s)
		return
	}
	set, end := listed+n, ".end"+n
	if at == unwanted {
		at = ".at" + n
	}
	over := let(set, false, nil, from)
	over.Shows = true
	if entry != unwanted {
		loop.Then = append([]*core.Stmt{let(entry, false, nil, call("at", v(set), v(at)))}, loop.Then...)
	}
	c.places(&loop, at, end)
	word := kind(core.I64)
	s.Then = append(out, over, let(at, true, word, number(pos, 0)), let(end, false, word, call("len", v(set))), &loop)
	c.stmt(s)
}

// noTable refuses three names in a loop over anything but a Map.
func noTable(x *core.Arm) {
	if len(x.Binds) == 3 {
		core.Fail(x.Pos, "syntax", "three names are for a Map, which gives the place, the key and the value, as in for i, k, v in m")
	}
}

// noElements says what to write in the place of m[k], which would leave open what a
// key that is not there gives.
func (c *checker) noElements(pos core.Pos, t *core.Type) {
	switch name, _ := c.table(t); name {
	case mapType:
		core.Fail(pos, "type", "a Map has no m[k], because k may be missing: write m.get(k), which gives an Option, or m.getOr(k, missing)")
	case setType:
		core.Fail(pos, "type", "a Set has no s[i]: write s.at(i), or for i, x in s to go over all")
	}
}

// oldTable refuses the names that the two types had when they needed a use line.
func (c *checker) oldTable(m *module, name string) {
	if of, _, _ := strings.Cut(name, "."); m != c.at.mod && tables[of] != "" && m.is(tables[of]) {
		core.Fail(c.here, "unknown-type", "%s is known without its module: write %s; saru fmt does it by itself", of, of)
	}
}

// mayDeclare says whether a module may give a name to a type of its own. The names of
// the two are for their own modules, and for whoever only looks at the form.
func (m *module) mayDeclare(name string) bool {
	return m.form || tables[name] == "" || m.is(tables[name]) || m.hasOwn(name)
}

// hasOwn says that the module has a type of its own under a name that is one of the
// language elsewhere, as std::collections::sorted has a Map.
func (m *module) hasOwn(name string) bool { return name == mapType && m.is(sortedPath) }
