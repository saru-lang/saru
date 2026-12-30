package toolchain

import (
	"fmt"
	"math"
	"math/bits"
	"math/rand"
	"slices"
	"strconv"
	"strings"
	"unicode/utf8"
)

// What a program of known_test.go is made of: types, constants, and functions with all kinds of
// statements. A variable is used only where the language allows it: not after it moved, and not
// changed while something looks into it.

type knowing struct {
	*rand.Rand
	ids      int
	types    []*knownType
	local    []*knownType // that variables have
	consts   []*knownVar
	scope    []*knownVar
	routines []*knownRoutine
	here     *knownBlock
	sink     *knownVar
	gives    *knownType // what the function at hand gives, or nil
	loud     bool
	loops    int
	deep     int
	left     int // statements to come
	stays    bool
	inline   int  // within so many expressions that cannot copy
	counts   bool // it has mostly arithmetic with words
	indexes  int  // within so many of them
	itself   *knownRoutine
	feeds    map[*knownType]bool
	defaults map[*knownType]*knownVar // what stands for an element that is not there
}

var (
	knownInt  = &knownType{form: "int", name: "int"}
	knownBool = &knownType{form: "bool", name: "bool"}
	knownU64  = &knownType{form: "int", name: "u64", bits: 64}
)

func (g *knowing) typeOf(t *knownType) *knownType {
	for _, old := range g.types {
		if old.name == t.name {
			return old
		}
	}
	t.id = len(g.types)
	g.types = append(g.types, t)
	return t
}

func (g *knowing) with(form string, of ...*knownType) *knownType {
	var names []string
	lone := false
	for _, t := range of {
		names, lone = append(names, t.name), lone || t.lone
	}
	t := &knownType{form: form, name: form + "[" + strings.Join(names, ", ") + "]", of: of, lone: lone}
	switch form {
	case "Option":
		t.form, t.cases = "cases", []knownCase{{"Some", []string{"value"}, of}, {"None", nil, nil}}
	case "Result":
		t.form, t.cases = "cases", []knownCase{{"Ok", []string{"value"}, of[:1]}, {"Err", []string{"why"}, of[1:]}}
	case "Both":
		t.form, t.cases = "cases", []knownCase{{"Both", []string{"a", "b"}, of}}
	}
	return g.typeOf(t)
}

func (g *knowing) id() int { g.ids++; return g.ids }

func (g *knowing) variable(t *knownType) *knownVar { return &knownVar{id: g.id(), t: t} }

func (g *knowing) node(t *knownType, say func(w *knownWriter, x *expr) string, run func(f *frame, x *expr) any, args ...*expr) *expr {
	return &expr{id: g.id(), t: t, args: args, say: say, run: run}
}

// strict has all of its parts computed before it.
func (g *knowing) strict(t *knownType, format string, do func(a []any) any, args ...*expr) *expr {
	return g.node(t, func(w *knownWriter, x *expr) string {
		var parts []any
		for _, a := range w.all(x.args) {
			parts = append(parts, a)
		}
		return fmt.Sprintf(format, parts...)
	}, func(f *frame, x *expr) any {
		a := make([]any, len(x.args))
		for i, of := range x.args {
			a[i] = f.of(of)
		}
		v := do(a)
		if v == nil {
			panic(trapped{x: x})
		}
		return v
	}, args...)
}

func (g *knowing) literal(t *knownType, text string, v any) *expr {
	return g.node(t, func(*knownWriter, *expr) string { return text }, func(*frame, *expr) any { return v })
}

func (g *knowing) read(v *knownVar) *expr {
	x := g.node(v.t, func(w *knownWriter, x *expr) string { return w.nameOf(x.v) }, func(f *frame, x *expr) any {
		if x.v.constant != nil {
			return x.v.constant
		}
		return f.vars[x.v]
	})
	x.v, x.place = v, true
	return x
}

// own gives a value that can move, of what only looks at one.
func (g *knowing) own(x *expr) *expr {
	if !x.place || x.t.isPlain() {
		return x
	}
	return g.strict(x.t, "%s.clone()", func(a []any) any { return a[0] }, x)
}

// some gives a variable in reach.
func (g *knowing) some(fits func(v *knownVar) bool) *knownVar {
	var fit []*knownVar
	for _, v := range g.scope {
		if fits(v) {
			fit = append(fit, v)
		}
	}
	if len(fit) == 0 {
		return nil
	}
	if g.Intn(2) == 0 { // one of the last
		fit = fit[len(fit)*2/3:]
	}
	return pickOf(g, fit...)
}

func (g *knowing) field(x *expr, i int) *expr {
	c := x.t.cases[0]
	out := g.strict(c.of[i], "%s."+c.fields[i], func(a []any) any { return a[0].(*tagged).parts[i] }, x)
	out.place = true
	out.put = func(_ *frame, whole, part any) any {
		parts := slices.Clone(whole.(*tagged).parts)
		parts[i] = part
		return &tagged{whole.(*tagged).tag, parts}
	}
	return out
}

func (g *knowing) shared(x *expr) *expr {
	out := g.strict(x.t.of[0], "%s.value", func(a []any) any { return a[0] }, x)
	out.place, out.put = true, func(_ *frame, _, part any) any { return part }
	return out
}

func elementType(t *knownType) *knownType {
	if t.form == "bytes" {
		return knownByte
	}
	return t.of[0]
}

var knownByte = &knownType{form: "int", name: "u8", bits: 8}

// at reads an element. Where there is none, a value that stands for it is taken.
func (g *knowing) at(x, i *expr) *expr {
	t := elementType(x.t)
	out := g.strict(t, "%s[%s]", func(a []any) any {
		xs, i := elements(a[0]), a[1].(int64)
		if i < 0 || i >= int64(len(xs)) {
			return nil
		}
		return xs[i]
	}, x, i)
	out.place = true
	var other *expr
	if t.isPlain() {
		other = g.scalar(t)
	}
	out.mend = func() *expr {
		if !t.isPlain() {
			if g.defaults[t] == nil {
				g.defaults[t] = g.constant(t, fmt.Sprintf("default%d", t.id), 1)
			}
			return g.read(g.defaults[t])
		}
		return g.node(t, func(w *knownWriter, x *expr) string {
			a := w.all(x.args)
			return fmt.Sprintf("(%s[%s] if 0 <= %[2]s < len(%[1]s) else %[3]s)", a[0], a[1], a[2])
		}, func(f *frame, x *expr) any {
			xs, i := elements(f.of(x.args[0])), f.of(x.args[1]).(int64)
			if i < 0 || i >= int64(len(xs)) {
				return f.of(x.args[2])
			}
			return xs[i]
		}, x, i, other)
	}
	out.put = func(f *frame, whole, part any) any {
		xs := slices.Clone(elements(whole))
		xs[f.of(i).(int64)] = part
		return listOf(x.t, xs)
	}
	return out
}

func (g *knowing) isList(t *knownType) bool { return t.form == "List" || t.form == "bytes" }

// place finds something of a type in a variable, or nil. With changes it can be changed, and its
// indexes are looked at before.
func (g *knowing) place(t *knownType, changes bool) *expr {
	for range 6 {
		v := g.some(func(v *knownVar) bool {
			return (!changes || v.mut && v.frozen == 0) && leadsTo(v.t, t, 3)
		})
		if v == nil {
			return nil
		}
		x := g.read(v)
		for range 4 {
			if x.t == t && (g.Intn(3) > 0 || !reaches(x.t, t)) {
				return x
			}
			switch {
			case x.t.isRecord():
				var fit []int
				for i, of := range x.t.cases[0].of {
					if leadsTo(of, t, 2) {
						fit = append(fit, i)
					}
				}
				if len(fit) == 0 {
					break
				}
				x = g.field(x, pickOf(g, fit...))
				continue
			case x.t.form == "Shared" && leadsTo(x.t.of[0], t, 2) && (!changes || !hasShared(x.t.of[0])):
				x = g.shared(x)
				continue
			case g.isList(x.t) && leadsTo(elementType(x.t), t, 2) && !elementType(x.t).lone && !hasForm(x.t, "Map", "Set", "Shared"):
				x = g.at(x, g.index())
				if changes {
					x.mend = nil
				}
				continue
			}
			break
		}
		if x.t == t {
			return x
		}
	}
	return nil
}

func hasShared(t *knownType) bool { return hasForm(t, "Shared") }

func reaches(t, of *knownType) bool {
	return t.form == "List" && leadsTo(t.of[0], of, 2) || t.isRecord() && slices.ContainsFunc(t.cases[0].of, func(t *knownType) bool { return leadsTo(t, of, 2) })
}

// leadsTo says that a value has one of another type that a path of fields and indexes leads to.
func leadsTo(t, of *knownType, deep int) bool {
	return t == of || deep > 0 && (t.isRecord() && slices.ContainsFunc(t.cases[0].of, func(t *knownType) bool { return leadsTo(t, of, deep-1) }) ||
		(t.form == "List" || t.form == "Shared") && leadsTo(t.of[0], of, deep-1) || t.form == "bytes" && of == knownByte)
}

// index is a small number, or any. Where it is itself read by an index, that is a small one.
func (g *knowing) index() *expr {
	if g.indexes > 0 || g.Intn(3) == 0 {
		if v := g.some(func(v *knownVar) bool { return v.t == knownInt }); v != nil && g.Intn(2) == 0 {
			return g.read(v)
		}
		n := int64(g.Intn(4))
		return g.literal(knownInt, strconv.FormatInt(n, 10), n)
	}
	g.indexes++
	defer func() { g.indexes-- }()
	return g.number(1)
}

func rootOf(x *expr) *expr {
	for x.v == nil {
		x = x.args[0]
	}
	return x
}

// look gives something of a type that is only read.
func (g *knowing) look(t *knownType, depth int) *expr {
	if g.Intn(6) > 0 {
		if x := g.place(t, false); x != nil {
			return x
		}
	}
	if t.form == "string" || t.form == "bytes" {
		s := pickOf(g, knownStrings...)
		return g.literal(t, strconv.Quote(s), s)
	}
	return g.value(t, depth)
}

var (
	knownStrings = []string{"", "a", "desc", "é", "漢é", "a😀b,漢", " x  y ", "0123456789 and more than fits in a register, or two"}
	knownInts    = []int64{0, 1, 2, 3, 5, 7, 8, 10, 31, 63, 64, 100, 127, 128, 255, 256, 999, 65535, 65536, 1<<31 - 1, 1 << 31, 1<<32 - 1, 1 << 32, 1<<53 + 1, math.MaxInt64, -1, -2, -7, -128, -1000, -1 << 31, math.MinInt64}
	knownWords   = []uint64{0, 1, 3, 255, 0x7f, 0xffffffff, 0x100000000, 0x9e3779b97f4a7c15, 1 << 63, 1<<63 - 1, math.MaxUint64, 0xff00ff00ff00ff00}
	knownFloats  = []string{"0.0", "-0.0", "1.0", "1.5", "-2.5", "0.1", "3.0", "1e300", "-7.25", "1e-300", "4503599627370497.5", "2.0"}
)

func (g *knowing) scalar(t *knownType) *expr {
	switch t.form {
	case "bool":
		b := g.Intn(2) == 0
		return g.literal(t, strconv.FormatBool(b), b)
	case "f64":
		s := pickOf(g, knownFloats...)
		x, _ := strconv.ParseFloat(s, 64)
		if s == "-0.0" {
			x = math.Copysign(0, -1)
		}
		return g.literal(t, s, x)
	case "char":
		c := pickOf(g, 'a', 'z', ',', 'é', '漢', '😀', '0')
		return g.literal(t, "'"+string(c)+"'", c).loosely()
	}
	if t.bits == 64 {
		n := pickOf(g, knownWords...)
		return g.literal(t, strconv.FormatUint(n, 10), n)
	}
	n := pickOf(g, knownInts[:12]...)
	if g.Intn(5) == 0 {
		n = pickOf(g, knownInts...)
	}
	if t.bits > 0 {
		n = mod(n, 1<<t.bits)
	}
	if n == math.MinInt64 { // which has no digits: they are too large before the sign
		return g.literal(t, "(-9223372036854775807 - 1)", n)
	}
	return g.literal(t, strconv.FormatInt(n, 10), n)
}

// closed gives a value that no variable is needed for.
func (g *knowing) closed(t *knownType, depth int) *expr {
	some := func(of *knownType, n int) (out []*expr) {
		for range n {
			out = append(out, g.closed(of, depth-1))
		}
		return out
	}
	switch t.form {
	case "int", "f64", "bool", "char":
		return g.scalar(t)
	case "string", "bytes":
		s := pickOf(g, knownStrings...)
		x := g.literal(t, strconv.Quote(s)+".clone()", s)
		x.loose = t.form == "bytes"
		return x
	case "List":
		return g.listed(t, some(t.of[0], g.Intn(1+3*max(min(depth, 1), 0))))
	case "Map", "Set":
		if g.inline > 0 {
			depth = -1
		}
		return g.braces(t, depth)
	case "Shared":
		return g.strict(t, "Shared.new(%s)", first, g.closed(t.of[0], depth)).loosely()
	case "fn":
		return g.lambda(t, true)
	case "Seen":
		return g.leaf(t, g.scalar(knownInt))
	}
	fit := t.cases
	at := g.Intn(len(fit))
	if depth <= 0 { // the one with the least in it
		for i, c := range fit {
			if len(c.of) < len(fit[at].of) {
				at = i
			}
		}
	}
	var args []*expr
	for _, of := range fit[at].of {
		args = append(args, g.closed(of, depth-1))
	}
	return g.construct(t, at, args)
}

func first(a []any) any { return a[0] }

func (g *knowing) leaf(t *knownType, n *expr) *expr {
	return g.strict(t, "Leaf(%s)", func(a []any) any { return &tagged{0, a} }, n).loosely()
}

func (g *knowing) construct(t *knownType, at int, args []*expr) *expr {
	c := t.cases[at]
	if len(args) == 0 {
		return g.literal(t, c.name, &tagged{tag: at}).loosely()
	}
	return g.strict(t, c.name+"("+strings.Join(slices.Repeat([]string{"%s"}, len(args)), ", ")+")", func(a []any) any {
		v := &tagged{tag: at, parts: a}
		if t.name == "Tree" && v.size() > 300 { // one that doubles in each round has no end
			panic(knownTooLong{})
		}
		return v
	}, args...).loosely()
}

func (x *expr) loosely() *expr {
	x.loose = true
	return x
}

func (g *knowing) listed(t *knownType, xs []*expr) *expr {
	return g.strict(t, "["+strings.Join(slices.Repeat([]string{"%s"}, len(xs)), ", ")+"]", func(a []any) any { return listOf(t, a) }, xs...).loosely()
}

// braces writes a map or a set with keys that differ.
func (g *knowing) braces(t *knownType, depth int) *expr {
	n := g.Intn(4)
	if n == 0 || depth < 0 {
		var v any = []any{}
		if t.form == "Map" {
			v = &table{}
		}
		return g.literal(t, t.form+".new()", v).loosely()
	}
	var keys, args []*expr
	var known []any
	for range n {
		k := g.closed(t.of[0], 0)
		v := k.run(&frame{left: new(int)}, k)
		if indexOfSame(known, v) >= 0 {
			continue
		}
		known, keys = append(known, v), append(keys, k)
	}
	var says []string
	for _, k := range keys {
		args = append(args, k)
		says = append(says, "%s")
		if t.form == "Map" {
			args, says[len(says)-1] = append(args, g.closed(t.of[1], depth-1)), "%s: %s"
		}
	}
	x := g.strict(t, "", func(a []any) any {
		if t.form == "Set" {
			return a
		}
		out := &table{}
		for i := 0; i < len(a); i += 2 {
			out.keys, out.values = append(out.keys, a[i]), append(out.values, a[i+1])
		}
		return out
	}, args...)
	x.say = func(w *knownWriter, x *expr) string {
		all := w.all(x.args)
		if w.bare == x { // the only place where the braces know what they are
			var parts []any
			for _, a := range all {
				parts = append(parts, a)
			}
			return fmt.Sprintf("{"+strings.Join(says, ", ")+"}", parts...)
		}
		if t.form == "Set" {
			return fmt.Sprintf("made%d([%s])", t.id, strings.Join(all, ", "))
		}
		var keys, values []string
		for i := 0; i < len(all); i += 2 {
			keys, values = append(keys, all[i]), append(values, all[i+1])
		}
		return fmt.Sprintf("made%d([%s], [%s])", t.id, strings.Join(keys, ", "), strings.Join(values, ", "))
	}
	return x
}

// lambda writes a nameless function from int to int that is kept, with copies of what it reads.
func (g *knowing) lambda(t *knownType, isClosed bool) *expr {
	n := g.variable(knownInt)
	was := g.scope
	g.scope = nil
	if !isClosed {
		for _, v := range was {
			if v.t.isPlain() && !v.mut && v.constant == nil {
				g.scope = append(g.scope, v)
			}
		}
	}
	g.scope = append(g.scope, n)
	g.inline++
	body := g.number(2)
	g.inline--
	g.scope = was
	x := g.node(t, func(w *knownWriter, x *expr) string {
		defer func(was bool) { w.apart = was }(w.apart)
		w.apart = true
		return w.binding(x.binds, func(names []string) string { return "fn(" + names[0] + ") = " + w.of(x.args[0]) })
	}, func(f *frame, x *expr) any {
		kept := &frame{vars: map[*knownVar]any{}, left: f.left}
		for v, of := range f.vars {
			kept.vars[v] = of
		}
		return knownFn(func(n any) any {
			kept.vars[x.binds[0]] = n
			return kept.of(x.args[0])
		})
	}, body)
	x.binds = []*knownVar{n}
	return x
}

// value gives one that can move to where it is wanted.
func (g *knowing) value(t *knownType, depth int) *expr {
	if depth > 0 && g.Intn(5) == 0 {
		if x := g.call(t); x != nil {
			return x
		}
	}
	if depth > 0 && !t.lone && g.Intn(12) == 0 && (g.inline == 0 || !hasForm(t, "Map", "Set")) {
		return g.eitherOf(t, depth)
	}
	if depth > 0 && g.Intn(20) == 0 {
		return g.strict(t, "same(%s)", first, g.value(t, depth-1)).loosely()
	}
	if depth > 0 && !t.lone && g.inline == 0 && g.Intn(12) == 0 {
		// A function for any type gives the last element.
		if xs := g.place(g.with("List", t), false); xs != nil && t != knownByte {
			if other := g.place(t, false); other != nil {
				return g.strict(t, "lastOr(%s, %s)", func(a []any) any {
					if xs := a[0].([]any); len(xs) > 0 {
						return xs[len(xs)-1]
					}
					return a[1]
				}, xs, other)
			}
		}
	}
	switch t.form {
	case "int":
		return g.numberOf(t, depth)
	case "bool":
		return g.truth(depth)
	case "f64":
		return g.float(depth)
	case "char":
		if x := g.place(t, false); x != nil && g.Intn(4) > 0 {
			return x
		}
		return g.scalar(t)
	}
	if !t.lone && g.Intn(5) < 2 {
		if x := g.place(t, false); x != nil {
			return g.own(x)
		}
	}
	if depth <= 0 {
		return g.closed(t, 1)
	}
	switch t.form {
	case "string":
		return g.text(depth)
	case "bytes", "List":
		return g.list(t, depth)
	case "Shared":
		return g.strict(t, "Shared.new(%s)", first, g.value(t.of[0], depth-1)).loosely()
	case "Set":
		if g.Intn(2) == 0 && g.inline == 0 {
			return g.strict(t, "Set.from(%s)", func(a []any) any {
				out := []any{}
				for _, x := range elements(a[0]) {
					if indexOfSame(out, x) < 0 {
						out = append(out, x)
					}
				}
				return out
			}, g.value(g.with("List", t.of[0]), depth-1)).loosely()
		}
		return g.closed(t, 1)
	case "Map":
		return g.closed(t, 1)
	case "fn":
		return g.lambda(t, false)
	case "Seen":
		if g.Intn(2) == 0 {
			return g.strict(t, "Many(%s)", func(a []any) any { return &tagged{1, a} }, g.value(g.with("List", knownInt), depth-1)).loosely()
		}
		return g.leaf(t, g.numberOf(knownInt, depth-1))
	}
	if t.isRecord() && !t.lone && g.Intn(3) == 0 {
		if x := g.place(t, false); x != nil {
			i := g.Intn(len(t.cases[0].of))
			return g.strict(t, "%s.with("+t.cases[0].fields[i]+" = %s)", func(a []any) any {
				parts := slices.Clone(a[0].(*tagged).parts)
				parts[i] = a[1]
				return &tagged{0, parts}
			}, g.own(x), g.value(t.cases[0].of[i], depth-1))
		}
	}
	at := g.Intn(len(t.cases))
	var args []*expr
	for _, of := range t.cases[at].of {
		args = append(args, g.value(of, depth-1))
	}
	return g.construct(t, at, args)
}

func (g *knowing) list(t *knownType, depth int) *expr {
	of := elementType(t)
	way := g.Intn(7)
	if way < 3 && hasForm(of, "Map", "Set") { // no list with for makes one
		way = 6
	}
	switch way {
	case 0, 1, 2:
		return g.each(t, depth)
	case 3:
		if xs := g.place(t, false); xs != nil && !t.lone {
			x := g.slice(xs)
			return g.strict(t, "%s.clone()", first, x)
		}
	case 4:
		if t.form == "bytes" {
			if s := g.place(g.typeNamed("string"), false); s != nil {
				return g.strict(t, "%s.bytes.clone()", first, s)
			}
		}
	case 5:
		if xs := g.place(t, false); xs != nil && t.form == "List" && !t.lone {
			n := int64(g.Intn(3))
			return g.strict(t, "%s.repeat("+fmt.Sprint(n)+")", func(a []any) any {
				if len(a[0].([]any)) > 30 {
					return nil
				}
				return slices.Repeat(a[0].([]any), int(n))
			}, xs).orElse(func(x *expr) *expr { return g.own(x.args[0]) })
		}
	}
	var xs []*expr
	for range g.Intn(4) {
		xs = append(xs, g.value(of, depth-1))
	}
	return g.listed(t, xs)
}

func (x *expr) orElse(other func(x *expr) *expr) *expr {
	x.mend = func() *expr { return other(x) }
	return x
}

func (g *knowing) slice(xs *expr) *expr {
	from, to := g.index(), g.index()
	form, args := "%s[%s:%s]", []*expr{xs, from, to}
	switch g.Intn(3) {
	case 0:
		form, args = "%s[%s:]", args[:2]
	case 1:
		form, args = "%s[:%s]", []*expr{xs, to}
	}
	x := g.strict(xs.t, form, func(a []any) any {
		all, from, to := elements(a[0]), int64(0), int64(0)
		to = int64(len(all))
		switch {
		case len(a) == 3:
			from, to = a[1].(int64), a[2].(int64)
		case form == "%s[%s:]":
			from = a[1].(int64)
		default:
			to = a[1].(int64)
		}
		if from < 0 || to < from || to > int64(len(all)) {
			return nil
		}
		return listOf(xs.t, all[from:to])
	}, args...)
	x.place = true
	x.mend = func() *expr { return xs }
	return x
}

func (g *knowing) typeNamed(name string) *knownType {
	for _, t := range g.types {
		if t.name == name {
			return t
		}
	}
	panic("no type " + name)
}

func (g *knowing) text(depth int) *expr {
	t := g.typeNamed("string")
	short := func(x *expr) *expr {
		do := x.run
		x.run = func(f *frame, x *expr) any {
			v := do(f, x)
			if len(v.(string)) > 200 {
				panic(trapped{x: x})
			}
			return v
		}
		return x.orElse(func(x *expr) *expr { return g.closed(t, 0) })
	}
	switch g.Intn(8) {
	case 0, 1:
		return short(g.strict(t, "(%s + %s)", func(a []any) any { return a[0].(string) + a[1].(string) }, g.look(t, 0), g.look(t, 0)))
	case 2:
		n := g.numberOf(knownInt, 1)
		return short(g.strict(t, "textOf(%s, %s)", func(a []any) any { return fmt.Sprintf("%d{é%s", a[0], a[1]) }, n, g.look(t, 0)))
	case 3:
		if v := g.some(func(v *knownVar) bool { return v.t == t }); v != nil {
			w := g.some(func(v *knownVar) bool { return v.t.form == "int" || v.t.form == "bool" })
			if w != nil {
				return short(g.strict(t, "f\"{%s}-{%s}\"", func(a []any) any { return fmt.Sprintf("%v-%v", a[0], a[1]) }, g.read(v), g.read(w)))
			}
		}
	case 4:
		return g.strict(t, "%s.toUpperAscii()", func(a []any) any {
			b := []byte(a[0].(string))
			for i, c := range b {
				if 'a' <= c && c <= 'z' {
					b[i] = c - 32
				}
			}
			return string(b)
		}, g.look(t, 0))
	case 5:
		by := pickOf(g, ",", " ", "é", "a")
		return short(g.strict(t, "string.join(%s.split("+strconv.Quote(by)+"), "+strconv.Quote("--")+")", func(a []any) any { return strings.ReplaceAll(a[0].(string), by, "--") }, g.look(t, 0)))
	case 6:
		if c := g.place(g.typeNamed("char"), false); c != nil {
			return g.strict(t, "%s.text()", func(a []any) any { return string(a[0].(rune)) }, c)
		}
	}
	return g.closed(t, 0)
}

// source is what a comprehension goes through: some numbers, or a list.
func (g *knowing) source() (x *expr, of *knownType, isRange bool) {
	g.inline++
	defer func() { g.inline-- }()
	if g.Intn(3) > 0 {
		v := g.some(func(v *knownVar) bool { return g.isList(v.t) })
		if v != nil {
			x = g.read(v)
			if g.Intn(4) == 0 {
				x = g.slice(x)
			}
			return x, elementType(v.t), false
		}
	}
	n := g.few()
	return n, knownInt, true
}

// few gives a small number of rounds.
func (g *knowing) few() *expr {
	if g.Intn(2) == 0 {
		n := int64(g.Intn(6))
		return g.literal(knownInt, fmt.Sprint(n), n)
	}
	most := int64(2 + g.Intn(6))
	return g.strict(knownInt, "(%s %% "+fmt.Sprint(most)+")", func(a []any) any { return mod(a[0].(int64), most) }, g.number(1))
}

func (f *frame) through(x *expr, isRange bool, each func(i int64, v any) bool) {
	from := f.of(x)
	if isRange {
		for i := range from.(int64) {
			if f.step(); !each(i, i) {
				return
			}
		}
		return
	}
	for i, v := range elements(from) {
		if f.step(); !each(int64(i), v) {
			return
		}
	}
}

// each writes a list with for, or something that means the same.
func (g *knowing) each(t *knownType, depth int) *expr {
	from, of, isRange := g.source()
	v := g.variable(of)
	was := g.scope
	g.scope = append(slices.Clone(was), v)
	g.inline++
	args := []*expr{from, g.value(elementType(t), min(depth-1, 1))}
	if g.Intn(2) == 0 {
		args = append(args, g.truth(1))
	}
	g.inline--
	g.scope = was
	x := g.node(t, func(w *knownWriter, x *expr) string {
		over := w.of(x.args[0])
		if isRange {
			over = "range(" + over + ")"
		}
		way := w.pick(x.id, 6, 5)
		if way == 3 && !isRange && len(x.args) == 2 && x.args[0].v != nil && t.form == "List" && x.binds[0].reads > 0 {
			defer func(was bool) { w.apart = was }(w.apart)
			w.apart = true
			return w.binding(x.binds, func(names []string) string {
				return over + "." + pickOf(rand.New(rand.NewSource(int64(w.pick(x.id, 7, 99)))), "map", "map", "mapParallel") + "(fn(" + names[0] + ") = " + w.of(x.args[1]) + ")"
			})
		}
		name := func(names []string) string {
			if x.binds[0].reads == 0 {
				return "_"
			}
			return names[0]
		}
		if way < 3 || w.apart || w.inner > 2 {
			defer func(was bool) { w.apart = was }(w.apart)
			w.apart = true
			return w.binding(x.binds, func(names []string) string {
				out := "[" + w.of(x.args[1]) + " for " + name(names) + " in " + over
				if len(x.args) > 2 {
					out += " if " + w.of(x.args[2])
				}
				return out + "]"
			})
		}
		return w.helped(x, func() {
			over := w.of(x.args[0])
			if isRange {
				over = "range(" + over + ")"
			}
			w.line("mut made: %s = []", t.name)
			w.binding(x.binds, func(names []string) string {
				w.line("for %s in %s:", name(names), over)
				w.depth++
				if len(x.args) > 2 {
					w.line("if %s:", w.of(x.args[2]))
					w.depth++
				}
				w.line("made.push(%s)", w.of(x.args[1]))
				if w.depth--; len(x.args) > 2 {
					w.depth--
				}
				return ""
			})
			w.line("return made")
		})
	}, func(f *frame, x *expr) any {
		out := []any{}
		f.through(x.args[0], isRange, func(_ int64, v any) bool {
			f.vars[x.binds[0]] = v
			if len(x.args) < 3 || f.of(x.args[2]).(bool) {
				out = append(out, f.of(x.args[1]))
			}
			return true
		})
		return listOf(t, out)
	}, args...)
	x.binds = []*knownVar{v}
	return x.loosely()
}

// allOrAny asks something of each element.
func (g *knowing) allOrAny(depth int) *expr {
	from, of, isRange := g.source()
	v := g.variable(of)
	was := g.scope
	g.scope = append(slices.Clone(was), v)
	g.inline++
	args := []*expr{from, g.truth(depth - 1)}
	if g.Intn(2) == 0 {
		args = append(args, g.truth(0))
	}
	g.inline--
	g.scope = was
	word := pickOf(g, "all", "any")
	x := g.node(knownBool, func(w *knownWriter, x *expr) string {
		name := func(names []string) string {
			if x.binds[0].reads == 0 {
				return "_"
			}
			return names[0]
		}
		over := func() string {
			if isRange {
				return "range(" + w.of(x.args[0]) + ")"
			}
			return w.of(x.args[0])
		}
		if w.pick(x.id, 6, 3) < 2 || w.apart || w.inner > 2 {
			from := over()
			defer func(was bool) { w.apart = was }(w.apart)
			w.apart = true
			return w.binding(x.binds, func(names []string) string {
				out := word + "(" + w.of(x.args[1]) + " for " + name(names) + " in " + from
				if len(x.args) > 2 {
					out += " if " + w.of(x.args[2])
				}
				return out + ")"
			})
		}
		return w.helped(x, func() {
			from := over()
			w.binding(x.binds, func(names []string) string {
				w.line("for %s in %s:", name(names), from)
				w.depth++
				if len(x.args) > 2 {
					w.line("if not %s:", w.of(x.args[2]))
					w.line("    continue")
				}
				if word == "all" {
					w.line("if not %s:", w.of(x.args[1]))
				} else {
					w.line("if %s:", w.of(x.args[1]))
				}
				w.line("    return %t", word == "any")
				w.depth--
				return ""
			})
			w.line("return %t", word == "all")
		})
	}, func(f *frame, x *expr) any {
		found := word == "all"
		f.through(x.args[0], isRange, func(_ int64, v any) bool {
			f.vars[x.binds[0]] = v
			if len(x.args) > 2 && !f.of(x.args[2]).(bool) {
				return true
			}
			if f.of(x.args[1]).(bool) != found {
				found = !found
				return false
			}
			return true
		})
		return found
	}, args...)
	x.binds = []*knownVar{v}
	return x
}

// eitherOf takes one of two values, by a test or by what an Option has.
func (g *knowing) eitherOf(t *knownType, depth int) *expr {
	if o := g.some(func(v *knownVar) bool { return len(v.t.cases) == 2 && v.t.cases[0].name == "Some" }); o != nil && g.Intn(2) == 0 {
		v := g.variable(o.t.cases[0].of[0])
		was := g.scope
		g.scope = append(slices.Clone(was), v)
		one := g.value(t, depth-1)
		g.scope = was
		x := g.node(t, func(w *knownWriter, x *expr) string {
			return w.helped(x, func() {
				o := w.of(x.args[0])
				if w.pick(x.id, 8, 2) == 0 {
					w.binding(x.binds, func(names []string) string {
						name := names[0]
						if x.binds[0].reads == 0 {
							name = "_"
						}
						w.line("match %s:", o)
						w.line("    case Some(%s): return %s", name, w.of(x.args[1]))
						return ""
					})
					w.line("    case None: return %s", w.of(x.args[2]))
					return
				}
				w.line("if %s is None:", o)
				w.line("    return %s", w.of(x.args[2]))
				w.names[x.binds[0]] = o + ".value"
				w.line("return %s", w.of(x.args[1]))
			})
		}, func(f *frame, x *expr) any {
			if o := f.of(x.args[0]).(*tagged); o.tag == 0 {
				f.vars[x.binds[0]] = o.parts[0]
				return f.of(x.args[1])
			}
			return f.of(x.args[2])
		}, g.read(o), one, g.value(t, depth-1))
		x.binds = []*knownVar{v}
		return x
	}
	return g.node(t, func(w *knownWriter, x *expr) string {
		if t.isPlain() && (w.apart || w.pick(x.id, 9, 3) < 2) {
			return "(" + w.of(x.args[1]) + " if " + w.of(x.args[0]) + " else " + w.of(x.args[2]) + ")"
		}
		return w.helped(x, func() {
			w.line("if %s:", w.of(x.args[0]))
			w.line("    return %s", w.of(x.args[1]))
			w.line("return %s", w.of(x.args[2]))
		})
	}, func(f *frame, x *expr) any {
		if f.of(x.args[0]).(bool) {
			return f.of(x.args[1])
		}
		return f.of(x.args[2])
	}, g.truth(depth-1), g.value(t, depth-1), g.value(t, depth-1))
}

// call calls a function that gives a type, or gives nil.
func (g *knowing) call(t *knownType) *expr {
	var fit []*knownRoutine
	for _, r := range g.routines {
		if r.gives == t && r != g.itself && !slices.Contains(r.modes, "mut ") {
			fit = append(fit, r)
		}
	}
	// What a list with for or a nameless function does, a promise could say too.
	if len(fit) == 0 || g.inline > 0 {
		return nil
	}
	r := pickOf(g, fit...)
	args := g.arguments(r, false)
	if args == nil {
		return nil
	}
	return g.callOf(r, args)
}

func (g *knowing) callOf(r *knownRoutine, args []*expr) *expr {
	x := g.node(r.gives, func(w *knownWriter, x *expr) string { return w.calling(r, x) }, func(f *frame, x *expr) any {
		var with []any
		for _, a := range x.args {
			with = append(with, f.of(a))
		}
		v, _ := r.call(f.left, with)
		return v
	}, args...)
	x.calls = r
	return x
}

// calling writes a call, where the last arguments may stand behind their names in another order.
func (w *knownWriter) calling(r *knownRoutine, x *expr) string {
	args := w.all(x.args)
	for i := range args {
		if r.modes[i] == "mut " {
			args[i] = "mut " + args[i]
		}
	}
	if n := len(args); n > 1 && w.pick(x.id, 10, 4) == 3 && r.modes[n-1] == "" && r.modes[n-2] == "" {
		args[n-1], args[n-2] = r.params[n-2].name+" = "+args[n-2], r.params[n-1].name+" = "+args[n-1]
	}
	return r.name + "(" + strings.Join(args, ", ") + ")"
}

// arguments makes what a function wants. With named, whatever is lent has a name, as a coroutine
// needs it.
func (g *knowing) arguments(r *knownRoutine, named bool) (out []*expr) {
	for i, p := range r.params {
		switch {
		case p.last && r == g.itself:
			v := g.itself.params[i]
			out = append(out, g.strict(knownInt, "(%s - 1)", func(a []any) any { return a[0].(int64) - 1 }, g.read(v)))
		case p.last:
			n := int64(g.Intn(4))
			out = append(out, g.literal(knownInt, fmt.Sprint(n), n))
		case r.modes[i] == "move ":
			out = append(out, g.value(p.t, 1))
		case p.t.isPlain():
			out = append(out, g.value(p.t, 1))
		case named:
			v := g.some(func(v *knownVar) bool { return v.t == p.t && v.constant == nil })
			if v == nil {
				return nil
			}
			out = append(out, g.read(v))
		default:
			x := g.place(p.t, false)
			if x == nil && p.t.form == "string" {
				x = g.look(p.t, 0)
			}
			if x == nil {
				return nil
			}
			out = append(out, x)
		}
	}
	return out
}

func (g *knowing) number(depth int) *expr { return g.numberOf(knownInt, depth) }

func (g *knowing) numberOf(t *knownType, depth int) *expr {
	switch {
	case t.bits == 64:
		return g.word(depth)
	case t.bits > 0:
		if x := g.place(t, false); x != nil && g.Intn(2) == 0 {
			return x
		}
		if depth <= 0 || g.Intn(4) == 0 {
			return g.scalar(t)
		}
		x := g.strict(t, "%s", func(a []any) any {
			if n := a[0].(int64); n >= 0 && n < 1<<t.bits {
				return n
			}
			return nil
		}, g.number(depth))
		if g.Intn(4) == 0 {
			x = g.strict(t, "as"+strings.ToUpper(t.name)+"(%s)", x.do(), x.args[0])
		}
		return x.orElse(func(x *expr) *expr {
			return g.strict(t, pickOf(g, "(%s %% "+fmt.Sprint(1<<t.bits)+")"), func(a []any) any { return mod(a[0].(int64), 1<<t.bits) }, x.args[0])
		})
	}
	leaf := func() *expr {
		if g.Intn(5) > 0 {
			of := pickOf(g, knownInt, knownInt, knownInt, knownByte, g.typeNamed("u16"), g.typeNamed("u32"))
			if x := g.place(of, false); x != nil {
				y := *x
				if of != knownInt {
					// It is an int from here on.
					return g.node(knownInt, func(w *knownWriter, x *expr) string { return w.of(x.args[0]) }, func(f *frame, x *expr) any { return f.of(x.args[0]) }, &y)
				}
				return x
			}
		}
		return g.scalar(knownInt)
	}
	if depth <= 0 || g.Intn(5) == 0 {
		return leaf()
	}
	two := func() (*expr, *expr) { return g.number(depth - 1), g.number(depth - 1) }
	small := func(sign string) func(x *expr) *expr {
		return func(x *expr) *expr {
			return g.strict(knownInt, "((%s %% 1001) "+sign+" (%s %% 1001))", func(a []any) any {
				x, y := mod(a[0].(int64), 1001), mod(a[1].(int64), 1001)
				switch sign {
				case "+":
					return x + y
				case "-":
					return x - y
				case "*":
					return x * y
				}
				panic(sign)
			}, x.args...)
		}
	}
	switch g.Intn(25) {
	case 24:
		if g.inline == 0 {
			return g.strict(knownInt, "seenOfLeaf(%s, %s)", func(a []any) any { return seenBy(&tagged{0, a[:1]}, a[1].(int64)) }, g.number(depth-1), g.number(depth-1))
		}
	case 0, 1, 2:
		x, y := two()
		return g.strict(knownInt, "(%s + %s)", added, x, y).orElse(small("+"))
	case 3, 4:
		x, y := two()
		return g.strict(knownInt, "(%s - %s)", taken, x, y).orElse(small("-"))
	case 5, 6:
		x, y := two()
		return g.strict(knownInt, "(%s * %s)", times, x, y).orElse(small("*"))
	case 7, 8:
		x, y := two()
		if g.Intn(2) == 0 {
			n := pickOf[int64](g, 1, 2, 3, 5, 7, 8, 10, 16, 1000, 1<<31, 1<<40, math.MaxInt64)
			y = g.literal(knownInt, fmt.Sprint(n), n)
		}
		sign := pickOf(g, "//", "%%")
		return g.strict(knownInt, "(%s "+sign+" %s)", func(a []any) any {
			if a[1].(int64) <= 0 {
				return nil
			}
			if sign == "//" {
				return floorDiv(a[0].(int64), a[1].(int64))
			}
			return mod(a[0].(int64), a[1].(int64))
		}, x, y).orElse(func(x *expr) *expr {
			return g.strict(knownInt, "(%s "+sign+" (%s %% 9 + 1))", func(a []any) any {
				by := mod(a[1].(int64), 9) + 1
				if sign == "//" {
					return floorDiv(a[0].(int64), by)
				}
				return mod(a[0].(int64), by)
			}, x.args...)
		})
	case 9, 10:
		x, y := two()
		sign := pickOf(g, "&", "|", "^")
		return g.strict(knownInt, "(%s "+sign+" %s)", func(a []any) any {
			x, y := a[0].(int64), a[1].(int64)
			if x < 0 || y < 0 {
				return nil
			}
			return bitwise(sign, x, y)
		}, x, y).orElse(func(x *expr) *expr {
			return g.strict(knownInt, "((%s %% 65536) "+sign+" (%s %% 65536))", func(a []any) any { return bitwise(sign, mod(a[0].(int64), 65536), mod(a[1].(int64), 65536)) }, x.args...)
		})
	case 11, 12:
		x, y := two()
		if g.Intn(3) > 0 {
			n := int64(g.Intn(63))
			y = g.literal(knownInt, fmt.Sprint(n), n)
		} else {
			y = g.strict(knownInt, "(%s %% 63)", func(a []any) any { return mod(a[0].(int64), 63) }, y)
		}
		sign := pickOf(g, "<<", ">>", ">>")
		return g.strict(knownInt, "(%s "+sign+" %s)", func(a []any) any {
			x, n := a[0].(int64), a[1].(int64)
			if n < 0 || n > 62 {
				return nil
			}
			if sign == ">>" {
				return x >> n
			}
			if x<<n>>n != x {
				return nil
			}
			return x << n
		}, x, y).orElse(func(x *expr) *expr {
			return g.strict(knownInt, "((%s %% 1001) "+sign+" (%s %% 16))", func(a []any) any {
				x, n := mod(a[0].(int64), 1001), mod(a[1].(int64), 16)
				if sign == ">>" {
					return x >> n
				}
				return x << n
			}, x.args...)
		})
	case 13:
		return g.eitherOf(knownInt, depth)
	case 14:
		return g.length()
	case 15:
		x, y := two()
		word := pickOf(g, "min", "max")
		return g.strict(knownInt, word+"(own0(%s), own0(%s))", func(a []any) any { // both an int, and not as small as the first may be
			if word == "min" {
				return min(a[0].(int64), a[1].(int64))
			}
			return max(a[0].(int64), a[1].(int64))
		}, x, y)
	case 16:
		return g.strict(knownInt, "asInt(%s)", func(a []any) any {
			if a[0].(uint64) > math.MaxInt64 {
				return nil
			}
			return int64(a[0].(uint64))
		}, g.word(depth-1)).orElse(func(x *expr) *expr {
			by := pickOf[uint64](g, 1001, 1<<32, 1<<63)
			return g.strict(knownInt, "asInt(%s %% "+fmt.Sprint(by)+")", func(a []any) any { return int64(a[0].(uint64) % by) }, x.args...)
		})
	case 17:
		return g.strict(knownInt, "f64.trunc(%s)", func(a []any) any {
			if x := a[0].(float64); x > -1e18 && x < 1e18 {
				return int64(x)
			}
			return nil
		}, g.float(depth-1)).orElse(func(x *expr) *expr { return g.literal(knownInt, "77", int64(77)) })
	case 18:
		if v := g.some(func(v *knownVar) bool { return v.t.form == "fn" || v.t.form == "Seen" }); v != nil {
			form := "%s(%s)"
			if v.t.form == "Seen" {
				form = "%s.seen(%s)"
			}
			return g.strict(knownInt, form, func(a []any) any {
				if of, ok := a[0].(knownFn); ok {
					return of(a[1])
				}
				return seenBy(a[0].(*tagged), a[1].(int64))
			}, g.read(v), g.number(depth-1))
		}
	case 19:
		if v := g.some(func(v *knownVar) bool { return g.inline == 0 && v.t.form == "Map" && v.t.of[1] == knownInt }); v != nil {
			return g.strict(knownInt, "%s.getOr(%s, %s)", func(a []any) any {
				if at := indexOfSame(a[0].(*table).keys, a[1]); at >= 0 {
					return a[0].(*table).values[at]
				}
				return a[2]
			}, g.read(v), g.look(v.t.of[0], 0), g.number(depth-1))
		}
	case 20:
		return g.strict(knownInt, "(-%s)", func(a []any) any {
			if a[0].(int64) == math.MinInt64 {
				return nil
			}
			return -a[0].(int64)
		}, g.number(depth-1)).orElse(func(x *expr) *expr { return x.args[0] })
	case 21, 22:
		if x := g.call(knownInt); x != nil {
			return x
		}
	case 23:
		if x := g.look(g.typeNamed("char"), 0); x != nil {
			return g.strict(knownInt, "%s.code", func(a []any) any { return int64(a[0].(rune)) }, g.named(x))
		}
	}
	return leaf()
}

// named gives a value that a method can be asked of: a literal has none.
func (g *knowing) named(x *expr) *expr {
	if x.place {
		return x
	}
	return g.strict(x.t, fmt.Sprintf("own%d(%%s)", x.t.id), first, x)
}

// do computes what a strict expression does from the values of its parts.
func (x *expr) do() func(a []any) any {
	most := int64(1) << x.t.bits
	return func(a []any) any {
		if n := a[0].(int64); n >= 0 && n < most {
			return n
		}
		return nil
	}
}

func bitwise(sign string, x, y int64) any {
	switch sign {
	case "&":
		return x & y
	case "|":
		return x | y
	}
	return x ^ y
}

func added(a []any) any {
	x, y := a[0].(int64), a[1].(int64)
	if z := x + y; (z > x) == (y > 0) {
		return z
	}
	return nil
}

func taken(a []any) any {
	x, y := a[0].(int64), a[1].(int64)
	if z := x - y; (z < x) == (y > 0) {
		return z
	}
	return nil
}

func times(a []any) any {
	x, y := a[0].(int64), a[1].(int64)
	if x == 0 || y == 0 {
		return int64(0)
	}
	if z := x * y; z/y == x && !(x == -1 && y == math.MinInt64) && !(y == -1 && x == math.MinInt64) {
		return z
	}
	return nil
}

func (g *knowing) length() *expr {
	v := g.some(func(v *knownVar) bool {
		return g.isList(v.t) || v.t.form == "string" || g.inline == 0 && (v.t.form == "Map" || v.t.form == "Set")
	})
	if v == nil {
		return g.scalar(knownInt)
	}
	form := "len(%s)"
	switch v.t.form {
	case "string":
		if g.Intn(2) == 0 {
			return g.strict(knownInt, "%s.countChars()", func(a []any) any { return int64(utf8.RuneCountInString(a[0].(string))) }, g.read(v))
		}
		form = "%s.countBytes()"
	case "Map", "Set":
		form = "%s.len()"
	}
	return g.strict(knownInt, form, func(a []any) any {
		if m, ok := a[0].(*table); ok {
			return int64(len(m.keys))
		}
		return int64(len(elements(a[0])))
	}, g.read(v))
}

const wraps = "0x10000000000000000"

func (g *knowing) word(depth int) *expr {
	if depth <= 0 || g.Intn(5) == 0 && !g.counts {
		if x := g.place(knownU64, false); x != nil && g.Intn(4) > 0 {
			return x
		}
		if g.Intn(3) == 0 { // one that has all of its bits
			by := pickOf[uint64](g, 0x9e3779b97f4a7c15, 0xbf58476d1ce4e5b9, 0x94d049bb133111eb)
			return g.strict(knownU64, fmt.Sprintf("((asU64(%%s %%%% 65536) + 3) * %d %%%% %s)", by, wraps), func(a []any) any {
				return (uint64(mod(a[0].(int64), 65536)) + 3) * by
			}, g.number(0))
		}
		if g.Intn(3) > 0 {
			return g.strict(knownU64, "asU64(%s)", func(a []any) any {
				if a[0].(int64) < 0 {
					return nil
				}
				return uint64(a[0].(int64))
			}, g.number(max(depth-1, 0))).orElse(func(x *expr) *expr {
				return g.strict(knownU64, "asU64(%s %% 4294967311)", func(a []any) any { return uint64(mod(a[0].(int64), 4294967311)) }, x.args...)
			})
		}
		return g.scalar(knownU64)
	}
	x, y := g.word(depth-1), g.word(depth-1)
	low := func(x *expr) *expr {
		return g.strict(knownU64, "(%s & 0xffffffff)", func(a []any) any { return a[0].(uint64) & 0xffffffff }, x)
	}
	ways := 18
	if g.inline > 0 { // where none of the functions below can be called
		ways = 15
	}
	way := g.Intn(ways)
	if g.counts && g.Intn(4) > 0 && g.inline == 0 {
		// The steps of hashes and random numbers: sums, products, bits, and the halves of all these.
		way = pickOf(g, 0, 0, 0, 0, 3, 3, 5, 7, 9, 12, 12, 12, 14, 14, 15, 16)
	}
	switch way {
	case 12, 13: // both halves of what is computed below
		if g.Intn(2) == 0 {
			return low(x)
		}
		return g.strict(knownU64, "(%s >> 32)", func(a []any) any { return a[0].(uint64) >> 32 }, x)
	case 14: // turned as a whole or by its lower half
		n := 1 + g.Intn(63)
		if v := g.place(knownU64, false); v != nil {
			if g.Intn(3) > 0 {
				return g.strict(knownU64, fmt.Sprintf("(%%s >> %d | (%%s << %d) %%%% %s)", n, 64-n, wraps), func(a []any) any { return bits.RotateLeft64(a[0].(uint64), -n) }, v, v)
			}
			n = 1 + n%31
			return low(g.strict(knownU64, fmt.Sprintf("((%%s & 0xffffffff) >> %d | (%%s & 0xffffffff) << %d)", n, 32-n), func(a []any) any {
				x := a[0].(uint64) & 0xffffffff
				return x>>n | x<<(32-n)
			}, v, v))
		}
	case 15: // a choice in which nothing is asked
		return g.strict(knownU64, "pickOne(%s, %s, %s)", func(a []any) any {
			if a[0].(uint64)&1 == 1 {
				return a[1]
			}
			return a[2]
		}, g.word(0), x, y)
	case 16: // a sum with the carry of another one
		return g.strict(knownU64, "withCarry(%s, %s, %s)", func(a []any) any {
			_, out := bits.Add64(a[0].(uint64), a[1].(uint64), 0)
			return a[2].(uint64) + a[0].(uint64) + out
		}, x, y, g.word(0))
	case 17: // a number that is put together from bytes
		if b := g.place(g.typeNamed("bytes"), false); b != nil {
			size, large := pickOf(g, 2, 4, 8), g.Intn(2) == 0
			name := "little"
			if large {
				name = "big"
			}
			return g.strict(knownU64, fmt.Sprintf("%s%d(%%s, %%s)", name, size), func(a []any) any {
				s, at := a[0].(string), a[1].(int64)
				if at < 0 || at > int64(len(s)-size) {
					return uint64(7)
				}
				var n uint64
				for i := range size {
					by := i
					if large {
						by = size - 1 - i
					}
					n |= uint64(s[int(at)+i]) << (8 * by)
				}
				return n
			}, b, g.index())
		}
	case 0, 1, 2:
		sign := pickOf(g, "+", "-", "*")
		return g.strict(knownU64, "((%s "+sign+" %s) %% "+wraps+")", func(a []any) any {
			x, y := a[0].(uint64), a[1].(uint64)
			switch sign {
			case "+":
				return x + y
			case "-":
				return x - y
			}
			return x * y
		}, x, y)
	case 3, 4:
		sign := pickOf(g, "&", "|", "^")
		return g.strict(knownU64, "(%s "+sign+" %s)", func(a []any) any {
			x, y := a[0].(uint64), a[1].(uint64)
			switch sign {
			case "&":
				return x & y
			case "|":
				return x | y
			}
			return x ^ y
		}, x, y)
	case 5:
		n := g.Intn(64)
		return g.strict(knownU64, fmt.Sprintf("(%%s >> %d)", n), func(a []any) any { return a[0].(uint64) >> n }, x)
	case 6:
		n := g.Intn(64)
		return g.strict(knownU64, fmt.Sprintf("((%%s << %d) %%%% %s)", n, wraps), func(a []any) any { return a[0].(uint64) << n }, x)
	case 7:
		mask := pickOf[uint64](g, 0xff, 0xffff, 0xffffffff, 0xfffffffffff)
		return g.strict(knownU64, fmt.Sprintf("(%%s & 0x%x)", mask), func(a []any) any { return a[0].(uint64) & mask }, x)
	case 8:
		return g.eitherOf(knownU64, depth)
	case 9:
		return g.strict(knownU64, "(%s * %s >> 64)", func(a []any) any {
			n, _ := bits.Mul64(a[0].(uint64), a[1].(uint64))
			return n
		}, x, y)
	case 10:
		sign := pickOf(g, "//", "%%")
		return g.strict(knownU64, "(%s "+sign+" (%s | 1))", func(a []any) any {
			if sign == "//" {
				return a[0].(uint64) / (a[1].(uint64) | 1)
			}
			return a[0].(uint64) % (a[1].(uint64) | 1)
		}, x, y)
	}
	return x
}

func (g *knowing) float(depth int) *expr {
	t := g.typeNamed("f64")
	if depth <= 0 || g.Intn(5) == 0 {
		if x := g.place(t, false); x != nil && g.Intn(3) > 0 {
			return x
		}
		return g.scalar(t)
	}
	isNumber := func(x float64) any {
		if math.IsNaN(x) {
			return nil
		}
		return x
	}
	other := func(x *expr) *expr { return x.args[0] }
	x, y := g.float(depth-1), g.float(depth-1)
	switch g.Intn(9) {
	case 0, 1, 2, 3:
		sign := pickOf(g, "+", "-", "*", "/")
		return g.strict(t, "(%s "+sign+" %s)", func(a []any) any {
			x, y := a[0].(float64), a[1].(float64)
			switch sign {
			case "+":
				return isNumber(x + y)
			case "-":
				return isNumber(x - y)
			case "*":
				return isNumber(x * y)
			}
			return isNumber(x / y)
		}, x, y).orElse(other)
	case 4:
		word := pickOf(g, "sqrt", "abs", "floor", "ceil")
		return g.strict(t, "f64."+word+"(%s)", func(a []any) any {
			switch x := a[0].(float64); word {
			case "sqrt":
				return isNumber(math.Sqrt(x))
			case "abs":
				return math.Abs(x)
			case "floor":
				return math.Floor(x)
			default:
				return math.Ceil(x)
			}
		}, x).orElse(other)
	case 5:
		return g.strict(t, "f64.fma(%s, %s, %s)", func(a []any) any { return isNumber(math.FMA(a[0].(float64), a[1].(float64), a[2].(float64))) }, x, y, g.float(depth-1)).orElse(other)
	case 6:
		return g.strict(t, "(-%s)", func(a []any) any { return -a[0].(float64) }, x)
	case 7:
		return g.strict(t, "f64(%s)", func(a []any) any { return float64(a[0].(int64)) }, g.number(depth-1))
	}
	return g.eitherOf(t, depth)
}

func (g *knowing) truth(depth int) *expr {
	compared := func(x, y *expr) *expr {
		sign := pickOf(g, "<", "<=", ">", ">=", "==", "!=")
		return g.node(knownBool, func(w *knownWriter, x *expr) string {
			a, b := w.of(x.args[0]), w.of(x.args[1])
			if w.pick(x.id, 11, 3) == 2 {
				a, b = b, a
				return "(" + a + " " + map[string]string{"<": ">", "<=": ">=", ">": "<", ">=": "<=", "==": "==", "!=": "!="}[sign] + " " + b + ")"
			}
			return "(" + a + " " + sign + " " + b + ")"
		}, func(f *frame, x *expr) any {
			a, b := f.of(x.args[0]), f.of(x.args[1])
			switch sign {
			case "==":
				return isTheSame(a, b)
			case "!=":
				return !isTheSame(a, b)
			case "<":
				return ordered(a, b) < 0
			case "<=":
				return ordered(a, b) <= 0
			case ">":
				return ordered(a, b) > 0
			}
			return ordered(a, b) >= 0
		}, x, y)
	}
	if depth <= 0 {
		if x := g.place(knownBool, false); x != nil && g.Intn(2) == 0 {
			return x
		}
		return compared(g.number(0), g.number(0))
	}
	switch g.Intn(17) {
	case 0, 1, 2:
		word := pickOf(g, "and", "or")
		return g.node(knownBool, func(w *knownWriter, x *expr) string {
			a, b := w.of(x.args[0]), w.of(x.args[1])
			if w.pick(x.id, 12, 4) == 3 {
				return "(not (not " + a + " " + map[string]string{"and": "or", "or": "and"}[word] + " not " + b + "))"
			}
			return "(" + a + " " + word + " " + b + ")"
		}, func(f *frame, x *expr) any {
			if a := f.of(x.args[0]).(bool); a == (word == "or") {
				return a
			}
			return f.of(x.args[1])
		}, g.truth(depth-1), g.truth(depth-1))
	case 3:
		return g.strict(knownBool, "(not %s)", func(a []any) any { return !a[0].(bool) }, g.truth(depth-1))
	case 4, 5, 6:
		return g.allOrAny(depth)
	case 7:
		return compared(g.word(depth-1), g.word(depth-1))
	case 8:
		return compared(g.float(depth-1), g.float(depth-1))
	case 9, 10:
		// Two of one type that are there.
		if v := g.some(func(v *knownVar) bool { return !v.t.lone && !v.t.isPlain() }); v != nil {
			if w := g.place(v.t, false); w != nil {
				word := pickOf(g, "==", "!=")
				return g.strict(knownBool, "(%s "+word+" %s)", func(a []any) any { return isTheSame(a[0], a[1]) == (word == "==") }, g.read(v), w)
			}
		}
	case 11:
		if v := g.some(func(v *knownVar) bool { return len(v.t.cases) > 1 }); v != nil {
			at := g.Intn(len(v.t.cases))
			word := pickOf(g, "is", "is not")
			return g.strict(knownBool, "(%s "+word+" "+v.t.cases[at].name+")", func(a []any) any { return (a[0].(*tagged).tag == at) == (word == "is") }, g.read(v))
		}
	case 12:
		if v := g.some(func(v *knownVar) bool { return g.isList(v.t) && elementType(v.t).isPlain() }); v != nil {
			x := g.place(elementType(v.t), false)
			if x == nil {
				x = g.scalar(elementType(v.t))
			}
			return g.strict(knownBool, "(%s in %s)", func(a []any) any { return indexOfSame(elements(a[1]), a[0]) >= 0 }, x, g.read(v))
		}
	case 13:
		if v := g.some(func(v *knownVar) bool { return g.inline == 0 && (v.t.form == "Map" || v.t.form == "Set") }); v != nil {
			return g.strict(knownBool, "%s.has(%s)", func(a []any) any {
				if m, ok := a[0].(*table); ok {
					return indexOfSame(m.keys, a[1]) >= 0
				}
				return indexOfSame(a[0].([]any), a[1]) >= 0
			}, g.read(v), g.look(v.t.of[0], 0))
		}
	case 14:
		s := g.typeNamed("string")
		if a, b := g.place(s, false), g.place(s, false); a != nil && b != nil {
			if g.Intn(2) == 0 {
				return compared(a, b)
			}
			word := pickOf(g, "contains", "startsWith", "endsWith")
			return g.strict(knownBool, "%s."+word+"(%s)", func(a []any) any {
				x, y := a[0].(string), a[1].(string)
				switch word {
				case "contains":
					return strings.Contains(x, y)
				case "startsWith":
					return strings.HasPrefix(x, y)
				}
				return strings.HasSuffix(x, y)
			}, a, b)
		}
	case 15:
		if x := g.call(knownBool); x != nil {
			return x
		}
	}
	return compared(g.number(depth-1), g.number(depth-1))
}
