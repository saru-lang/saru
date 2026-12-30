package toolchain

import (
	"fmt"
	"math"
	"math/rand"
	"slices"
	"strings"
)

// The statements of the programs of known_test.go, and a program as a whole.

var knownBases = func() []*knownType {
	out := []*knownType{knownInt, knownBool, knownU64, knownByte, {form: "int", name: "u16", bits: 16}, {form: "int", name: "u32", bits: 32},
		{form: "f64", name: "f64"}, {form: "char", name: "char"}, {form: "string", name: "string"}, {form: "bytes", name: "bytes"}}
	for i, t := range out {
		t.id = i
	}
	return out
}()

// A knownProgram can be written down in several ways, and Go knows what it gives.
type knownProgram struct {
	g        *knowing
	types    string
	routines []*knownRoutine
	xs       *knownVar
	f        *knownRoutine
	text     string // as it was written last
	isExact  bool   // the language needed all types for that
	isShort  bool   // without the functions that nothing calls
}

func newKnownProgram(r *rand.Rand) *knownProgram {
	g := &knowing{Rand: r, types: slices.Clone(knownBases), feeds: map[*knownType]bool{}}
	p := &knownProgram{g: g}
	g.counts = g.Intn(3) == 0
	var types strings.Builder
	types.WriteString(seenTypes + "type Both[A, B](a: A, b: B) implements Clone\n")
	types.WriteString("type Kept(run: fn(int) -> int, n: int)\ntype Tree = Tip | Fork(left: Tree, n: int, right: Tree) implements Clone\n")
	some := g.anyType
	tree := g.typeOf(&knownType{form: "cases", name: "Tree"})
	tree.cases = []knownCase{{"Tip", nil, nil}, {"Fork", []string{"left", "n", "right"}, []*knownType{tree, knownInt, tree}}}
	fn := g.typeOf(&knownType{form: "fn", name: "fn(int) -> int", lone: true})
	kept := g.typeOf(&knownType{form: "cases", name: "Kept", lone: true, cases: []knownCase{{"Kept", []string{"run", "n"}, []*knownType{fn, knownInt}}}})
	seen := g.typeOf(&knownType{form: "Seen", name: "Seen", lone: true})
	for i := range 2 + g.Intn(2) {
		c := knownCase{name: fmt.Sprintf("R%d", i)}
		var says []string
		for k := range 1 + g.Intn(4) {
			t := some(2)
			c.fields, c.of = append(c.fields, fmt.Sprintf("f%d", k)), append(c.of, t)
			says = append(says, c.fields[k]+": "+t.name)
		}
		fmt.Fprintf(&types, "type R%d(%s) implements Clone\n", i, strings.Join(says, ", "))
		g.local = append(g.local, g.typeOf(&knownType{form: "cases", name: c.name, cases: []knownCase{c}}))
	}
	for i := range 1 + g.Intn(2) {
		t := &knownType{form: "cases", name: fmt.Sprintf("C%d", i)}
		var cases []string
		for k := range 2 + g.Intn(3) {
			c := knownCase{name: fmt.Sprintf("K%d%d", i, k)}
			var says []string
			for n := range g.Intn(4) {
				of := some(1)
				c.fields, c.of = append(c.fields, fmt.Sprintf("k%d", n)), append(c.of, of)
				says = append(says, c.fields[n]+": "+of.name)
			}
			t.cases = append(t.cases, c)
			if len(says) > 0 {
				c.name += "(" + strings.Join(says, ", ") + ")"
			}
			cases = append(cases, c.name)
		}
		fmt.Fprintf(&types, "type C%d = %s implements Clone\n", i, strings.Join(cases, " | "))
		g.local = append(g.local, g.typeOf(t))
	}
	for range 5 {
		g.local = append(g.local, some(2))
	}
	g.local = append(g.local, tree, g.with("Option", some(1)), g.with("List", some(1)), g.with("List", knownInt), g.with("Map", pickOf(g, knownInt, g.typeNamed("string")), knownInt), g.typeNamed("string"), g.typeNamed("bytes"))
	g.with("List", knownInt)
	for i := range g.Intn(4) {
		t := pickOf(g, g.local...)
		if hasForm(t, "Map", "Set", "Shared") {
			continue
		}
		v := g.constant(t, fmt.Sprintf("constant%d", i), 2)
		fmt.Fprintf(&types, "const %s: %s = %s\n", v.name, t.name, v.says)
		g.consts = append(g.consts, v)
	}
	g.defaults = map[*knownType]*knownVar{}
	p.types = types.String()
	g.local = append(g.local, fn, kept, seen, g.with("List", seen))
	for i := range 3 + g.Intn(4) {
		g.routines = append(g.routines, g.routine(i))
	}
	p.routines = g.routines
	p.xs = &knownVar{id: g.id(), name: "xs", t: g.with("List", knownInt)}
	p.f = &knownRoutine{name: "f", params: []*knownVar{p.xs}, modes: []string{""}, gives: p.xs.t}
	g.begin(p.f, 10+g.Intn(10))
	g.loud = true
	g.sink = &knownVar{id: g.id(), name: "out", t: p.xs.t}
	p.f.body = g.block(g.left, func() (out []*stmt) {
		// Numbers from many steps, each of which one other step needs, so that they may become one.
		// To read them takes little of the time of a program, and what joins them is seldom right by luck.
		g.counts = true
		for range 40 {
			s := g.let(knownU64, false, g.word(2+g.Intn(3)), "")
			out = append(out, s, g.show(s.declares[0]))
			if g.Intn(3) == 0 {
				g.add(s.declares...)
			}
		}
		return out
	})
	return p
}

// constant gives a name to a value that the whole program knows.
func (g *knowing) constant(t *knownType, name string, depth int) *knownVar {
	x := g.closed(t, depth)
	w := &knownWriter{names: map[*knownVar]string{}, exact: true}
	steps := 1000
	return &knownVar{id: g.id(), name: name, t: t, constant: x.run(&frame{left: &steps}, x), says: strings.ReplaceAll(w.of(x), ".clone()", "")}
}

func hasForm(t *knownType, forms ...string) bool {
	if slices.Contains(forms, t.form) {
		return true
	}
	for _, of := range t.of {
		if hasForm(of, forms...) {
			return true
		}
	}
	for _, c := range t.cases {
		for _, of := range c.of {
			if of != t && hasForm(of, forms...) {
				return true
			}
		}
	}
	return false
}

func (g *knowing) anyType(depth int) *knownType {
	one := func() *knownType { return g.anyType(depth - 1) }
	if depth <= 0 || g.Intn(3) == 0 {
		if g.Intn(3) == 0 && len(g.local) > 0 {
			if t := pickOf(g, g.local...); !t.lone {
				return t
			}
		}
		return pickOf(g, append([]*knownType{knownInt, knownInt, knownInt}, knownBases...)...)
	}
	key := func() *knownType {
		return pickOf(g, knownInt, knownU64, g.typeNamed("string"), g.typeNamed("string"), g.typeNamed("u16"), g.typeNamed("bytes"), g.typeNamed("char"))
	}
	switch g.Intn(10) {
	case 0, 1, 2:
		if t := one(); t != knownByte {
			return g.with("List", t)
		}
		return g.typeNamed("bytes")
	case 3, 4:
		return g.with("Option", one())
	case 5:
		return g.with("Result", one(), one())
	case 6, 7:
		return g.with("Map", key(), one())
	case 8:
		return g.with("Set", key())
	}
	return pickOf(g, g.with("Shared", one()), g.with("Both", one(), one()))
}

// begin forgets what the function before had.
func (g *knowing) begin(r *knownRoutine, statements int) {
	g.scope, g.loops, g.deep, g.left, g.stays, g.gives, g.loud, g.itself = slices.Clone(g.consts), 0, 0, statements, false, r.gives, r.gives == nil, nil
	for i, v := range r.params {
		v.mut, v.owned = r.modes[i] == "mut ", false
		if v.t.isPlain() && r.modes[i] == "" || v.t != nil {
			g.scope = append(g.scope, v)
		}
	}
}

func (g *knowing) routine(i int) *knownRoutine {
	r := &knownRoutine{id: i, name: fmt.Sprintf("g%d", i), gives: pickOf(g, append([]*knownType{knownInt, knownInt, knownBool}, g.local...)...)}
	recursive := g.Intn(4) == 0
	add := func(mode string, t *knownType) *knownVar {
		v := &knownVar{id: g.id(), name: fmt.Sprintf("a%d", len(r.params)), t: t}
		r.params, r.modes = append(r.params, v), append(r.modes, mode)
		return v
	}
	if recursive {
		add("", knownInt).last = true
	}
	for range 1 + g.Intn(4) {
		mode := pickOf(g, "", "", "", "move ", "mut ")
		add(mode, pickOf(g, append([]*knownType{knownInt, knownInt}, g.local...)...))
	}
	g.begin(r, 2+g.Intn(6))
	g.sink = &knownVar{id: g.id(), name: "sum", t: knownInt}
	for k, v := range r.params {
		if r.modes[k] == "move " { // it is taken where it is first
			v.owned = true
		}
	}
	if recursive {
		g.itself = r
		g.routines = append(g.routines, r)
		defer func() { g.routines = g.routines[:len(g.routines)-1] }()
	}
	r.body = g.block(g.left, func() []*stmt {
		var out []*stmt
		for k, v := range r.params {
			if r.modes[k] != "mut " && slices.Contains(g.scope, v) {
				out = append(out, g.show(v))
			}
		}
		return append(out, g.answer())
	})
	if recursive {
		none := g.closed(r.gives, 1)
		last := g.statement([]*expr{g.read(r.params[0]), none}, func(w *knownWriter, s *stmt) {
			w.line("if %s <= 0:", w.of(s.exprs[0]))
			w.line("    return %s", w.of(s.exprs[1]))
		}, func(f *frame, s *stmt) knownLeaving {
			if f.of(s.exprs[0]).(int64) > 0 {
				return knownGoesOn
			}
			f.gave = f.of(s.exprs[1])
			return returns
		})
		last.leaves = true
		r.body.list = slices.Insert(r.body.list, 0, last)
	}
	return r
}

func (g *knowing) statement(exprs []*expr, say func(w *knownWriter, s *stmt), run func(f *frame, s *stmt) knownLeaving) *stmt {
	return &stmt{id: g.id(), exprs: exprs, say: say, run: run}
}

func (g *knowing) answer() *stmt {
	s := g.statement([]*expr{g.value(g.gives, 2), g.closed(g.gives, 1)}, func(w *knownWriter, s *stmt) {
		if g := s.exprs[0].t; g == knownInt {
			w.line("return (%s %% 100003) * 7 + sum", w.of(s.exprs[0]))
			return
		}
		w.line("if sum %% 7 == 3:")
		w.line("    return %s", w.of(s.exprs[1]))
		w.line("return %s", w.of(s.exprs[0]))
	}, nil)
	sink := g.sink
	s.run = func(f *frame, s *stmt) knownLeaving {
		sum, _ := f.vars[sink].(int64)
		switch {
		case s.exprs[0].t == knownInt:
			f.gave = mod(f.of(s.exprs[0]).(int64), 100003)*7 + sum
		case sum%7 == 3:
			f.gave = f.of(s.exprs[1])
		default:
			f.gave = f.of(s.exprs[0])
		}
		return returns
	}
	s.leaves = true
	return s
}

// show lets the program tell what a variable is.
func (g *knowing) show(v *knownVar) *stmt {
	sink, loud := g.sink, g.loud
	s := g.statement([]*expr{g.read(v)}, func(w *knownWriter, s *stmt) {
		if loud {
			w.line("%s.push(see%d(%s))", w.names[sink], v.t.id, w.of(s.exprs[0]))
		} else {
			w.line("%s = (%[1]s * 31 + see%d(%s)) %% %d", w.names[sink], v.t.id, w.of(s.exprs[0]), seenMost)
		}
	}, func(f *frame, s *stmt) knownLeaving {
		n := seen(v.t, f.of(s.exprs[0]))
		if loud {
			was, _ := f.vars[sink].([]any)
			f.vars[sink] = append(was[:len(was):len(was)], n)
		} else {
			was, _ := f.vars[sink].(int64)
			f.vars[sink] = (was*31 + n) % seenMost
		}
		return knownGoesOn
	})
	s.writes = []*knownVar{sink}
	return s
}

// block writes some statements, and at its end shows what they have made. What end gives stands
// behind that.
func (g *knowing) block(n int, end func() []*stmt, own ...*knownVar) *knownBlock {
	b, before, known := &knownBlock{}, g.here, slices.Clone(g.scope)
	g.here = b
	g.deep++
	for _, v := range own {
		v.block = b
		g.scope = append(g.scope, v)
	}
	if g.deep == 1 {
		for _, v := range g.scope {
			v.block = b
		}
	}
	for range n {
		if g.left--; g.left < 0 && g.deep > 1 {
			break
		}
		if s := g.step(); s != nil {
			b.list = append(b.list, s)
			if s.leaves && len(s.blocks) == 0 && len(s.declares) == 0 && len(s.exprs) == 0 {
				break
			}
		}
	}
	for _, v := range g.scope {
		if v.block == b && !slices.Contains(known, v) && g.Intn(5) > 0 && (len(own) == 0 || g.Intn(2) == 0) {
			b.list = append(b.list, g.show(v))
		}
	}
	if end != nil {
		b.list = append(b.list, end()...)
	}
	g.deep--
	// What moved away within is gone outside too.
	g.scope = slices.DeleteFunc(known, func(v *knownVar) bool { return !slices.Contains(g.scope, v) })
	g.here = before
	return b
}

func (g *knowing) let(t *knownType, isMut bool, of *expr, say string) *stmt {
	v := g.variable(t)
	v.mut, v.owned, v.block = isMut, true, g.here
	s := g.statement([]*expr{of}, func(w *knownWriter, s *stmt) {
		w.bare = s.exprs[0]
		value := w.of(s.exprs[0])
		w.bare = nil
		change := ""
		if v.mut {
			change = "mut "
		}
		if say == "" && w.pick(s.id, 13, 3) > 0 || say == "try" {
			w.line("%s%s: %s = %s", change, w.name(v), t.name, value)
			return
		}
		w.line("%s%s: %s%s = %s", change, w.name(v), say, t.name, value)
	}, func(f *frame, s *stmt) knownLeaving {
		f.vars[v] = f.of(s.exprs[0])
		return knownGoesOn
	})
	s.declares = []*knownVar{v}
	return s
}

func (g *knowing) add(vs ...*knownVar) {
	for _, v := range vs {
		v.block = g.here
	}
	g.scope = append(g.scope, vs...)
}

// movable gives a variable that may be given away here.
func (g *knowing) movable(fits func(t *knownType) bool) *knownVar {
	return g.some(func(v *knownVar) bool {
		return v.owned && v.block == g.here && v.frozen == 0 && !v.t.isPlain() && fits(v.t)
	})
}

func (g *knowing) moved(v *knownVar) {
	g.scope = slices.DeleteFunc(slices.Clone(g.scope), func(o *knownVar) bool { return o == v })
}

func (g *knowing) step() *stmt {
	nested := g.deep < 5
	k := g.Intn(40)
	if g.counts && g.Intn(3) > 0 {
		k = 40
	}
	switch {
	case k == 40:
		// A number from many steps, which nothing else needs. So each step may become one with the next.
		s := g.let(knownU64, g.Intn(4) == 0, g.word(3+g.Intn(2)), "")
		g.add(s.declares...)
		return s
	case k < 8:
		t := pickOf(g, g.local...)
		if g.Intn(3) == 0 {
			t = pickOf(g, knownBases...)
		}
		s := g.let(t, g.Intn(2) == 0, g.value(t, 3), "")
		g.add(s.declares...)
		return s
	case k < 16:
		return g.change()
	case k < 20 && nested:
		return g.choice()
	case k < 24 && nested && g.loops < 2:
		return g.loop()
	case k < 28 && nested:
		return g.match()
	case k == 28:
		if v := g.movable(func(*knownType) bool { return true }); v != nil {
			x := g.read(v)
			x.place = false
			s := g.let(v.t, g.Intn(2) == 0, x, "")
			s.moves = []*knownVar{v}
			g.moved(v)
			g.add(s.declares...)
			return s
		}
	case k == 29:
		// A name for a part of something, which stays as it is as long as that is there.
		if v := g.some(func(v *knownVar) bool { return !v.t.isPlain() && !v.t.lone && v.t.isRecord() && v.constant == nil }); v != nil {
			x := g.field(g.read(v), g.Intn(len(v.t.cases[0].of)))
			if x.t.isPlain() {
				return nil
			}
			s := g.let(x.t, false, x, "view ")
			s.bound = true
			s.declares[0].owned = false
			v.frozen++ // for good
			g.add(s.declares...)
			return s
		}
	case k < 32:
		return g.calls()
	case k == 32:
		return g.tries()
	case k == 33 && !g.stays && g.deep > 1:
		return g.leave()
	case k < 36 && nested && g.loops < 2:
		return g.coroutine()
	case k == 36 && nested && g.loops < 1:
		return g.channel()
	case k == 37:
		return g.takesOut()
	case k == 38 && g.Intn(2) == 0:
		return g.apart()
	case k == 38:
		return g.asks()
	case g.itself != nil:
		args := g.arguments(g.itself, false)
		if args == nil || slices.Contains(g.itself.modes, "mut ") {
			return nil
		}
		x := g.callOf(g.itself, args)
		s := g.let(g.itself.gives, g.Intn(2) == 0, x, "")
		s.bound = true
		g.add(s.declares...)
		return s
	}
	return g.change()
}

func (g *knowing) leave() *stmt {
	var out *stmt
	test := g.truth(1)
	switch {
	case g.loops > 0 && g.Intn(4) > 0:
		word, to := "break", breaks
		if g.Intn(2) == 0 {
			word, to = "continue", continues
		}
		out = g.statement(nil, func(w *knownWriter, _ *stmt) { w.line("%s", word) }, func(*frame, *stmt) knownLeaving { return to })
	case !g.loud:
		out = g.statement([]*expr{g.value(g.gives, 1)}, func(w *knownWriter, s *stmt) { w.line("return %s", w.of(s.exprs[0])) }, func(f *frame, s *stmt) knownLeaving {
			f.gave = f.of(s.exprs[0])
			return returns
		})
	default:
		return nil
	}
	out.leaves = true
	return g.when(test, &knownBlock{list: []*stmt{out}}, nil)
}

func (g *knowing) when(test *expr, yes, no *knownBlock) *stmt {
	s := g.statement([]*expr{test}, func(w *knownWriter, s *stmt) {
		w.when("if", s)
	}, func(f *frame, s *stmt) knownLeaving {
		if f.of(s.exprs[0]).(bool) {
			return f.block(s.blocks[0])
		} else if len(s.blocks) > 1 {
			return f.block(s.blocks[1])
		}
		return knownGoesOn
	})
	s.blocks = []*knownBlock{yes}
	if no != nil {
		s.blocks = append(s.blocks, no)
	}
	return s
}

func (w *knownWriter) when(word string, s *stmt) {
	if len(s.blocks) > 1 && word == "if" && w.pick(s.id, 14, 4) == 3 {
		w.line("if not %s:", w.of(s.exprs[0]))
		w.block(s.blocks[1])
		w.line("else:")
		w.block(s.blocks[0])
		return
	}
	w.line("%s %s:", word, w.of(s.exprs[0]))
	w.block(s.blocks[0])
	if len(s.blocks) > 1 {
		w.line("else:")
		w.block(s.blocks[1])
	}
}

func (g *knowing) choice() *stmt {
	test, yes := g.truth(2), g.block(1+g.Intn(3), nil)
	var no *knownBlock
	if g.Intn(2) == 0 {
		no = g.block(1+g.Intn(3), nil)
	}
	return g.when(test, yes, no)
}

// target is a place that can be changed. Whoever changes it asks first whether it is there.
func (g *knowing) target(fits func(t *knownType) bool) *expr {
	for range 8 {
		v := g.some(func(v *knownVar) bool { return v.mut && v.frozen == 0 })
		if v == nil {
			return nil
		}
		x := g.read(v)
		for range 4 {
			if fits(x.t) && g.Intn(3) > 0 {
				break
			}
			if x.t.isRecord() {
				x = g.field(x, g.Intn(len(x.t.cases[0].of)))
			} else if x.t.form == "Shared" && !hasShared(x.t.of[0]) && !x.t.of[0].lone {
				x = g.shared(x)
			} else if g.isList(x.t) {
				x = g.at(x, g.index())
				x.mend = nil
			} else {
				break
			}
		}
		if fits(x.t) {
			return x
		}
	}
	return nil
}

// isThere says whether all indexes of a place are within their lists.
func (f *frame) isThere(x *expr) bool {
	if x.v != nil {
		return true
	}
	if !f.isThere(x.args[0]) {
		return false
	}
	if len(x.args) > 1 {
		i := f.of(x.args[1]).(int64)
		return i >= 0 && i < int64(len(elements(f.of(x.args[0]))))
	}
	return true
}

func (w *knownWriter) isThere(x *expr) (out []string) {
	if x.v != nil {
		return nil
	}
	out = w.isThere(x.args[0])
	if len(x.args) > 1 {
		out = append(out, "0 <= "+w.of(x.args[1])+" < len("+w.of(x.args[0])+")")
	}
	return out
}

func (f *frame) set(x *expr, v any) {
	if x.v != nil {
		f.vars[x.v] = v
		return
	}
	f.set(x.args[0], x.put(f, f.of(x.args[0]), v))
}

// changing does something with a place, for which needs has to hold.
func (g *knowing) changing(at *expr, args []*expr, needs func(old any, a []any) bool, need string, say func(at string, a []string) string, do func(old any, a []any) any) *stmt {
	s := g.statement(append([]*expr{at}, args...), func(w *knownWriter, s *stmt) {
		w.line("%s", say(w.of(s.exprs[0]), w.all(s.exprs[1:])))
	}, func(f *frame, s *stmt) knownLeaving {
		var a []any
		for _, x := range s.exprs[1:] {
			a = append(a, f.of(x))
		}
		f.set(s.exprs[0], do(f.of(s.exprs[0]), a))
		return knownGoesOn
	})
	s.writes, s.changes = []*knownVar{rootOf(at).v}, true
	s.guards = func(f *frame, s *stmt) bool {
		if !f.isThere(s.exprs[0]) {
			return false
		}
		if needs == nil {
			return true
		}
		var a []any
		for _, x := range s.exprs[1:] {
			a = append(a, f.of(x))
		}
		return needs(f.of(s.exprs[0]), a)
	}
	s.guard = func(w *knownWriter, s *stmt) string {
		tests := w.isThere(s.exprs[0])
		if need != "" {
			text := strings.ReplaceAll(need, "AT", w.of(s.exprs[0]))
			for i, a := range w.all(s.exprs[1:]) {
				text = strings.ReplaceAll(text, fmt.Sprintf("X%d", i), a)
			}
			tests = append(tests, text)
		}
		return strings.Join(tests, " and ")
	}
	return s
}

func (g *knowing) change() *stmt {
	at := g.target(func(t *knownType) bool { return true })
	if at == nil {
		t := pickOf(g, g.local...)
		s := g.let(t, true, g.value(t, 2), "")
		g.add(s.declares...)
		return s
	}
	t := at.t
	set := func() *stmt {
		return g.changing(at, []*expr{g.value(t, 2)}, nil, "", func(at string, a []string) string { return at + " = " + a[0] }, func(_ any, a []any) any { return a[0] })
	}
	size := func(old any) int64 { return int64(len(elements(old))) }
	switch {
	case t == knownInt || t.form == "f64" || t.bits > 0 && t.bits < 64:
		if g.Intn(2) == 0 {
			return set()
		}
		var now *expr
		var sign string
		if t.form == "f64" {
			sign = pickOf(g, "+", "-", "*")
			now = g.strict(t, "(%s "+sign+" %s)", func(a []any) any {
				x, y := a[0].(float64), a[1].(float64)
				z := x + y
				if sign == "-" {
					z = x - y
				} else if sign == "*" {
					z = x * y
				}
				if z != z {
					return nil
				}
				return z
			}, at, g.float(1)).orElse(func(x *expr) *expr { return x.args[0] })
		} else {
			sign = pickOf(g, "+", "-", "*")
			do := map[string]func([]any) any{"+": added, "-": taken, "*": times}[sign]
			fits := func(a []any) any {
				n, ok := do(a).(int64)
				if !ok || t.bits > 0 && (n < 0 || n >= 1<<t.bits) {
					return nil
				}
				return n
			}
			now = g.strict(t, "(%s "+sign+" %s)", fits, at, g.number(1)).orElse(func(x *expr) *expr { return g.scalar(t) })
		}
		asWritten := now.run
		s := g.changing(at, []*expr{now}, nil, "", nil, func(_ any, a []any) any { return a[0] })
		mended := func() bool { return fmt.Sprintf("%p", now.run) != fmt.Sprintf("%p", asWritten) || len(now.args) != 2 }
		s.say = func(w *knownWriter, s *stmt) {
			if !mended() && w.pick(s.id, 15, 2) == 0 {
				w.line("%s %s= %s", w.of(at), sign, w.of(now.args[1]))
				return
			}
			w.line("%s = %s", w.of(at), w.of(now))
		}
		return s
	case g.isList(t) && g.Intn(8) > 0:
		switch g.Intn(12) {
		case 0, 1, 2, 3:
			return g.changing(at, []*expr{g.value(elementType(t), 2)}, func(old any, _ []any) bool { return size(old) < 40 }, "len(AT) < 40",
				func(at string, a []string) string { return at + ".push(" + a[0] + ")" }, func(old any, a []any) any {
					return listOf(t, append(slices.Clone(elements(old)), a[0]))
				})
		case 4:
			if t.lone {
				return set()
			}
			more := g.look(t, 1)
			if g.Intn(3) == 0 {
				more = g.slice(at)
			}
			return g.changing(at, []*expr{more}, func(old any, a []any) bool { return size(old)+size(a[0]) < 60 }, "len(AT) + len(X0) < 60",
				func(at string, a []string) string { return at + ".append(" + a[0] + ")" }, func(old any, a []any) any {
					return listOf(t, append(slices.Clone(elements(old)), elements(a[0])...))
				})
		case 5:
			return g.changing(at, []*expr{g.index()}, func(old any, a []any) bool { return a[0].(int64) >= 0 && a[0].(int64) <= size(old) }, "0 <= X0 <= len(AT)",
				func(at string, a []string) string { return at + ".truncate(" + a[0] + ")" }, func(old any, a []any) any {
					return listOf(t, elements(old)[:a[0].(int64)])
				})
		case 6:
			return g.changing(at, nil, nil, "", func(at string, a []string) string { return at + ".clear()" }, func(old any, a []any) any { return listOf(t, []any{}) })
		case 7:
			return g.changing(at, []*expr{g.index(), g.index()}, func(old any, a []any) bool {
				i, j := a[0].(int64), a[1].(int64)
				return i >= 0 && i < size(old) && j >= 0 && j < size(old)
			}, "0 <= X0 < len(AT) and 0 <= X1 < len(AT)", func(at string, a []string) string { return at + ".swap(" + a[0] + ", " + a[1] + ")" }, func(old any, a []any) any {
				xs := slices.Clone(elements(old))
				i, j := a[0].(int64), a[1].(int64)
				xs[i], xs[j] = xs[j], xs[i]
				return listOf(t, xs)
			})
		case 8:
			return g.changing(at, nil, nil, "", func(at string, a []string) string { return at + ".reverse()" }, func(old any, a []any) any {
				xs := slices.Clone(elements(old))
				slices.Reverse(xs)
				return listOf(t, xs)
			})
		case 9:
			return g.changing(at, []*expr{g.index(), g.index()}, func(old any, a []any) bool {
				i, j := a[0].(int64), a[1].(int64)
				return i >= 0 && i <= j && j <= size(old)
			}, "0 <= X0 <= X1 <= len(AT)", func(at string, a []string) string { return at + ".removeRange(" + a[0] + ", " + a[1] + ")" }, func(old any, a []any) any {
				xs := elements(old)
				return listOf(t, append(slices.Clone(xs[:a[0].(int64)]), xs[a[1].(int64):]...))
			})
		default:
			if elementType(t).isOrdered() {
				return g.changing(at, nil, nil, "", func(at string, a []string) string { return at + ".sort()" }, func(old any, a []any) any {
					xs := slices.Clone(elements(old))
					slices.SortStableFunc(xs, ordered)
					return listOf(t, xs)
				})
			}
		}
	case t.form == "Map" && g.Intn(6) > 0:
		key := g.look(t.of[0], 0)
		switch g.Intn(6) {
		case 0, 1, 2:
			return g.changing(at, []*expr{g.own(key), g.value(t.of[1], 2)}, func(old any, _ []any) bool { return len(old.(*table).keys) < 30 }, "AT.len() < 30",
				func(at string, a []string) string { return at + ".put(" + a[0] + ", " + a[1] + ")" }, func(old any, a []any) any { return old.(*table).with(a[0], a[1]) })
		case 3:
			return g.changing(at, []*expr{key}, nil, "", func(at string, a []string) string { return "_ = " + at + ".remove(" + a[0] + ")" }, func(old any, a []any) any { return old.(*table).without(a[0]) })
		case 4:
			return g.changing(at, []*expr{key, g.value(t.of[1], 1)}, nil, "", func(at string, a []string) string { return "_ = " + at + ".indexOrAdd(" + a[0] + ", " + a[1] + ")" }, func(old any, a []any) any {
				if indexOfSame(old.(*table).keys, a[0]) >= 0 {
					return old
				}
				return old.(*table).with(a[0], a[1])
			})
		}
		return g.changing(at, nil, nil, "", func(at string, a []string) string { return at + ".clear()" }, func(any, []any) any { return &table{} })
	case t.form == "Set" && g.Intn(6) > 0:
		word := pickOf(g, "add", "add", "remove")
		return g.changing(at, []*expr{g.look(t.of[0], 0)}, nil, "", func(at string, a []string) string { return "_ = " + at + "." + word + "(" + a[0] + ")" }, func(old any, a []any) any {
			i := indexOfSame(old.([]any), a[0])
			if word == "add" && i < 0 {
				return append(slices.Clone(old.([]any)), a[0])
			} else if word == "remove" && i >= 0 {
				return withoutAt(old.([]any), i)
			}
			return old
		})
	case t.form == "string" && g.Intn(4) > 0:
		needs := func(old any, _ []any) bool { return len(old.(string)) < 100 }
		const need = "AT.countBytes() < 100"
		switch g.Intn(3) {
		case 0:
			return g.changing(at, []*expr{g.scalar(g.typeNamed("char"))}, needs, need, func(at string, a []string) string { return at + ".push(" + a[0] + ")" }, func(old any, a []any) any { return old.(string) + string(a[0].(rune)) })
		case 1:
			return g.changing(at, []*expr{g.number(1)}, needs, need, func(at string, a []string) string { return at + ".appendInt(" + a[0] + ")" }, func(old any, a []any) any { return old.(string) + fmt.Sprint(a[0]) })
		}
		text := pickOf(g, knownStrings...)
		return g.changing(at, []*expr{g.literal(t, fmt.Sprintf("%q", text), text)}, needs, need, func(at string, a []string) string { return at + ".append(" + a[0] + ")" }, func(old any, a []any) any { return old.(string) + a[0].(string) })
	}
	return set()
}

// takesOut takes the last element of a list, or what stands in a place.
func (g *knowing) takesOut() *stmt {
	at := g.target(func(t *knownType) bool { return !t.isPlain() && t.form != "string" && t.form != "bytes" })
	if at == nil {
		return nil
	}
	isList := at.t.form == "List" && g.Intn(3) > 0
	t := at.t
	args := []*expr{at}
	if isList {
		t = at.t.of[0]
	} else {
		args = append(args, g.value(t, 1))
	}
	v := g.variable(t)
	v.owned = true
	take := g.statement(args, func(w *knownWriter, s *stmt) {
		a := w.all(s.exprs)
		change := ""
		if v.mut {
			change = "mut "
		}
		if isList {
			w.line("%s%s = %s.pop()", change, w.name(v), a[0])
		} else {
			w.line("%s%s = %s.replace(%s)", change, w.name(v), a[0], a[1])
		}
	}, func(f *frame, s *stmt) knownLeaving {
		old := f.of(s.exprs[0])
		if isList {
			xs := old.([]any)
			f.vars[v] = xs[len(xs)-1]
			f.set(s.exprs[0], xs[:len(xs)-1:len(xs)-1])
			return knownGoesOn
		}
		new := f.of(s.exprs[1])
		f.vars[v] = old
		f.set(s.exprs[0], new)
		return knownGoesOn
	})
	v.mut = g.Intn(2) == 0
	take.writes, take.declares = []*knownVar{rootOf(at).v}, []*knownVar{v}
	in := g.block(1+g.Intn(2), nil, v)
	in.list = slices.Insert(in.list, 0, take)
	// The block is there only if the place is.
	s := g.statement([]*expr{at}, func(w *knownWriter, s *stmt) {
		tests := w.isThere(s.exprs[0])
		if isList {
			tests = append(tests, "len("+w.of(s.exprs[0])+") > 0")
		}
		if len(tests) == 0 {
			tests = []string{"true"}
		}
		w.line("if %s:", strings.Join(tests, " and "))
		w.block(s.blocks[0])
	}, func(f *frame, s *stmt) knownLeaving {
		if !f.isThere(s.exprs[0]) || isList && len(f.of(s.exprs[0]).([]any)) == 0 {
			return knownGoesOn
		}
		return f.block(s.blocks[0])
	})
	s.blocks = []*knownBlock{in}
	return s
}

// apart takes the results of a function that gives several, of which some may get no name.
func (g *knowing) apart() *stmt {
	text := g.typeNamed("string")
	vs := []*knownVar{g.variable(knownInt), g.variable(text), g.variable(knownBool)}
	s := g.statement([]*expr{g.number(2), g.look(text, 0)}, func(w *knownWriter, s *stmt) {
		a, names := w.all(s.exprs), []string{}
		for _, v := range vs {
			if v.reads <= 0 && v.writes == 0 && w.pick(v.id, 19, 4) > 0 {
				names = append(names, "_")
				continue
			}
			change := ""
			if v.mut {
				change = "mut "
			}
			names = append(names, change+w.name(v))
		}
		if strings.Join(names, "") == "___" {
			names[0] = w.name(vs[0])
		}
		w.line("%s = parted(%s)", strings.Join(names, ", "), strings.Join(a, ", "))
	}, func(f *frame, s *stmt) knownLeaving {
		n, text := f.of(s.exprs[0]).(int64), f.of(s.exprs[1]).(string)
		if n < 0 {
			f.vars[vs[0]], f.vars[vs[1]], f.vars[vs[2]] = -1-n, text, true
		} else {
			f.vars[vs[0]], f.vars[vs[1]], f.vars[vs[2]] = n, text+"!", false
		}
		return knownGoesOn
	})
	for _, v := range vs {
		v.owned, v.mut = true, g.Intn(3) == 0
	}
	s.declares = vs
	g.add(vs...)
	return s
}

// asks puts something under a key, or into a set, and keeps what that says.
func (g *knowing) asks() *stmt {
	at := g.target(func(t *knownType) bool { return t.form == "Set" || t.form == "Map" })
	if at == nil || at.v == nil {
		return nil
	}
	v := g.variable(knownBool)
	word := "remove"
	if at.t.form == "Set" && g.Intn(2) == 0 {
		word = "add"
	}
	s := g.statement([]*expr{at, g.look(at.t.of[0], 0)}, func(w *knownWriter, s *stmt) {
		a := w.all(s.exprs)
		w.line("%s = %s.%s(%s)", w.name(v), a[0], word, a[1])
	}, func(f *frame, s *stmt) knownLeaving {
		old, x := f.of(s.exprs[0]), f.of(s.exprs[1])
		if m, ok := old.(*table); ok {
			now := m.without(x)
			f.vars[v] = now != m
			f.set(s.exprs[0], now)
			return knownGoesOn
		}
		i := indexOfSame(old.([]any), x)
		f.vars[v] = (i < 0) == (word == "add")
		if word == "add" && i < 0 {
			f.set(s.exprs[0], append(slices.Clone(old.([]any)), x))
		} else if word == "remove" && i >= 0 {
			f.set(s.exprs[0], withoutAt(old.([]any), i))
		}
		return knownGoesOn
	})
	s.writes, s.declares = []*knownVar{at.v}, []*knownVar{v}
	g.add(v)
	return s
}

// calls calls a function that changes some of what it gets.
func (g *knowing) calls() *stmt {
	var fit []*knownRoutine
	for _, r := range g.routines {
		if slices.Contains(r.modes, "mut ") && r != g.itself {
			fit = append(fit, r)
		}
	}
	if len(fit) == 0 {
		return nil
	}
	r := pickOf(g, fit...)
	was := g.scope
	defer func() { g.scope = append(was, g.scope...) }() // with what this makes, which is all that is left in it
	var changed []*knownVar
	at := make([]*expr, len(r.params))
	for i, p := range r.params {
		if r.modes[i] == "mut " {
			v := g.some(func(v *knownVar) bool {
				return v.t == p.t && v.mut && v.frozen == 0 && !slices.Contains(changed, v)
			})
			if v == nil {
				g.scope = nil
				return nil
			}
			changed, at[i] = append(changed, v), g.read(v)
		}
	}
	g.scope = slices.DeleteFunc(slices.Clone(was), func(v *knownVar) bool { return slices.Contains(changed, v) })
	args := g.arguments(r, false)
	if args == nil {
		g.scope = nil
		return nil
	}
	for i, x := range at {
		if x != nil {
			args[i] = x
		}
	}
	v := g.variable(r.gives)
	v.owned, v.block, v.mut = true, g.here, g.Intn(2) == 0
	call := g.callOf(r, args)
	s := g.statement([]*expr{call}, func(w *knownWriter, s *stmt) {
		value := w.of(s.exprs[0])
		change := ""
		if v.mut {
			change = "mut "
		}
		w.line("%s%s = %s", change, w.name(v), value)
	}, func(f *frame, s *stmt) knownLeaving {
		var with []any
		for _, a := range s.exprs[0].args {
			with = append(with, f.of(a))
		}
		gave, in := r.call(f.left, with)
		for i, a := range s.exprs[0].args {
			if r.modes[i] == "mut " {
				f.vars[a.v] = in.vars[r.params[i]]
			}
		}
		f.vars[v] = gave
		return knownGoesOn
	})
	s.writes, s.declares = changed, []*knownVar{v}
	g.scope = []*knownVar{v}
	return s
}

// tries takes what an Option or a Result has, or leaves the function with the reason.
func (g *knowing) tries() *stmt {
	if g.loud || g.stays {
		return nil
	}
	of := g.some(func(v *knownVar) bool {
		return len(v.t.cases) == 2 && (v.t.cases[0].name == "Some" || v.t.cases[0].name == "Ok")
	})
	if of == nil {
		return nil
	}
	isOption, x := of.t.cases[0].name == "Some", g.own(g.read(of))
	var other *expr
	why := g.variable(knownInt)
	if !isOption {
		why.t = of.t.cases[1].of[0]
	}
	plain := g.gives == of.t || len(g.gives.cases) == 2 && (isOption && g.gives.cases[0].name == "Some" || !isOption && g.gives.cases[0].name == "Ok" && g.gives.cases[1].of[0] == of.t.cases[1].of[0])
	if !plain || g.Intn(2) == 0 {
		if len(g.gives.cases) != 2 || g.gives.cases[0].name != "Some" && g.gives.cases[0].name != "Ok" {
			return nil
		}
		at := g.Intn(2)
		if !isOption && g.Intn(2) == 0 {
			was := g.scope
			g.scope = append(slices.Clone(was), why)
			defer func() { g.scope = slices.DeleteFunc(g.scope, func(v *knownVar) bool { return v == why }) }()
		}
		var args []*expr
		for _, t := range g.gives.cases[at].of {
			args = append(args, g.value(t, 1))
		}
		other = g.construct(g.gives, at, args)
	}
	t := of.t.cases[0].of[0]
	args := []*expr{x}
	if other != nil {
		args = append(args, other)
	}
	s := g.let(t, g.Intn(2) == 0, x, "")
	v := s.declares[0]
	s.exprs = args
	s.say = func(w *knownWriter, s *stmt) {
		out := "try " + w.of(s.exprs[0])
		if len(s.exprs) > 1 {
			if why.reads > 0 {
				out += w.binding([]*knownVar{why}, func(names []string) string { return " else " + names[0] + ": " + w.of(s.exprs[1]) })
			} else {
				out += " else " + w.of(s.exprs[1])
			}
		}
		change := ""
		if v.mut {
			change = "mut "
		}
		w.line("%s%s: %s = %s", change, w.name(v), t.name, out)
	}
	s.run = func(f *frame, s *stmt) knownLeaving {
		o := f.of(s.exprs[0]).(*tagged)
		if o.tag == 0 {
			f.vars[v] = o.parts[0]
			return knownGoesOn
		}
		if len(s.exprs) > 1 {
			if len(o.parts) > 0 {
				f.vars[why] = o.parts[0]
			}
			f.gave = f.of(s.exprs[1])
		} else {
			f.gave = &tagged{1, o.parts}
		}
		return returns
	}
	s.leaves = true
	g.add(v)
	return s
}

// loop goes through numbers, a list, a text or a map, or counts by itself.
func (g *knowing) loop() *stmt {
	i := g.variable(knownInt)
	through := func(v *knownVar, kind string) (vars []*knownVar) {
		switch kind {
		case "string":
			return []*knownVar{i, g.variable(g.typeNamed("char"))}
		case "Map":
			return []*knownVar{i, g.variable(v.t.of[0]), g.variable(v.t.of[1])}
		}
		return []*knownVar{i, g.variable(elementType(v.t))}
	}
	g.loops++
	defer func() { g.loops-- }()
	stays := g.stays
	g.stays = false
	defer func() { g.stays = stays }()
	if g.Intn(2) == 0 {
		moves := false
		v := g.some(func(v *knownVar) bool { return g.isList(v.t) || v.t.form == "string" || v.t.form == "Map" })
		if m := g.movable(func(t *knownType) bool { return t.form == "List" }); m != nil && g.Intn(3) == 0 {
			v, moves = m, true
		}
		if v != nil {
			vars := through(v, v.t.form)
			from := g.read(v)
			if moves {
				g.moved(v)
				vars[1].owned = true
			} else if v.t.form == "List" && g.Intn(4) == 0 {
				from = g.slice(from)
			}
			v.frozen++
			body := g.block(1+g.Intn(4), nil, vars...)
			v.frozen--
			s := g.statement([]*expr{from}, func(w *knownWriter, s *stmt) {
				known := len(w.scope)
				over := w.of(s.exprs[0])
				if moves {
					over = "move " + over
				}
				var unread []*knownVar
				var names []string
				for k, v := range vars {
					if k == 0 && v.reads <= 0 && len(vars) == 2 {
						continue
					}
					names = append(names, w.named(v, &unread))
				}
				w.line("for %s in %s:", strings.Join(names, ", "), over)
				w.block(s.blocks[0], unread...)
				w.scope = w.scope[:known]
			}, func(f *frame, s *stmt) knownLeaving {
				from := f.of(s.exprs[0])
				var all [][]any
				switch from := from.(type) {
				case *table:
					for i, k := range from.keys {
						all = append(all, []any{k, from.values[i]})
					}
				case string:
					if v.t.form == "bytes" {
						for _, b := range elements(from) {
							all = append(all, []any{b})
						}
						break
					}
					for _, c := range from {
						all = append(all, []any{c})
					}
				case []any:
					for _, x := range from {
						all = append(all, []any{x})
					}
				}
				for i, of := range all {
					f.vars[vars[0]] = int64(i)
					for k, x := range of {
						f.vars[vars[k+1]] = x
					}
					if to := f.block(s.blocks[0]); to == breaks {
						break
					} else if to == returns {
						return to
					}
				}
				return knownGoesOn
			})
			s.blocks, s.declares = []*knownBlock{body}, nil
			if moves {
				s.moves = []*knownVar{v}
			}
			return g.hides(s, vars...)
		}
	}
	from, to := g.literal(knownInt, "0", int64(0)), g.few()
	if g.Intn(3) == 0 {
		n := int64(g.Intn(4)) - 1
		from = g.literal(knownInt, fmt.Sprint(n), n)
	}
	step := int64(1 + g.Intn(3)/2)
	body := g.block(1+g.Intn(4), nil, i)
	s := g.statement([]*expr{from, to}, func(w *knownWriter, s *stmt) {
		known := len(w.scope)
		if step > 1 || w.pick(s.id, 16, 4) == 3 { // it counts by itself
			at, end := fmt.Sprintf("at%d", s.id), fmt.Sprintf("end%d", s.id)
			w.line("mut %s = %s", at, w.of(s.exprs[0]))
			w.line("%s = %s", end, w.of(s.exprs[1]))
			w.line("while %s < %s:", at, end)
			w.line("    decreases %s - %s", end, at)
			var unread []*knownVar
			if name := w.named(i, &unread); name != "_" {
				w.line("    %s = %s", name, at)
			}
			w.line("    %s += %d", at, step)
			w.block(s.blocks[0], unread...)
			w.scope = w.scope[:known]
			return
		}
		over := w.of(s.exprs[1])
		if from := w.of(s.exprs[0]); from != "0" || w.pick(s.id, 17, 3) == 0 {
			over = from + ", " + over
		}
		var unread []*knownVar
		w.line("for %s in range(%s):", w.named(i, &unread), over)
		w.block(s.blocks[0], unread...)
		w.scope = w.scope[:known]
	}, func(f *frame, s *stmt) knownLeaving {
		to := f.of(s.exprs[1]).(int64)
		for n := f.of(s.exprs[0]).(int64); n < to; n += step {
			f.vars[i] = n
			if to := f.block(s.blocks[0]); to == breaks {
				break
			} else if to == returns {
				return to
			}
		}
		return knownGoesOn
	})
	s.blocks = []*knownBlock{body}
	return g.hides(s, i)
}

// hides says that a statement makes names that are known only within it.
func (g *knowing) hides(s *stmt, vs ...*knownVar) *stmt {
	s.exprs = append(s.exprs, &expr{id: g.id(), t: knownInt, binds: vs, say: func(*knownWriter, *expr) string { return "0" }, run: func(*frame, *expr) any { return int64(0) }})
	return s
}

// A pattern is what a case looks for.
type pattern struct {
	v    *knownVar
	text string
	is   any
	tag  int
	of   []*pattern
	name string // of the constructor, or "(" for several values
	or   []*pattern
}

func (p *pattern) fits(f *frame, v any) bool {
	switch {
	case p.or != nil:
		return slices.ContainsFunc(p.or, func(p *pattern) bool { return p.fits(f, v) })
	case p.v != nil:
		f.vars[p.v] = v
		return true
	case p.name != "":
		if p.name != "(" && v.(*tagged).tag != p.tag {
			return false
		}
		for i, of := range p.of {
			if !of.fits(f, v.(*tagged).parts[i]) {
				return false
			}
		}
		return true
	}
	return p.is == nil || isTheSame(p.is, v)
}

func (p *pattern) vars() (out []*knownVar) {
	if p.v != nil {
		return []*knownVar{p.v}
	}
	for _, of := range p.of {
		out = append(out, of.vars()...)
	}
	return out
}

func (w *knownWriter) pattern(p *pattern, unread *[]*knownVar) string {
	switch {
	case p.or != nil:
		var out []string
		for _, p := range p.or {
			out = append(out, w.pattern(p, unread))
		}
		return strings.Join(out, " | ")
	case p.v != nil:
		return w.named(p.v, unread)
	case p.name != "":
		var of []string
		for _, p := range p.of {
			of = append(of, w.pattern(p, unread))
		}
		if p.name == "(" {
			return "(" + strings.Join(of, ", ") + ")"
		} else if len(of) == 0 {
			return p.name
		}
		return p.name + "(" + strings.Join(of, ", ") + ")"
	}
	return p.text
}

// patternOf makes one that fits any value of a type, or with depth one that perhaps does not.
func (g *knowing) patternOf(t *knownType, depth int) *pattern {
	if depth <= 0 {
		return &pattern{v: g.variable(t)}
	}
	switch t.form {
	case "int", "char", "string":
		if t.bits < 64 {
			one := func() *pattern {
				if t.form == "string" {
					s := pickOf(g, knownStrings...)
					return &pattern{text: fmt.Sprintf("%q", s), is: s}
				}
				x := g.scalar(t)
				for x.run(nil, x) == any(int64(math.MinInt64)) { // which no pattern can say
					x = g.scalar(t)
				}
				v := x.run(nil, x)
				return &pattern{text: x.say(nil, x), is: v}
			}
			a, b := one(), one()
			if g.Intn(2) == 0 && !isTheSame(a.is, b.is) {
				return &pattern{or: []*pattern{a, b}}
			}
			return a
		}
	case "bool":
		b := g.Intn(2) == 0
		return &pattern{text: fmt.Sprint(b), is: b}
	case "cases":
		return g.patternAt(t, g.Intn(len(t.cases)), depth)
	}
	return &pattern{v: g.variable(t)}
}

func (g *knowing) patternAt(t *knownType, at, depth int) *pattern {
	p := &pattern{name: t.cases[at].name, tag: at}
	for _, of := range t.cases[at].of {
		p.of = append(p.of, g.patternOf(of, g.Intn(max(depth, 1))))
	}
	return p
}

func (g *knowing) match() *stmt {
	fits := func(t *knownType) bool { return t.form == "cases" }
	v := g.some(func(v *knownVar) bool {
		return v.constant == nil && (fits(v.t) || g.Intn(4) == 0 && (v.t == knownInt || v.t.form == "string"))
	})
	if v == nil {
		return nil
	}
	moves := false
	if m := g.movable(fits); m != nil && g.Intn(3) == 0 && !m.t.isRecord() {
		v, moves = m, true
	}
	subjects := []*expr{g.read(v)}
	var other *knownVar
	if !moves && g.Intn(3) == 0 {
		if other = g.some(func(v *knownVar) bool { return v.constant == nil && (fits(v.t) || v.t == knownInt) }); other != nil {
			subjects = append(subjects, g.read(other))
		}
	}
	if moves {
		g.moved(v)
	}
	type one struct {
		p     *pattern
		guard bool
	}
	var list []one
	rest := false // the last one fits all
	switch {
	case other != nil:
		for range 1 + g.Intn(3) {
			list = append(list, one{&pattern{name: "(", of: []*pattern{g.patternOf(v.t, 2), g.patternOf(other.t, g.Intn(2))}}, true})
		}
		rest = true
	case v.t.form == "cases":
		for _, at := range g.Perm(len(v.t.cases)) {
			if len(v.t.cases[at].of) > 0 && g.Intn(2) == 0 {
				list = append(list, one{g.patternAt(v.t, at, 3), true})
			}
			if g.Intn(4) == 0 && len(v.t.cases) > 1 {
				rest = true
				continue
			}
			list = append(list, one{g.patternAt(v.t, at, 0), false})
		}
	default:
		list, rest = append(list, one{g.patternOf(v.t, 1), true}, one{g.patternOf(v.t, 0), true}), true
	}
	v.frozen++
	if other != nil {
		other.frozen++
	}
	var patterns []*pattern
	var guards []*expr
	var blocks []*knownBlock
	var binds []*knownVar
	exprs := subjects
	for _, c := range list {
		vars := c.p.vars()
		for _, v := range vars {
			v.owned = moves
		}
		binds = append(binds, vars...)
		var guard *expr
		// Two that look for the same would leave the second one nothing.
		if c.guard {
			was := g.scope
			if !moves { // what moves is not there yet
				g.scope = append(slices.Clone(was), vars...)
			}
			guard = g.truth(1)
			g.scope = was
			exprs = append(exprs, guard)
		}
		patterns, guards = append(patterns, c.p), append(guards, guard)
		blocks = append(blocks, g.block(1+g.Intn(2), nil, vars...))
	}
	if rest {
		patterns, guards, blocks = append(patterns, &pattern{text: "_"}), append(guards, nil), append(blocks, g.block(1+g.Intn(2), nil))
	}
	v.frozen--
	if other != nil {
		other.frozen--
	}
	at := make([]int, len(guards)) // where each guard is among the expressions
	for i, guard := range guards {
		at[i] = slices.Index(exprs, guard)
	}
	s := g.statement(exprs, func(w *knownWriter, s *stmt) {
		of := w.of(s.exprs[0])
		if other != nil {
			of = "(" + of + ", " + w.of(s.exprs[1]) + ")"
		}
		if moves {
			of = "move " + of
		}
		w.line("match %s:", of)
		w.depth++
		for i, p := range patterns {
			known := len(w.scope)
			var unread []*knownVar
			head := w.pattern(p, &unread)
			if at[i] >= 0 && guards[i] != nil {
				head += " if " + w.of(s.exprs[at[i]])
			}
			w.line("case %s:", head)
			w.block(s.blocks[i], unread...)
			w.scope = w.scope[:known]
		}
		w.depth--
	}, func(f *frame, s *stmt) knownLeaving {
		of := f.of(s.exprs[0])
		if other != nil {
			of = &tagged{parts: []any{of, f.of(s.exprs[1])}}
		}
		for i, p := range patterns {
			if p.fits(f, of) && (guards[i] == nil || f.of(s.exprs[at[i]]).(bool)) {
				return f.block(s.blocks[i])
			}
		}
		panic("no case fits")
	})
	s.blocks = blocks
	if moves {
		s.moves = []*knownVar{v}
	}
	return g.hides(s, binds...)
}

// coroutine starts one or several, does something else, and takes what they give.
func (g *knowing) coroutine() *stmt {
	var fit []*knownRoutine
	for _, r := range g.routines {
		if !slices.Contains(r.modes, "mut ") && r != g.itself && !r.gives.lone && !slices.ContainsFunc(r.params, func(v *knownVar) bool { return v.t.lone }) {
			fit = append(fit, r)
		}
	}
	if len(fit) == 0 {
		return nil
	}
	r := pickOf(g, fit...)
	i := g.variable(knownInt)
	many := g.Intn(2) == 0
	was := g.scope
	if many {
		g.scope = append(slices.Clone(was), i)
	}
	args := g.arguments(r, true)
	g.scope = was
	if args == nil {
		return nil
	}
	call := g.callOf(r, args)
	outer := call.outer()
	for _, v := range outer {
		v.frozen++
	}
	n := g.few()
	inner := g.block(1+g.Intn(2), nil)
	for _, v := range outer {
		if !many { // a list of coroutines is not known to be empty behind the loop that waits for them
			v.frozen--
		}
	}
	v := g.variable(r.gives)
	v.owned = true
	loops, stays := g.loops, g.stays
	if many { // whoever leaves the loop leaves some at work
		g.loops, g.stays = 0, true
	}
	after := g.block(1+g.Intn(2), nil, v)
	g.loops, g.stays = loops, stays
	s := g.statement([]*expr{call, n}, func(w *knownWriter, s *stmt) {
		known := len(w.scope)
		name := fmt.Sprintf("team%d", s.id)
		if !many {
			w.line("%s = spawn %s", name, w.of(s.exprs[0]))
			w.line("if true:")
			w.block(s.blocks[0])
			if w.pick(s.id, 18, 2) == 0 {
				w.line("%s = %s.wait()", w.name(v), name)
				known++ // it is known behind this too
				w.line("if true:")
				w.block(s.blocks[1], v)
			} else {
				w.line("match %s.result():", name)
				w.line("    case Ok(%s):", w.name(v))
				w.depth++
				w.block(s.blocks[1], v)
				w.depth--
				w.line("    case Err(_): pass")
			}
			w.scope = w.scope[:known]
			return
		}
		w.line("mut %s: List[Coroutine[%s]] = []", name, r.gives.name)
		var unread []*knownVar
		w.line("for %s in range(%s):", w.named(i, &unread), w.of(s.exprs[1]))
		w.depth++
		w.read(unread)
		w.line("%s.push(spawn %s)", name, w.of(s.exprs[0]))
		w.depth--
		w.line("if true:")
		w.block(s.blocks[0])
		w.line("while len(%s) > 0:", name)
		w.line("    decreases len(%s)", name)
		w.line("    %s = %s.pop().wait()", w.name(v), name)
		w.block(s.blocks[1], v)
		w.scope = w.scope[:known]
	}, func(f *frame, s *stmt) knownLeaving {
		var gave []any
		rounds := int64(1)
		if many {
			rounds = f.of(s.exprs[1]).(int64)
		}
		for n := range rounds {
			f.vars[i] = n
			gave = append(gave, f.of(s.exprs[0]))
		}
		if to := f.block(s.blocks[0]); to != knownGoesOn {
			return to
		}
		for k := len(gave) - 1; k >= 0; k-- {
			f.vars[v] = gave[k]
			switch to := f.block(s.blocks[1]); {
			case to == returns:
				return to
			case to != knownGoesOn:
				return to
			}
		}
		return knownGoesOn
	})
	s.blocks, s.bound = []*knownBlock{inner, after}, true
	return g.hides(s, i, v)
}

// channel sends the elements of a list to a loop.
func (g *knowing) channel() *stmt {
	of := pickOf(g, g.local...)
	if hasForm(of, "Seen", "fn") || of.lone {
		return nil
	}
	list := g.typeNamed("bytes")
	if of != knownByte {
		list = g.with("List", of)
	}
	g.feeds[of] = true
	items := g.value(list, 2)
	x := g.variable(of)
	x.owned = true
	stays := g.stays
	g.stays = true // whoever leaves early leaves the sender with an error
	g.loops++
	body := g.block(1+g.Intn(3), nil, x)
	g.loops--
	g.stays = stays
	room := g.Intn(4)
	s := g.statement([]*expr{items}, func(w *knownWriter, s *stmt) {
		known := len(w.scope)
		w.line("to%d, inbox%[1]d = Channel[%s].new(%d)", s.id, of.name, room)
		w.line("sender%d = spawn feed%d(to%[1]d, %[3]s)", s.id, of.id, w.of(s.exprs[0]))
		w.line("to%d.close()", s.id)
		w.line("for %s in inbox%d:", w.name(x), s.id)
		w.block(s.blocks[0], x)
		w.line("_ = sender%d.wait()", s.id)
		w.scope = w.scope[:known]
	}, func(f *frame, s *stmt) knownLeaving {
		for _, v := range elements(f.of(s.exprs[0])) {
			f.vars[x] = v
			if f.block(s.blocks[0]) == returns {
				panic("a return where there is none")
			}
		}
		return knownGoesOn
	})
	s.blocks, s.bound = []*knownBlock{body}, true
	return g.hides(s, x)
}

const knownHelpers = `fn same[T](move x: T) -> T:
    return x
fn lastOr[T: Clone](xs: List[T], other: T) -> T:
    mut last = other.clone()
    for x in xs:
        last = x.clone()
    return last
fn seenOfAny[T: Seen](x: T, n: int) -> int:
    return x.seen(n)
fn seenOfLeaf(of: int, n: int) -> int:
    leaf = Leaf(of)
    return seenOfAny(leaf, n)
fn parted(n: int, s: string) -> (int, string, bool):
    if n < 0:
        return (-1 - n, s.clone(), true)
    return (n, f"{s}!", false)
fn asInt(x: u64) -> int:
    return x
fn asU64(x: int) -> u64:
    return x
fn asU8(x: int) -> u8:
    return x
fn asU16(x: int) -> u16:
    return x
fn asU32(x: int) -> u32:
    return x
fn textOf(n: int, s: string) -> string:
    return f"{n}{{é{s}"
fn pickOne(n: u64, a: u64, b: u64) -> u64:
    k: u64 = n & 1
    return (a * k + b * (1 - k)) % 0x10000000000000000
fn withCarry(a: u64, b: u64, c: u64) -> u64:
    s: u64 = (a + b) % 0x10000000000000000
    k: u64 = 1 if s < a else 0
    return (c + a + k) % 0x10000000000000000
fn little2(b: bytes, i: int) -> u64:
    return b[i] | b[i + 1] << 8 if 0 <= i <= len(b) - 2 else 7
fn little4(b: bytes, i: int) -> u64:
    return b[i] | b[i + 1] << 8 | b[i + 2] << 16 | b[i + 3] << 24 if 0 <= i <= len(b) - 4 else 7
fn little8(b: bytes, i: int) -> u64:
    if i < 0 or i > len(b) - 8:
        return 7
    return (little4(b, i) | little4(b, i + 4) << 32) % 0x10000000000000000
fn big2(b: bytes, i: int) -> u64:
    return b[i] << 8 | b[i + 1] if 0 <= i <= len(b) - 2 else 7
fn big4(b: bytes, i: int) -> u64:
    return b[i] << 24 | b[i + 1] << 16 | b[i + 2] << 8 | b[i + 3] if 0 <= i <= len(b) - 4 else 7
fn big8(b: bytes, i: int) -> u64:
    if i < 0 or i > len(b) - 8:
        return 7
    return (big4(b, i) << 32 | big4(b, i + 4)) % 0x10000000000000000
`

// write gives the program in one of the ways to say it.
// With exact, it says the types that the language would not find.
func (p *knownProgram) write(seed uint64, exact bool) string {
	p.each(func(b *knownBlock) {
		b.walk(func(x *expr) {
			for _, v := range x.binds {
				v.reads = 0
			}
			if x.v != nil {
				x.v.reads = 0
			}
		}, func(s *stmt) {
			for _, v := range append(slices.Clone(s.declares), s.writes...) {
				v.reads, v.writes = 0, 0
			}
		})
	})
	p.each(func(b *knownBlock) {
		b.walk(func(x *expr) {
			if x.v != nil {
				x.v.reads++
			}
		}, func(s *stmt) {
			for _, v := range s.writes {
				v.writes++
			}
			for _, x := range s.exprs {
				x.walk(func(x *expr) {
					if s.changes && x.v == s.writes[0] {
						x.v.reads--
					}
				})
			}
		})
	})
	w := &knownWriter{seed: seed, exact: exact}
	routine := func(word string, r *knownRoutine) {
		w.names, w.scope = map[*knownVar]string{}, nil
		var params []string
		for i, v := range r.params {
			params = append(params, r.modes[i]+w.name(v)+": "+v.t.name)
		}
		w.line("%s %s(%s) -> %s:", word, r.name, strings.Join(params, ", "), r.gives.name)
		w.depth++
	}
	for _, r := range p.routines {
		if p.isShort && !p.isCalled(r) {
			continue
		}
		routine("fn", r)
		sink := p.sinkOf(r)
		for i, v := range r.params {
			if v.last {
				w.line("decreases %s", w.names[v])
			}
			if v.reads <= 0 && r.modes[i] != "move " {
				w.line("_ = see%d(%s)", v.t.id, w.names[v])
			}
		}
		w.line("mut sum = 0")
		if sink != nil {
			w.names[sink] = "sum"
		}
		w.scope = append(w.scope, "sum")
		for i, v := range r.params {
			if r.modes[i] == "move " && v.reads <= 0 {
				w.line("sum = see%d(%s) %% 1", v.t.id, w.names[v])
			}
		}
		w.statements(r.body)
		w.depth--
	}
	routine("impl", p.f)
	w.line("mut out: List[int] = []")
	if p.xs.reads == 0 {
		w.line("_ = len(xs)")
	}
	if sink := p.sinkOf(p.f); sink != nil {
		w.names[sink] = "out"
	}
	w.scope = append(w.scope, "out")
	w.statements(p.f.body)
	w.line("return out")
	w.depth--
	for _, h := range w.helpers {
		w.WriteString(h)
	}
	w.WriteString(knownHelpers)
	for _, t := range p.g.types {
		w.WriteString(t.seeing())
		fmt.Fprintf(w, "fn own%d(move x: %s) -> %[2]s:\n    return x\n", t.id, t.name)
		switch t.form {
		case "Set":
			fmt.Fprintf(w, "fn made%d(keys: List[%s]) -> %s:\n    mut out: %[3]s = Set.new()\n    for k in keys:\n        _ = out.add(k)\n    return out\n", t.id, t.of[0].name, t.name)
		case "Map":
			fmt.Fprintf(w, "fn made%d(keys: List[%s], move values: List[%s]) -> %s:\n    mut out: %[4]s = Map.new()\n    for i, v in move values:\n        out.put(keys[i], v)\n    return out\n", t.id, t.of[0].name, t.of[1].name, t.name)
		}
		if p.g.feeds[t] {
			list := "List[" + t.name + "]"
			if t == knownByte {
				list = "bytes"
			}
			fmt.Fprintf(w, "fn feed%d(to: Sender[%s], move items: %s) -> int:\n    mut sent = 0\n    for x in move items:\n        if to.send(x) is Ok:\n            sent += 1\n    return sent\n", t.id, t.name, list)
		}
	}
	for _, t := range p.g.types {
		if v := p.g.defaults[t]; v != nil {
			fmt.Fprintf(w, "const %s: %s = %s\n", v.name, t.name, v.says)
		}
	}
	return p.types + w.String()
}

func (p *knownProgram) sinkOf(r *knownRoutine) (sink *knownVar) {
	r.body.walk(func(*expr) {}, func(s *stmt) {
		for _, v := range s.writes {
			if v.name == "sum" || v.name == "out" {
				sink = v
			}
		}
	})
	return sink
}

func (p *knownProgram) isCalled(r *knownRoutine) (is bool) {
	for _, by := range p.routines {
		if by != r && by.id > r.id && !p.isCalled(by) {
			continue
		}
		is = is || by != r && by.calls(r)
	}
	return is || p.f.calls(r)
}

func (r *knownRoutine) calls(other *knownRoutine) (does bool) {
	r.body.walk(func(x *expr) { does = does || x.calls == other }, nil)
	return does
}

func (p *knownProgram) each(do func(b *knownBlock)) {
	for _, r := range p.routines {
		if !p.isShort || p.isCalled(r) {
			do(r.body)
		}
	}
	do(p.f.body)
}

// gives runs the program in Go. It says what goes wrong, if anything does.
func (p *knownProgram) gives(xs []int64) (out []any, wrong *trapped, ends bool) {
	left := 200000
	defer func() {
		switch why := recover().(type) {
		case nil:
		case trapped:
			wrong = &why
		case knownTooLong:
			ends = false
		default:
			panic(why)
		}
	}()
	in := []any{}
	for _, x := range xs {
		in = append(in, x)
	}
	_, f := p.f.call(&left, []any{in})
	if sink := p.sinkOf(p.f); sink != nil {
		out, _ = f.vars[sink].([]any)
	}
	return out, nil, true
}

// mends changes the program where it does what no proof would allow, until it does so for none of
// the inputs, and gives what it answers to each.
func (p *knownProgram) mends(inputs [][]int64) (wants [][]any, ok bool) {
	for range 400 {
		wants = nil
		var wrong *trapped
		for _, xs := range inputs {
			var out []any
			var ends bool
			if out, wrong, ends = p.gives(xs); wrong != nil {
				break
			} else if !ends {
				return nil, false
			}
			wants = append(wants, out)
		}
		if wrong == nil {
			return wants, true
		}
		if wrong.s != nil {
			wrong.s.guarded = true
			continue
		}
		if wrong.x.mend == nil {
			return nil, false
		}
		// Whoever points to it finds what takes its place.
		id, now := wrong.x.id, wrong.x.mend()
		was := *wrong.x
		for _, a := range now.args {
			if a == wrong.x {
				panic("it is a part of itself")
			}
		}
		*wrong.x = *now
		if wrong.x.id = id; was.v != nil {
			panic("a variable is wrong")
		}
	}
	return nil, false
}
