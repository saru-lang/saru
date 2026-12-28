package frontend

import (
	"fmt"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// A parameter that is a function gives its declaration one more type parameter,
// which no program text can name. A function given for it is a record of the
// values that it reads from around it, with one method that computes it. So
// each use has code of its own, and a call of it is a call like any other.

// signature is what a parameter that is a function takes and gives.
type signature struct {
	takes []*core.Type
	gives *core.Type
	// moves says which values the function gets to own, or is nil if it only looks at all.
	moves []bool
}

func (s *signature) owns(i int) bool { return s != nil && i < len(s.moves) && s.moves[i] }

func (s *signature) String() string {
	names := make([]string, len(s.takes))
	for i, t := range s.takes {
		names[i] = t.String()
		if s.owns(i) {
			names[i] = "move " + names[i]
		}
	}
	return "fn(" + strings.Join(names, ", ") + ") -> " + s.gives.String()
}

// mode is how the function is given a value.
func (s *signature) mode(i int) core.Mode {
	if s.owns(i) {
		return core.Own
	}
	return unsettled
}

// apply is the name of that one method.
const apply = "call"

// taking and giving name the types of such a function, and holding those of
// the values that it holds.
func taking(i int) string  { return fmt.Sprintf("%d'", i) }
func holding(i int) string { return fmt.Sprintf("c%d'", i) }

const giving = "r'"

// hidden is the type parameter for a parameter that is a function.
func hidden(param string) string { return "fn " + param }

func named(name string) *core.Type { return &core.Type{Kind: core.Named, Name: name} }

// signature parses what follows the name of such a parameter.
func (p *parser) signature() *signature {
	p.expect("fn")
	s := &signature{}
	p.list("(", ")", func() {
		if at := p.peek(); p.accept("move") {
			if p.spec {
				core.Fail(at.pos, "syntax", "move is about memory, so it belongs in the impl")
			}
			s.moves = append(s.moves, make([]bool, len(s.takes)+1-len(s.moves))...)
			s.moves[len(s.takes)] = true
		}
		s.takes = append(s.takes, p.typ())
	})
	p.expect("->")
	s.gives = p.gives()
	return s
}

// nameless parses fn(x, y) = EXPR.
func (p *parser) nameless(at token) *core.Expr {
	arm := &core.Arm{Pos: at.pos}
	from := p.at - 1
	p.out.verbatim()
	defer func() { p.out.thaw(from, p.at) }()
	p.list("(", ")", func() {
		n := p.fresh()
		if slices.Contains(arm.Binds, n.text) {
			core.Fail(n.pos, "duplicate", "parameter %s is declared twice", n.text)
		}
		arm.Binds = append(arm.Binds, n.text)
	})
	p.expect("=")
	arm.Result = p.expr()
	e := node(core.Lambda, at.pos)
	e.Arms = []*core.Arm{arm}
	e.Name = written(p.toks[from:p.at])
	return e
}

// longName is how much of the text of a nameless function is its name.
const longName = 200

// written gives the text of an expression back, for messages. Of a long one it gives the
// beginning, and closes the brackets there.
func written(toks []token) string {
	var b strings.Builder
	last, open := "", ""
	for _, t := range toks {
		if b.Len() > longName {
			return b.String() + " ..." + open
		}
		if at := strings.Index("([{", t.text); t.kind != 't' && len(t.text) == 1 && at >= 0 {
			open = ")]}"[at:at+1] + open
		} else if t.kind != 't' && open != "" && t.text == open[:1] {
			open = open[1:]
		}
		text := t.text
		if t.kind == 't' {
			text = fmt.Sprintf("%q", text)
		}
		tight := last == "" || last == "(" || last == "[" || last == "." || strings.Contains(")],.:", text) ||
			(text == "(" || text == "[") && !strings.Contains(" and or not if else in is = , ", " "+last+" ") && !strings.ContainsAny(last, "+-*/%<>=&|^")
		if !tight {
			b.WriteByte(' ')
		}
		b.WriteString(text)
		last = text
	}
	return b.String()
}

// means gives the types of a signature their meaning.
func (c *checker) means(s *signature, at context, machine bool) *signature {
	out := &signature{}
	of := func(t *core.Type) (r *core.Type) {
		if !machine {
			t = meant(t)
		}
		c.in(at, func() { r = c.resolve(core.Pos{}, t, machine) })
		return r
	}
	for _, t := range s.takes {
		out.takes = append(out.takes, of(t))
	}
	out.gives = of(s.gives)
	if machine {
		out.moves = s.moves
	}
	return out
}

// function gives the signature of a type whose values are functions, or nil.
func (c *checker) function(t *core.Type) *signature {
	if t != nil && t.Kind == core.Lent {
		t = t.Elem
	}
	if t == nil || t.Kind != core.Named {
		return nil
	}
	if of := c.opaque[t.Name]; of != nil {
		return of.sig
	}
	m := c.made[t.Name]
	if m.of == nil || !m.of.nameless {
		return nil
	}
	return &signature{m.args[:m.of.takes], m.args[m.of.takes], m.of.moves}
}

// anyFunction stands in for a function that is a parameter, where the code of
// the declaration is checked for all of them at once.
func (c *checker) anyFunction(p typeParam, at context) *core.Type {
	s := c.means(p.sig, at, true)
	name := strings.TrimPrefix(p.name, hidden("")) + ": " + s.String()
	if c.prog.Type(name) == nil {
		c.prog.AddType(&core.TypeDecl{Name: name, Opaque: true, Speaks: append(slices.Clone(s.takes), s.gives)})
		c.opaque[name] = calledBy(name, s, at.mod)
	}
	return named(name)
}

// calledBy is the interface that functions with a signature have.
func calledBy(name string, s *signature, mod *module) *interfaceDecl {
	of := &interfaceDecl{decl: decl{mod: mod, with: map[string]*core.Type{giving: s.gives}}, name: name, sig: s}
	f := &fnDecl{decl: of.decl, Fn: &core.Fn{Name: apply, Result: named(giving), Params: []core.Param{{Name: "self", Type: named(selfType), Mode: unsettled}}}}
	for i, t := range s.takes {
		of.with[taking(i)] = t
		f.Params = append(f.Params, core.Param{Name: taking(i), Type: named(taking(i)), Mode: s.mode(i)})
	}
	of.defs = []*defDecl{f.def()}
	f.Ensures = []*core.Expr{f.equals()}
	of.fns = []*fnDecl{f}
	return of
}

// applied turns key(x), where key is a variable that holds a function, into a
// call of its method.
func (c *checker) applied(e *core.Expr) {
	if e.Kind != core.Call || e.Index == resolved {
		return
	}
	if b := c.scope[e.Name]; b != nil && c.function(b.typ) != nil {
		unnamed(e)
		if s := c.function(b.typ); len(s.takes) != len(e.Args) {
			core.Fail(e.Pos, "type", "%s takes %d arguments, found %d", e.Name, len(s.takes), len(e.Args))
		}
		v := node(core.Var, e.Pos)
		v.Name = e.Name
		e.Kind, e.Name, e.Args = core.Method, apply, append([]*core.Expr{v}, e.Args...)
	}
}

// functions finds the type arguments of a call that are functions, and what
// their results make of the others.
func (c *checker) functions(e *core.Expr, d decl, ps []core.Param, args []*core.Expr, solved map[string]*core.Type, machine bool) {
	at := context{mod: d.mod}
	missing := func(t *core.Type) (name string) {
		for _, q := range d.params {
			if solved[q.name] == nil && speaks(t, q.name) {
				name = q.name
			}
		}
		return name
	}
	for _, q := range d.params {
		if q.sig == nil {
			continue
		}
		given := slices.IndexFunc(ps, func(p core.Param) bool { return p.Type.Name == q.name })
		if given >= len(args) {
			return // the number of arguments is wrong
		}
		x := args[given]
		if s := c.function(solved[q.name]); s != nil {
			if machine {
				c.onlyLends(x, q.sig, s.takes, s.owns)
			}
			c.alike(at, q.sig, s, solved)
			continue
		}
		c.eta(x, len(q.sig.takes))
		if x.Kind != core.Lambda {
			core.Fail(x.Pos, "type", "%s is a function: give a parameter that is one, the name of a fn, or a nameless one, as in fn(x) = x + 1", ps[given].Name)
		}
		for _, t := range q.sig.takes {
			if n := missing(t); n != "" {
				core.Fail(e.Pos, "type", "the type %s of %s is not known here; write it in brackets", n, e.Name)
			}
		}
		in := context{mod: d.mod, args: map[string]*core.Type{}}
		for n, t := range solved {
			if t != nil {
				in.args[n] = t
			}
		}
		gives := q.sig.gives
		if missing(gives) != "" {
			gives = nothing
		}
		s := c.means(&signature{q.sig.takes, gives, q.sig.moves}, in, machine)
		if name, ok := strings.CutPrefix(x.Name, hidden("")); ok && machine {
			if f := c.fns[c.absolute(name)]; f != nil {
				c.onlyLends(&core.Expr{Pos: x.Pos, Name: name}, q.sig, s.takes, func(i int) bool { return i < len(f.Params) && f.Params[i].Mode == core.Own })
			}
		}
		t := c.nameless(x, s, machine, false)
		solved[q.name] = t
		c.unify(at, q.sig.gives, c.function(t).gives, solved)
	}
}

// onlyLends refuses a function that owns what it is given where it would only be lent that.
func (c *checker) onlyLends(e *core.Expr, as *signature, takes []*core.Type, owns func(int) bool) {
	for i, t := range takes {
		if owns(i) && !as.owns(i) && c.prog.Owns(t) {
			core.Fail(e.Pos, "moved", "%s takes the %s that it is given to own it, and here it is only lent one; the parameter would have to be a fn(move …), or clone it in fn(x) = %s(x.clone())", e.Name, t, e.Name)
		}
	}
}

// alike finds what the type parameters in one signature must be for it to mean
// another one.
func (c *checker) alike(at context, s, found *signature, solved map[string]*core.Type) {
	for i, t := range s.takes {
		if i < len(found.takes) {
			c.unify(at, t, found.takes[i], solved)
		}
	}
	c.unify(at, s.gives, found.gives, solved)
}

func speaks(t *core.Type, name string) bool {
	return t != nil && (t.Kind == core.Named && t.Name == name || speaks(t.Elem, name) || slices.ContainsFunc(t.Args, func(a *core.Type) bool { return speaks(a, name) }))
}

// comparable refuses to compare functions.
func (c *checker) comparable(e *core.Expr) {
	if t := e.Args[0].Type; c.function(t) != nil && c.mixes[t.Name] == nil {
		core.Fail(e.Pos, "type", "functions cannot be compared")
	}
}

// eta makes the name of a fn, where a function is wanted, a function that
// calls it.
func (c *checker) eta(e *core.Expr, takes int) {
	name := e.Name
	switch {
	case e.Kind == core.Field && e.Args[0].Kind == core.Var && c.scope[e.Args[0].Name] == nil:
		if _, ok := c.at.mod.uses[e.Args[0].Name]; !ok {
			return
		}
		name = e.Args[0].Name + "." + name
	case e.Kind != core.Var || c.scope[name] != nil:
		return
	}
	c.here = e.Pos
	if full := c.absolute(name); c.fns[full] == nil && c.defs[full] == nil && c.specs[full] == nil {
		core.Fail(e.Pos, "unknown-name", "there is no fn named %s", name)
	}
	*e = *caller(e.Pos, name, takes)
}

// caller is a nameless function that does no more than call the one with a name.
func caller(pos core.Pos, name string, takes int) *core.Expr {
	call := node(core.Call, pos)
	call.Name = name
	arm := &core.Arm{Pos: pos, Result: call}
	for i := range takes {
		arm.Binds = append(arm.Binds, taking(i))
		call.Args = append(call.Args, variableAt(pos, taking(i)))
	}
	return &core.Expr{Kind: core.Lambda, Pos: pos, Name: hidden(name), Arms: []*core.Arm{arm}}
}

// onlyLent says that e is a parameter that is any function at all, where one is
// wanted that is kept. A promise is about whatever is given for it, and its impl
// takes the function to own it.
func (c *checker) onlyLent(e *core.Expr) bool {
	if e.Kind != core.Var || c.scope[e.Name] == nil {
		return false
	}
	t := seenAs(c.scope[e.Name].typ)
	return t != nil && t.Kind == core.Named && c.mixes[t.Name] == nil && c.opaque[t.Name] != nil && c.opaque[t.Name].sig != nil
}

// reading is what a nameless function reads from around it.
type reading struct {
	c      *checker
	binds  []string
	values []*core.Expr
	keys   []string
	// module says that names of the module are used, and types which type
	// parameters.
	module bool
	types  []string
	key    strings.Builder
	// kept says that the function owns what it reads. A number is a value of its
	// own wherever it stands, and of anything else it takes the whole variable.
	kept bool
}

// nameless gives the type of the function that e writes, which takes what s
// says and gives it, or anything if s gives nothing.
//
// One that is kept owns what it reads, and has a declaration of its own for code
// that runs.
func (c *checker) nameless(e *core.Expr, s *signature, machine, kept bool) *core.Type {
	arm := e.Arms[0]
	if len(arm.Binds) != len(s.takes) {
		core.Fail(e.Pos, "type", "this function takes %d parameters, and %d are wanted", len(arm.Binds), len(s.takes))
	}
	r := &reading{c: c, binds: arm.Binds, kept: kept}
	var gives *core.Type
	var meaning, code *core.Expr
	inner := false
	c.shadow(func() {
		// It is checked where it stands, with what can be seen from there.
		c.inner = &inner
		c.bindAll(e, s, machine)
		if gives = s.gives; c.function(gives) == nil && !(isBytes(gives) && c.wording(arm.Result, machine)) {
			// Else the body may be one more function, or a text that is what is wanted.
			gives = c.kind(arm.Result, machine)
		}
		meaning = r.meaning(arm.Result, nil)
		code = r.code(arm.Result, nil)
	})
	if s.gives.Kind != core.Unit {
		gives = s.gives
	} else if gives.Kind == core.Slice {
		gives = &core.Type{Kind: core.Vec, Elem: gives.Elem}
	}
	if gives.Kind == core.Unit {
		core.Fail(arm.Result.Pos, "type", "this function gives no value")
	}
	if machine && c.prog.Views(gives) && !c.prog.Generic(gives) {
		core.Fail(arm.Result.Pos, "reference", "a nameless function cannot give a view")
	}
	args := append(slices.Clone(s.takes), gives)
	for _, n := range r.types {
		t := c.at.args[n]
		if !machine {
			t = t.Logic()
		}
		args = append(args, t)
	}
	for _, v := range r.values {
		t := c.kind(v, machine)
		if t.IsEnd() {
			core.Fail(v.Pos, "channel", "a nameless function cannot use an end of a channel")
		}
		if t.Kind == core.Atomic {
			core.Fail(v.Pos, "shared", "a nameless function cannot use an Atomic; get what it has first")
		}
		if kept && machine && c.function(t) == nil && c.lentHere(v, t) {
			core.Fail(v.Pos, "moved", "%[1]s is only lent here, so a function that is kept cannot hold it, and %[1]s.clone() within that function comes too late; ahead of it, give it a copy with a name of its own, as in own = %[1]s.clone()", v.Name)
		}
		if t.Kind == core.Slice {
			t = &core.Type{Kind: core.Vec, Elem: t.Elem}
		}
		if kept && machine && c.function(t) != nil && c.mixes[t.Name] == nil {
			core.Fail(v.Pos, "type", "%s is a function that is only lent here, so another one cannot keep it; write move before the parameter", way(v)[strings.IndexByte(way(v), ' ')+1:])
		}
		args = append(args, t)
	}
	d := &nameless{decl: decl{mod: c.at.mod, pos: e.Pos}, name: strings.ReplaceAll(e.Name, ".", core.Dot), takes: len(s.takes)}
	if inner {
		d.owner = c.owner
	}
	key := fmt.Sprint(d.takes, " ", r.key.String(), " of ", d.owner)
	if r.module {
		key += " in " + c.at.mod.path
	}
	for i, n := range r.binds {
		d.binds = append(d.binds, core.Param{Name: n, Type: d.add(taking(i)), Mode: unsettled})
	}
	d.add(giving)
	for _, n := range r.types {
		d.add(n)
	}
	for i := range r.values {
		d.fields = append(d.fields, core.Param{Name: holding(i), Type: d.add(holding(i))})
	}
	of := c.lambdas[key]
	if of == nil {
		of = c.meansOf(d, meaning)
		c.lambdas[key] = of
	}
	if machine {
		// The same can be written in several ways.
		r.key.Reset()
		r.text(code)
		key += " as " + r.key.String() + " in " + c.at.mod.path
		if kept {
			key += " kept"
		}
		if slices.Contains(s.moves, true) {
			key += fmt.Sprint(" moves ", s.moves)
		}
		means := of
		if of = c.lambdas[key]; of == nil {
			for i := range d.binds {
				d.binds[i].Mode = s.mode(i)
			}
			of = c.runsOf(d, means, code)
			of.moves = s.moves
			of.kept = kept
			c.lambdas[key] = of
		}
	}
	return c.instance(e.Pos, of, args, machine)
}

// lentHere says that a variable of type t is a view, or a parameter without move, of
// what has memory, so that nothing can become its owner.
func (c *checker) lentHere(v *core.Expr, t *core.Type) bool {
	if v.Kind != core.Var || t.Kind == core.Slice {
		return v.Kind == core.Var
	}
	if t.Kind == core.Lent {
		return c.prog.Owns(t.Elem)
	}
	b := c.scope[v.Name]
	return b != nil && (b.mode == core.Ref || b.mode == core.MutRef) && c.prog.Owns(t)
}

// bindAll declares the parameters of a nameless function.
func (c *checker) bindAll(e *core.Expr, s *signature, machine bool) {
	ps := make([]core.Param, len(s.takes))
	for i, t := range s.takes {
		ps[i] = core.Param{Name: e.Arms[0].Binds[i], Type: t, Mode: s.mode(i)}
	}
	for i, p := range c.settle(e.Pos, ps) {
		if p.Mode == core.Own && c.prog.Owns(p.Type) && !s.owns(i) {
			p.Mode = core.Ref
		}
		b := &binding{id: c.unique(p.Name), typ: p.Type, mode: p.Mode, owned: p.Private, ghost: !machine}
		c.scope[p.Name] = b
		if s.owns(i) && c.prog.Owns(p.Type) {
			c.live[b.id] = true
		}
	}
}

// nameless is what the two declarations of a nameless function share: the one
// that specifications have, and the one of code that runs.
type nameless struct {
	decl
	name          string
	binds, fields []core.Param
	takes         int
	owner         string
}

func (d *nameless) add(n string) *core.Type {
	d.params = append(d.params, typeParam{name: n})
	return named(n)
}

func (c *checker) declareNameless(d *nameless, name string, body *core.Expr) (*typeEntry, *typeDecl, *fnDecl) {
	self := named(name)
	for _, q := range d.params {
		self.Args = append(self.Args, named(q.name))
	}
	of := &typeEntry{name: name, params: d.params, nameless: true, takes: d.takes}
	c.types[name] = of
	f := &fnDecl{decl: d.decl, pure: body, spec: true, nameless: true, owner: d.owner,
		Fn: &core.Fn{Pos: d.pos, Name: name + "." + apply, Self: name, Result: named(giving)}}
	f.Params = append([]core.Param{{Name: "self", Type: self, Mode: unsettled}}, d.binds...)
	return of, &typeDecl{decl: d.decl, TypeDecl: &core.TypeDecl{Pos: d.pos, Name: name, Struct: true}}, f
}

// meansOf declares a nameless function as specifications have it.
func (c *checker) meansOf(d *nameless, body *core.Expr) *typeEntry {
	name := d.name
	for c.types[name] != nil {
		name += "'"
	}
	of, t, f := c.declareNameless(d, name, body)
	of.logic, t.Logic = t, []core.Variant{{Name: name, Fields: d.fields}}
	def := f.def()
	def.nameless, def.owner = true, d.owner
	c.defs[f.Name] = def
	return of
}

// runsOf declares a nameless function for code that runs.
func (c *checker) runsOf(d *nameless, means *typeEntry, body *core.Expr) *typeEntry {
	name := means.name + stored
	for c.types[name] != nil {
		name += "'"
	}
	of, t, f := c.declareNameless(d, name, body)
	of.machine, of.means = t, means
	t.Machine = []core.Variant{{Name: name, Fields: d.fields}}
	t.Model = body // model makes it for each instance
	f.Body = []*core.Stmt{{Kind: core.Return, Pos: body.Pos, Expr: body}}
	f.Ensures = []*core.Expr{f.equals()}
	c.fns[f.Name] = f
	return of
}

// kind gives the type of e, in promises and proofs of what it stands for, and
// leaves no trace.
func (c *checker) kind(e *core.Expr, machine bool) *core.Type {
	t, bad := c.attempt(duplicate(e), machine)
	if bad != nil {
		core.Fail(bad.Pos, bad.Code, "%s", bad.Message)
	}
	if !machine {
		t = c.stands(t)
	}
	return t
}

// model gives what an impl stands for in specifications.
func (c *checker) model(m made, pos core.Pos) *core.Expr {
	if !m.of.nameless {
		return duplicate(m.of.machine.Model)
	}
	args := make([]*core.Type, len(m.args))
	for i, a := range m.args {
		args[i] = c.stands(a)
	}
	of := m.of.means
	out := node(core.Make, pos)
	out.Name, out.Type = of.name, c.instance(pos, of, args, false)
	for _, f := range of.logic.Logic[0].Fields {
		out.Args = append(out.Args, held(f.Name, pos))
	}
	return out
}

// held is a value that a nameless function holds, as its body sees it.
func held(name string, pos core.Pos) *core.Expr {
	self, out := node(core.Var, pos), node(core.Field, pos)
	self.Name, out.Name, out.Args = "self", name, []*core.Expr{self}
	return out
}

// around says that a name is a variable that a nameless function reads.
func (r *reading) around(n string, local []string) bool {
	c := r.c
	b := c.scope[n]
	return !slices.Contains(local, n) && !slices.Contains(r.binds, n) && (b != nil || n == "result" && c.result != nil || c.effectsHere(n))
}

// held gives the place of a value from around the function, if e is one: a
// variable or a field of one.
func (r *reading) held(e *core.Expr, local []string) *core.Expr {
	root := e
	for root.Kind == core.Field {
		root = root.Args[0]
	}
	if root.Kind != core.Var && root.Kind != core.Old || !r.around(root.Name, local) {
		return nil
	}
	if r.kept && e.Kind == core.Field {
		if k := r.c.kind(e, false).Kind; k != core.Int && k != core.Bool && k != core.Float {
			return nil
		}
	}
	key := way(e)
	i := slices.Index(r.keys, key)
	if i < 0 {
		i = len(r.keys)
		r.keys, r.values = append(r.keys, key), append(r.values, e)
	}
	return held(holding(i), e.Pos)
}

// parts reads what is in e, where more names may be bound.
func parts(e *core.Expr, local []string, read func(e *core.Expr, local []string) *core.Expr) *core.Expr {
	out := *e
	out.Args, out.Arms = make([]*core.Expr, len(e.Args)), nil
	bound := 0
	switch e.Kind {
	case core.All, core.Any, core.LetIn, core.Total, core.Each:
		if bound = 1; e.Index == core.Filtered && (e.Kind == core.Total || e.Kind == core.Each) {
			bound = 2
		}
	}
	for i, a := range e.Args {
		in := local
		if i >= len(e.Args)-bound {
			in = append(local[:len(local):len(local)], e.Name)
		}
		out.Args[i] = read(a, in)
	}
	for _, a := range e.Arms {
		arm := *a
		arm.Result = read(a.Result, append(local[:len(local):len(local)], a.Binds...))
		out.Arms = append(out.Arms, &arm)
	}
	return &out
}

// code gives the body of a nameless function in terms of the values that it
// holds.
func (r *reading) code(e *core.Expr, local []string) *core.Expr {
	if e.Kind == core.Call && r.around(e.Name, local) && r.c.function(r.c.scope[e.Name].typ) != nil {
		e = duplicate(e)
		r.c.applied(e)
	}
	if h := r.held(e, local); h != nil {
		return h
	}
	return parts(e, local, r.code)
}

// meaning does the same for specifications, with full names, and writes down
// in the key all that tells one function from others.
func (r *reading) meaning(e *core.Expr, local []string) *core.Expr {
	c := r.c
	switch {
	case e.Kind == core.Call && r.around(e.Name, local) && c.function(c.scope[e.Name].typ) != nil:
		e = duplicate(e)
		c.applied(e)
	case e.Kind == core.Call && e.Index != spelled:
		x := *e
		c.here = e.Pos
		x.Name, x.Index = c.absolute(e.Name), spelled
		e = &x
	case e.Kind == core.Method:
		if name, given, ok := c.method(e); ok {
			x := *e
			c.here = e.Pos
			x.Kind, x.Name, x.Targs, x.Args, x.Index = core.Call, c.absolute(name), given, e.Args[1:], spelled
			e = &x
		} else if slices.ContainsFunc(local, func(n string) bool { return names(e.Args[0], n) }) {
			// The type of a name that is bound in here is not known yet.
		} else if t, bad := c.attempt(duplicate(e.Args[0]), false); bad == nil {
			if x := c.said(e, t); x != nil {
				e = x
			}
		}
	}
	if h := r.held(e, local); h != nil {
		fmt.Fprintf(&r.key, "(held %s)", h.Name)
		return h
	}
	name := e.Name
	switch {
	case e.Kind == core.Var && slices.Contains(r.binds, name) && !slices.Contains(local, name):
		name = taking(slices.Index(r.binds, name))
	case e.Kind == core.Var && !slices.Contains(local, name) || e.Kind == core.Is || e.Kind == core.Case:
		r.module = true
		if c.at.args[name] != nil && !slices.Contains(r.types, name) {
			r.types = append(r.types, name)
		}
	case e.Kind == core.Lambda:
		name = ""
	}
	x := *e
	x.Name = name
	r.head(&x)
	for _, t := range e.Targs {
		r.module = true
		r.typed(t)
	}
	out := parts(e, local, func(e *core.Expr, local []string) *core.Expr {
		r.key.WriteByte('|')
		return r.meaning(e, local)
	})
	r.key.WriteByte(')')
	return out
}

// head writes what an expression is, but for its parts.
func (r *reading) head(e *core.Expr) {
	fmt.Fprintf(&r.key, "(%d %q %d %d %v", e.Kind, e.Name, e.Index, e.Variant, e.Num)
	for _, a := range e.Arms {
		fmt.Fprintf(&r.key, " %q %q", a.Name, a.Binds)
	}
}

// text writes an expression down.
func (r *reading) text(e *core.Expr) {
	r.head(e)
	for _, t := range e.Targs {
		r.typed(t)
	}
	for _, a := range e.Args {
		r.text(a)
	}
	for _, a := range e.Arms {
		r.text(a.Result)
	}
	r.key.WriteByte(')')
}

// said gives what a call of a method stands for, if the method ensures that
// its result equals something.
func (c *checker) said(e *core.Expr, t *core.Type) *core.Expr {
	m := c.made[t.Name].of
	if t.Kind != core.Named || m == nil || c.defs[m.name+"."+e.Name] != nil {
		return nil
	}
	f := c.methodOf(m, e.Name)
	if f == nil || len(f.Params) != len(e.Args) || f.Params[0].Name != "self" {
		return nil
	}
	return c.answer(e, f)
}

// keptAs gives the type that a field is stored with if e, which was checked, reads one of a
// value that is stored in another way than promises see it, or nil. There the field is but what it stands for,
// and the code that is spoken of calls the methods of the type that it has.
func (c *checker) keptAs(e *core.Expr) *core.Type {
	if e.Kind != core.Field {
		return nil
	}
	by := e.Args[0]
	if len(by.Args) != 1 || by.Kind != core.Model && (by.Kind != core.Call || !strings.HasPrefix(by.Name, core.Meaning)) {
		return nil
	}
	var is *core.Type
	for _, v := range c.prog.Type(by.Args[0].Type.Name).Logic {
		for _, f := range v.Fields {
			switch {
			case f.Name != e.Name:
			case f.Type.Kind != core.Named || is != nil && !core.Same(is, f.Type):
				return nil // cases have fields of this name that differ
			default:
				is = f.Type
			}
		}
	}
	return is
}

// saidOfType gives the same for a function of a type that is called on no value, as
// Items.of(xs) is. A promise in spec.sa does not rest on what an impl ensures.
func (c *checker) saidOfType(e *core.Expr) *core.Expr {
	if c.judged {
		return nil
	}
	full := c.full(e)
	at := strings.LastIndexByte(full, '.')
	if at < 0 || c.defs[full] != nil || c.types[full[:at]] == nil {
		return nil
	}
	f := c.methodOf(c.types[full[:at]], full[at+1:])
	if f == nil { // the impl has fields of its own
		f = c.fns[full[:at]+stored+full[at:]]
	}
	if f == nil || len(f.Params) != len(e.Args) || len(f.Params) > 0 && f.Params[0].Name == "self" {
		return nil
	}
	return c.answer(e, f)
}

// answer puts the arguments of a call into what f ensures that its result equals.
func (c *checker) answer(e *core.Expr, f *fnDecl) *core.Expr {
	if f.Proof || len(e.Targs) > 0 {
		return nil
	}
	by := map[string]*core.Expr{}
	for i, p := range f.Params {
		if p.Mode == core.MutRef || p.Ghost {
			return nil
		}
		by[p.Name] = e.Args[i]
	}
	var put func(x *core.Expr) *core.Expr
	put = func(x *core.Expr) *core.Expr {
		out := *x
		out.Pos, out.Args = e.Pos, nil
		switch x.Kind {
		case core.Var:
			if by[x.Name] == nil {
				return nil
			}
			return duplicate(by[x.Name])
		case core.Call:
			if len(x.Targs) > 0 {
				return nil
			}
			c.here = core.Pos{}
			c.in(context{mod: f.mod}, func() { out.Name, out.Index = c.absolute(x.Name), spelled })
			if c.defs[out.Name] == nil {
				return nil
			}
		case core.Num, core.Truth, core.Text, core.Real, core.Neg, core.Not, core.Add, core.Sub, core.Mul, core.Div, core.Mod,
			core.Eq, core.Ne, core.Lt, core.Le, core.And, core.Or, core.Cond, core.Index, core.SliceOf, core.Len, core.Field:
		default:
			return nil
		}
		for _, a := range x.Args {
			b := put(a)
			if b == nil {
				return nil
			}
			out.Args = append(out.Args, b)
		}
		return &out
	}
	for _, x := range f.Ensures {
		if x.Kind == core.Eq && x.Args[0].Kind == core.Var && x.Args[0].Name == "result" {
			if out := put(x.Args[1]); out != nil {
				return out
			}
		}
	}
	return nil
}

func (r *reading) typed(t *core.Type) {
	if t == nil {
		return
	}
	fmt.Fprintf(&r.key, "<%s>", t)
	if t.Kind == core.Named && r.c.at.args[t.Name] != nil && !slices.Contains(r.types, t.Name) {
		r.types = append(r.types, t.Name)
	}
	r.typed(t.Elem)
	for _, a := range t.Args {
		r.typed(a)
	}
}

func way(e *core.Expr) string {
	if e.Kind == core.Field {
		return way(e.Args[0]) + "." + e.Name
	}
	return fmt.Sprintf("%d %s", e.Kind, e.Name)
}

// holds turns a nameless function into the record of what it holds.
func (c *checker) holds(e *core.Expr, want *core.Type, machine bool) {
	known := e.Kind == core.Var && (e.Name == "result" && c.result != nil || c.effectsHere(e.Name))
	kept := c.functional(want)
	if kept && !known {
		s := c.function(want)
		if c.onlyLent(e) {
			if machine {
				core.Fail(e.Pos, "type", "%s is a function that is only lent here, so nothing can keep it; write move before the parameter", e.Name)
			}
			*e = *caller(e.Pos, e.Name, len(s.takes))
		}
		if c.eta(e, len(s.takes)); e.Kind == core.Lambda {
			want = c.nameless(e, s, machine, true)
		}
	}
	if e.Kind != core.Lambda {
		return
	}
	if want == nil || c.made[want.Name].of == nil || !c.made[want.Name].of.nameless {
		core.Fail(e.Pos, "type", "the type of this function is not known here; give it a name with its type, as in f: fn(int) -> int = fn(x) = x + 1")
	}
	r := &reading{c: c, binds: e.Arms[0].Binds, kept: kept}
	c.shadow(func() {
		c.bindAll(e, c.function(want), c.made[want.Name].of.machine != nil)
		r.meaning(e.Arms[0].Result, nil)
		r.code(e.Arms[0].Result, nil)
	})
	c.called = append(c.called, making+want.Name)
	*e = core.Expr{Kind: core.Make, Pos: e.Pos, Type: want, Name: c.made[want.Name].of.name, Args: duplicates(r.values)}
}

// own makes a function that gives a part of what it looks at give a copy.
func own(e *core.Expr) *core.Expr {
	switch e.Kind {
	case core.Var, core.Field, core.Index, core.SliceOf:
		copied := node(core.Method, e.Pos, e)
		copied.Name = "clone"
		return copied
	case core.Cond:
		e.Args[1], e.Args[2] = own(e.Args[1]), own(e.Args[2])
	}
	return e
}
