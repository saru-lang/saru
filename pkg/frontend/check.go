package frontend

import (
	"cmp"
	"fmt"
	"maps"
	"math/big"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

var (
	boolean  = &core.Type{Kind: core.Bool}
	integer  = &core.Type{Kind: core.Int}
	word64   = &core.Type{Kind: core.I64}
	long     = &core.Type{Kind: core.U64}
	float    = &core.Type{Kind: core.Float}
	octet    = &core.Type{Kind: core.U8}
	nothing  = &core.Type{Kind: core.Unit}
	text     = &core.Type{Kind: core.List, Elem: octet.Logic()}
	ownBytes = &core.Type{Kind: core.Vec, Elem: octet}
	peekText = &core.Type{Kind: core.Slice, Elem: octet}
)

type binding struct {
	id     string
	typ    *core.Type
	mode   core.Mode
	mut    bool
	ghost  bool
	param  bool
	bound  bool
	frozen bool
	index  bool // of a for loop, which nothing else moves on
	// owned says that a slice parameter was declared as a sequence.
	owned bool
	// later is the statement that names a value which a match after it gives.
	later *core.Stmt
}

// declared is the type the program text gives a variable.
func (b *binding) declared() *core.Type {
	if b.owned {
		return &core.Type{Kind: core.Vec, Elem: b.typ.Elem}
	}
	return b.typ
}

// waiting is a loop that has to wait for something, and what it calls.
type waiting struct {
	pos   core.Pos
	calls []string
}

type checker struct {
	shadowed   bool                // what is found now is thrown away
	pastForm   map[core.Pos]bool   // the functions with a mistake of form past which they are read
	changed    map[string]bool     // the values without a name that a method changes
	mistakes   *mistakes           // those that were passed by, or nil if the first one ends it
	chosen     func(core.Pos) bool // which functions to load by their place, or nil for all
	without    map[core.Pos]int    // the functions of which something is left out, see Others
	absent     []lost              // what they are called there, with all else that is left out
	prog       *core.Program
	mods       map[string]*module
	types      map[string]*typeEntry
	variants   map[string]variantRef
	interfaces map[string]*interfaceDecl
	defs       map[string]*defDecl
	specs      map[string]*specDecl
	fns        map[string]*fnDecl
	made       map[string]made
	opaque     map[string]*interfaceDecl
	calls      map[string][]string
	promised   map[string][]string
	required   map[string][]string
	waiting    []waiting
	standing   map[string]standing // the structs that say what they stand for
	proofOnly  map[string]bool     // what interfaces promise for proofs alone
	gathers    map[string]string
	writers    map[string]*writer   // for the defs of gathers, also of those met while something is tried
	listing    map[parameter]bool   // what lists found
	brief      map[string]bool      // the defs of nameless functions
	texts      map[string]*constant // the texts that are written out, as strings
	spelled    int                  // how many of their calls were spelled out
	mixes      map[string]*mixed    // the interfaces that are types of values
	mixing     []*mixed
	compared   []comparison
	modelling  map[string]bool       // the structs whose meaning is being worked out
	again      map[string]bool       // the defs for that being made, and whether they call themselves
	itself     map[string]bool       // those that do
	grows      bool                  // whether a type was met that needs itself for ever larger types
	lambdas    map[string]*typeEntry // nameless functions by what they do
	// over names the parameter that such a def goes over.
	over map[string]string
	// elements says to which list the def of an element belongs.
	elements map[string]string
	depth    int
	source   map[string]any
	generic  map[any]string
	queue    []func()

	at context
	// here is the last place at which a name was looked up.
	here core.Pos
	// caller is the call that the type arguments at hand come from.
	caller core.Pos
	// owner is the type whose methods may see its private fields.
	owner string
	// inner takes note that the code at hand sees private fields.
	inner *bool
	scope map[string]*binding
	// facts has the cases that values are known to be.
	facts []*fact
	// requires has what is required ahead of the body at hand, and is checked elsewhere.
	requires []*core.Expr
	taken    map[string]int
	// maybe is more than 0 where the expression at hand may run again or not at all.
	maybe int
	// led has what is known at every Lead to the steps that have a name.
	led map[string][]*fact
	// sought has the defs that proofs or promises speak of, but for code that only
	// says that it gives what its def does. The checks of the others wait in
	// unmade. leads has what the body of a def speaks of, making is the def whose
	// body is at hand, and anyOf has the def for any type of one for some.
	sought map[string]bool
	unmade map[string]func()
	leads  map[string][]string
	making string
	anyOf  map[string]string
	// usedWith has the types that the defs of a module are used with.
	usedWith map[*module][][]*core.Type
	// spokenOf has the functions that promises or proofs speak of although nothing
	// says what they give, and where the first of these is.
	spokenOf map[string]core.Pos
	// saidBy has what judgedBy found.
	saidBy map[string]*defDecl
	// copies says that the body at hand is one of a promise, see takesCopy, and read how often it
	// reads each name.
	copies bool
	read   map[string]int
	// steadyAs has what steadyBy found.
	steadyAs map[string]*specDecl
	// declares has what declares each spec, also one for particular types.
	declares map[*core.Spec]*specDecl
	called   []string
	// judged says that the expression is part of a specification.
	judged bool
	// told says that it is what a fn that says its answer ensures. No code runs that,
	// so it can speak of size.
	told bool
	// coded and words count the types for which code was made, and the words of it.
	coded, words int
	// before says that the expression speaks of the start of a call.
	before bool
	// proof says that the statements being checked are steps of a proof.
	proof  bool
	fnc    *core.Fn
	result *core.Type
	// returns is what the function at hand gives.
	returns *core.Type

	// live holds the owned variables that currently have a value, and what is left
	// of those that a field moved out of.
	live     map[string]bool
	declared []string
	done     bool
	top      bool
	// naming is the statement that gives a name to the value at hand.
	naming *core.Stmt
	// looks says that a view does as well as the value that is wanted.
	looks bool
	// hoisted holds the values that the statement at hand needs a place for.
	hoisted []*core.Stmt
	loops   []*loop
	// sides has the methods of each operator of a type, and operators the code
	// of all of them.
	sides     map[string][]string
	operators []*core.Fn
}

// loop is a loop around the statement at hand.
type loop struct {
	start  map[string]bool
	broken bool
	hears  bool // it waits for what comes from elsewhere
}

func (c *checker) begin(ps []core.Param, pos core.Pos) {
	c.scope, c.taken, c.called = map[string]*binding{}, map[string]int{}, nil
	c.before, c.judged, c.proof, c.fnc, c.result, c.returns, c.owner = false, false, false, nil, nil, nil, ""
	c.live, c.declared, c.done, c.top = map[string]bool{}, nil, false, false
	c.hoisted, c.loops, c.facts, c.requires = nil, nil, nil, nil
	for _, p := range ps {
		if c.scope[p.Name] != nil {
			core.Fail(pos, "duplicate", "%s is declared twice", p.Name)
		}
		c.scope[p.Name] = &binding{id: p.Name, typ: p.Type, mode: p.Mode, mut: p.Mode == core.MutRef, param: true, owned: p.Private, ghost: p.Ghost}
		c.taken[p.Name] = 1
	}
}

// aside checks something else in the middle of a function.
func (c *checker) aside(run func()) {
	was := *c
	run()
	c.scope, c.taken, c.called = was.scope, was.taken, was.called
	c.before, c.judged, c.proof, c.fnc, c.result, c.returns, c.owner = was.before, was.judged, was.proof, was.fnc, was.result, was.returns, was.owner
	c.live, c.declared, c.done, c.top = was.live, was.declared, was.done, was.top
	c.hoisted, c.loops, c.facts, c.requires, c.inner, c.here, c.looks = was.hoisted, was.loops, was.facts, was.requires, was.inner, was.here, was.looks
}

func (c *checker) measure(es []*core.Expr) {
	for i, e := range es {
		es[i] = c.ghost(e, integer)
	}
}

// fn gives a function for particular type arguments.
func (c *checker) fnName(t *fnDecl, args []*core.Type) string {
	if t.Self == "" {
		return instanceName(t.mod.full(t.Name), args)
	}
	// The arguments of a method belong to its type.
	of := c.types[t.mod.full(t.Self)]
	n := len(of.params)
	return instanceName(instanceName(of.name, args[:n])+strings.TrimPrefix(t.Name, t.Self), args[n:])
}

// anyFn gives a function for the stand-ins of its type parameters.
func (c *checker) anyFn(t *fnDecl) (f *core.Fn) {
	c.in(context{mod: t.mod}, func() { f = c.fn(t, c.anyTypes(t.params, c.at)) })
	return f
}

func (c *checker) fn(t *fnDecl, args []*core.Type) *core.Fn {
	from := c.asking(t.Pos)
	args = c.unmarked(t, t.mod, t.params, typesOf(t.Params, t.Result), args)
	if !t.Proof {
		c.clonesOf(from, t.Name, t.params, args)
	}
	name := c.fnName(t, args)
	if f := c.prog.Fn(name); f != nil {
		return f
	}
	c.ends(from, t.decl, t.Name, name, args)
	noCoroutines(c.here, args)
	if u := c.fitted(t, args); u != nil {
		return c.fn(u, nil)
	}
	f := &core.Fn{Pos: t.Pos, Name: name, Module: t.mod.path, Proof: t.Proof, Wide: t.Pos.Made != 0, From: t.From, Private: t.Private, Extern: t.Extern, On: t.On, Slow: t.Slow, Embeds: t.Embeds, Instance: !t.nameless && !c.general(args), Asked: t.lazy || t.nameless, Missing: t.Missing}
	if (t.lazy || c.sparing(t.mod)) && f.Instance {
		c.anyFn(t)
	}
	c.origin(ofCode+name, t, f.Instance)
	if t.Self != "" {
		f.Self = t.mod.full(t.Self)
		if of := c.types[f.Self+stored]; of.twins() && !t.Proof {
			f.Self = of.name
		}
	}
	c.in(t.decl.context(args), func() {
		c.bounds(from, t.params, args, c.at)
		c.signature(f, t)
		if !t.Proof && !t.nameless {
			for i, q := range c.asks(t) {
				if i < len(f.Params) {
					f.Params[i].Default = q.Default
				}
			}
		}
		if t.implements != nil {
			c.implements(f, t)
		}
		if t.contract != nil {
			sameClones(t.Pos, t.Name, t.params, t.contract.params)
			c.agrees(f, t.contract)
		}
		if t.defined != nil {
			sameClones(t.Pos, t.Name, t.params, t.defined.params)
			c.agrees(f, t.defined)
		}
		if t.Extern || c.without[t.Pos] > 0 || c.mistakes != nil && c.mistakes.needs != nil && standsIn(t.Pos) {
			f.Extern, f.Mistaken = true, c.without[t.Pos] > 0
			c.passable(f)
			c.later(func() { c.contract(f, t) })
			return
		}
		c.later(func() {
			f.Requires, f.Ensures = duplicates(t.Requires), duplicates(t.Ensures)
			f.Decreases = duplicates(t.Decreases)
			if !c.settled(t, args, f) {
				f.Body = repeated(t.Body)
			}
			if t.nameless && c.owns(f.Result) {
				f.Body[0].Expr = own(f.Body[0].Expr)
			}
			owner := f.Self
			if t.nameless {
				owner = t.owner
			}
			var requires []*core.Expr
			if t.implements != nil {
				if of := c.specs[c.absolute(t.implements.text)]; of != nil {
					requires = of.Requires
				}
			}
			check := func() { c.body(f, owner, requires) }
			if (t.spec || t.echoes) && !t.Proof {
				c.derived(t, func() { c.inCopies(f.Body, check) })
			} else {
				c.derived(t, func() { c.asWritten(check) })
			}
			if f.Self != "" {
				c.adopt(f, t)
			}
			c.calls["fn "+f.Name] = append(c.calls["fn "+f.Name], c.called...)
		})
	})
	return f
}

// settled says that the steps of f need no look, as it is a proof of the standard
// library that was checked before. They are most of what the library says, so the
// parser has left them out already. One with
// type arguments may use proofs that come with these types, so its steps can close
// a circle.
func (c *checker) settled(t *fnDecl, args []*core.Type, f *core.Fn) bool {
	return t.mod.shown && f.Proof && !f.Asked && len(args) == 0
}

// derived runs check for the body of t. If the body is what a promise says, and
// no code can compute that, it is an impl that is missing, and one message says so of all
// that is wrong with it.
func (c *checker) derived(t *fnDecl, check func()) {
	method := t.spec && c.mistakes != nil && c.mistakes.needs != nil
	if !t.echoes && (!t.lazy || !method && (t.implements == nil || t.implements.pos != t.Pos)) {
		check()
		return
	}
	needs := func(d *core.Diagnostic) *core.Diagnostic {
		return &core.Diagnostic{Pos: t.Pos, Code: unimplemented, Message: fmt.Sprintf(
			"%s needs an impl with a body, because code cannot run what its promise says in line %d: %s", strings.ReplaceAll(t.Name, stored, ""), d.Pos.Line, d.Message)}
	}
	passed := 0
	if c.mistakes != nil {
		passed = len(c.mistakes.left)
	}
	defer func() {
		r := recover()
		d, bad := r.(*core.Diagnostic)
		if c.mistakes != nil && c.mistakes.needs != nil && (bad || len(c.mistakes.left) > passed) {
			c.mistakes.needs.cannotRun(t, append(c.mistakes.left[passed:len(c.mistakes.left):len(c.mistakes.left)], d)[0])
		}
		if bad {
			r = needs(d)
		}
		if c.mistakes != nil && len(c.mistakes.left) > passed {
			first := needs(c.mistakes.left[passed])
			c.mistakes.left = append(c.mistakes.left[:passed], first)
			if _, ok := r.(*core.Diagnostic); ok {
				r = nil
			}
		}
		if r != nil {
			panic(r)
		}
	}()
	check()
}

// fitted finds a function of the same module that carries out the same spec for
// just these types. It takes the place of the generic one, and as both do what
// the spec says, nobody can tell them apart but by their speed.
func (c *checker) fitted(t *fnDecl, args []*core.Type) *fnDecl {
	if len(args) == 0 || c.general(args) || t.Proof || t.Self != "" || t.implements == nil || len(t.Ensures) > 0 {
		return nil
	}
	of := func(u *fnDecl, args []*core.Type) (spec string, ps []core.Param, result *core.Type) {
		c.in(u.decl.context(args), func() {
			spec = c.absolute(u.implements.text)
			ps, result = c.params(u.decl, u.Params, true), c.resolve(u.Pos, u.Result, true)
		})
		return spec, ps, result
	}
	for _, u := range t.mod.fns {
		if len(u.params) > 0 || u.Proof || u.Self != "" || u.implements == nil || len(u.Params) != len(t.Params) {
			continue
		}
		spec, ps, result := of(t, args)
		spec2, qs, result2 := of(u, nil)
		if spec == spec2 && core.Same(result, result2) && slices.Equal(t.From, u.From) && slices.EqualFunc(ps, qs, func(p, q core.Param) bool {
			return p.Mode == q.Mode && core.Same(p.Type, q.Type)
		}) {
			return u
		}
	}
	return nil
}

func (c *checker) signature(f *core.Fn, t *fnDecl) {
	f.Params = c.params(t.decl, t.Params, !t.Proof)
	if t.Proof {
		c.knownTypes(t.decl, f.Params, t.Params)
	}
	f.Result = c.resolve(t.Pos, t.Result, true)
	c.coroutines(f)
	c.prog.AddFn(f)
	if !c.prog.Views(f.Result) {
		if len(f.From) > 0 && !f.Instance { // a view of a number is the number
			core.Fail(f.Pos, "reference", "%s returns no view, so there is no from", f.Name)
		}
		f.From = nil
		return
	}
	var from []string
	for _, p := range f.Params {
		if p.Mode != core.Own || c.prog.Views(p.Type) {
			from = append(from, p.Name)
		}
	}
	for _, n := range f.From {
		if !slices.Contains(from, n) {
			core.Fail(f.Pos, "reference", "a view cannot come from %s", n)
		}
	}
	if len(f.From) > 0 {
		return
	}
	// Generic code says nothing where the type may hold a view but need not.
	if len(from) > 1 && !f.Instance && !c.prog.Generic(f.Result) {
		core.Fail(f.Pos, "reference", "%s returns a view of one of its parameters; say which, as in \"from %s\"", f.Name, from[0])
	}
	f.From = from
}

// implements links a function to the spec it carries out and requires the two
// to speak of the same types. An impl with a model stands for that model.
func (c *checker) implements(f *core.Fn, t *fnDecl) {
	bad := func(format string, args ...any) { core.Fail(f.Pos, "signature", format, args...) }
	c.here = t.implements.pos
	of := c.specs[c.absolute(t.implements.text)]
	if of == nil {
		core.Fail(t.implements.pos, "unknown-spec", "there is no fn named %s among the promises", t.implements.text)
	}
	if len(t.Requires) > 0 {
		core.Fail(t.Requires[0].Pos, "weakened-spec", "%s implements a promise, so it cannot add a require", f.Name)
	}
	if f.Proof != of.Law {
		bad("a proof is of a law, and an impl of a fn")
	}
	if len(f.Params) != len(of.Params) {
		bad("%s takes %d parameters, its promise takes %d", f.Name, len(f.Params), len(of.Params))
	}
	if !t.Proof && len(t.params) == len(of.params) {
		sameClones(t.Pos, t.Name, t.params, of.params)
	}
	muts := 0
	out := f.Result
	solved := map[string]*core.Type{}
	for _, q := range of.params {
		solved[q.name] = nil
	}
	sp := context{mod: of.mod}
	for i, p := range f.Params {
		c.unify(sp, of.Params[i].Type, c.stands(p.Type), solved)
		if p.Mode == core.MutRef {
			muts++
			if f.Result.Kind == core.Unit {
				out = p.Type
			}
		}
	}
	c.unify(sp, of.Result.Type, c.stands(out), solved)
	for _, q := range of.params {
		if s := c.function(solved[q.name]); q.sig != nil && s != nil {
			c.alike(sp, q.sig, s, solved)
		}
	}
	var args []*core.Type
	for _, q := range of.params {
		if solved[q.name] == nil {
			bad("the type %s of spec %s is not known here", q.name, of.Name)
		}
		args = append(args, solved[q.name])
	}
	s := c.spec(of, args)
	f.Implements = s
	if of.Returns != nil && c.sparing(of.mod) {
		c.def(c.defs[of.mod.full(of.Name)], args) // with the laws for it, which checkAll asks for otherwise
	}
	if !f.Missing && slices.ContainsFunc(of.params, func(q typeParam) bool {
		return q.sig != nil && (c.mixes[solved[q.name].Name] != nil || slices.Contains(c.function(solved[q.name]).moves, true))
	}) {
		// Any function can be a value, so this is an impl for any.
		c.spec(of, c.anyTypes(of.params, sp)).Met = true
	}
	for i, p := range f.Params {
		if got := c.stands(p.Type); !core.Same(got, s.Params[i].Type) {
			bad("parameter %s stands for %s, its spec says %s", p.Name, got, s.Params[i].Type)
		}
		if !f.Proof { // a law may be shown for more than it speaks of
			c.kept(f, p.Name, p.Type, of.Params[i].Type)
			f.Params[i].Wider = c.wider(sp, f, p, of.written[i].Type)
		}
	}
	switch {
	case s.Law:
	case f.Result.Kind != core.Unit && muts > 0:
		bad("%s returns a value, so it cannot also change a parameter its spec does not mention", f.Name)
	case f.Result.Kind == core.Unit && muts != 1:
		bad("%s returns nothing, so it needs exactly one mut parameter to hold the result", f.Name)
	case !core.Same(c.stands(out), s.Result.Type):
		bad("%s gives %s, its spec says %s", f.Name, c.stands(out), s.Result.Type)
	}
	if !s.Law {
		c.kept(f, "the result", out, of.Result.Type)
	}
}

// agrees compares the types of a function with those of its promise.
func (c *checker) agrees(f *core.Fn, of *fnDecl) {
	same := func(got *core.Type, want *core.Type, what string) {
		c.kept(f, what, got, want)
		want = c.resolve(of.Pos, meant(want), false)
		if is := c.stands(got); !core.Same(is, c.stands(want)) && !core.Same(is, c.asMeant(want)) {
			core.Fail(f.Pos, "signature", "%s of %s is %s, and its promise says %s", what, f.Name, c.stands(got), want)
		}
	}
	for i, p := range f.Params {
		if p.Name != "self" {
			same(p.Type, of.Params[i].Type, p.Name)
			f.Params[i].Wider = c.wider(c.at, f, p, of.Params[i].Type)
		}
	}
	gives := f.Result
	if gives.Kind == core.Unit && of.Result.Kind != core.Unit { // it changes a parameter to what the promise gives
		for _, p := range f.Params {
			if p.Mode == core.MutRef {
				gives = p.Type
			}
		}
	}
	same(gives, of.Result, "the result")
}

// wider gives the type of a parameter that has room for all that the promise
// admits, if the one that the code names has not: a promise of an int says
// nothing of its size. The require lines then have to show that it fits.
func (c *checker) wider(at context, f *core.Fn, p core.Param, want *core.Type) *core.Type {
	var wide func(got, want *core.Type) *core.Type
	wide = func(got, want *core.Type) *core.Type {
		switch {
		case core.Same(got, want):
		case want.Kind == core.Lent:
			return wide(got, want.Elem)
		case got.Kind == core.Lent:
			return wide(got.Elem, want)
		case want.Elem != nil && got.Elem != nil:
			if e := wide(got.Elem, want.Elem); e != nil {
				return &core.Type{Kind: got.Kind, Elem: e}
			}
		case want.IsInt():
			if got.IsInt() && !core.Same(got, word64) {
				return word64
			}
		case want.Kind != core.Named || at.args[want.Name] != nil || builtinTypes[want.Name] != nil:
		default:
			m := c.made[got.Name]
			for i, a := range want.Args {
				if m.of != nil && i < len(m.args) && wide(m.args[i], a) != nil {
					core.Fail(f.Pos, "signature", "%s of %s is %s, which has no room for all that its promise admits", p.Name, f.Name, got)
				}
			}
		}
		return nil
	}
	return wide(p.Type, want)
}

// kept refuses a type of code that is not the one that a promise names, or has
// not the arguments named there. Others may stand for the same values, but what
// always holds of the named one does not hold of them.
func (c *checker) kept(f *core.Fn, what string, got, want *core.Type) {
	var is func(got, want *core.Type) bool
	is = func(got, want *core.Type) bool {
		if got.Kind == core.Lent {
			return is(got.Elem, want)
		}
		if want.Kind == core.Lent {
			return is(got, want.Elem)
		}
		if want.Kind != core.Named {
			return want.Elem == nil || got.Elem == nil || is(got.Elem, want.Elem)
		}
		if builtinTypes[want.Name] != nil || c.at.args[want.Name] != nil {
			return true
		}
		e := c.types[c.absolute(want.Name)]
		if e == nil {
			return true
		}
		m := c.made[got.Name]
		if m.of == nil || got.Kind != core.Named || strings.TrimSuffix(m.of.name, stored) != e.name {
			return e.machine == nil && c.types[e.name+stored] == nil // only another name
		}
		for i, a := range want.Args {
			if i < len(m.args) && !is(m.args[i], a) {
				return false
			}
		}
		return true
	}
	if !is(got, want) {
		core.Fail(f.Pos, "signature", "%s of %s is %s, and its promise says %s; what always holds of one need not hold of the other", what, f.Name, got, want)
	}
}

// asMeant gives a type of specifications for what its arguments stand for, and
// theirs in turn. A impl that says itself what it stands for says it of those.
func (c *checker) asMeant(t *core.Type) *core.Type {
	if t.IsSeq() {
		return &core.Type{Kind: core.List, Elem: c.asMeant(c.stands(t.Elem))}
	}
	m := c.made[t.Name]
	if t.Kind != core.Named || m.of == nil || len(m.args) == 0 {
		return t
	}
	args := make([]*core.Type, len(m.args))
	for i, a := range m.args {
		args[i] = c.asMeant(c.stands(a))
	}
	return c.instance(c.here, m.of, args, false)
}

// stands gives the type that specifications use for a value of type t.
func (c *checker) stands(t *core.Type) *core.Type {
	if m := c.made[t.Name]; t.Kind == core.Named && m.of != nil && m.of.machine != nil && m.of.machine.Model != nil {
		d := c.prog.Type(t.Name)
		if d.Model == nil {
			c.modelNow(m, d, t)
		}
		return d.Model.Type
	}
	if t.Kind == core.Lent {
		return c.stands(t.Elem)
	}
	if c.carries(t) {
		return c.prog.Meaning(t).Type
	}
	return t.Logic()
}

// carriesEach says whether t is a list of values that stand for others. Then it
// stands for the list of those.
func (c *checker) carriesEach(t *core.Type) bool {
	if c.prog.Meaning(t) != nil {
		return true
	}
	elem := t.Elem.Logic()
	if elem.Kind != core.Named && !elem.IsSeq() {
		return false
	}
	if c.modelling[elem.Name] && c.prog.Type(elem.Name).Model == nil {
		c.endless(elem)
		return false
	}
	to := c.stands(elem)
	if core.Same(to, elem) {
		return false
	}
	if c.prog.Meaning(t) != nil {
		return true // an element holds such a list
	}
	like := &core.Expr{Pos: c.here}
	list := &core.Type{Kind: core.List, Elem: elem}
	self := variable(like, "self", list)
	g := &gathered{c: c, item: self}
	// The meaning of one is a def, so that it takes no room in what is said of
	// the list. One that holds itself has such a def.
	x := variable(like, "x", elem)
	one := &core.Def{Pos: like.Pos, Name: meaningOf(elem), Params: []core.Param{{Name: "x", Type: elem}}, Result: to, ResultName: "result"}
	if one.Body = c.abstract(x); one.Body.Kind != core.Call || one.Body.Name != one.Name {
		one.Decreases = []*core.Expr{built(core.Size, like, integer, x)}
		c.calls[one.Name] = c.meets(one.Body, map[string]bool{})
		c.prog.AddDef(one)
	}
	body := built(core.Call, like, to, built(core.Index, like, elem, g.param(self), variable(like, round, integer)))
	body.Name, body.Index = one.Name, resolved
	out := &core.Type{Kind: core.List, Elem: to}
	d := c.gatherer(built(core.Each, like, out), g, body, nil, out, false)
	means := built(core.Call, like, out, built(core.Len, like, integer, self), self)
	means.Name, means.Index = d.Name, resolved
	c.prog.ListsMean(t, means)
	return true
}

// carries says whether t is a type such as Option that holds a value which stands
// for one of another type. Then a value of t stands for one that holds what the
// value in it stands for, and Model says so.
func (c *checker) carries(t *core.Type) bool {
	if t.IsSeq() {
		return c.carriesEach(t)
	}
	m := c.made[t.Name]
	if t.Kind != core.Named || m.of == nil || len(m.args) == 0 || m.of.nameless || m.of.machine == nil || m.of.machine.Model != nil {
		return false
	}
	d := c.prog.Type(t.Name)
	if d.Model != nil {
		return true
	}
	if d.Logic == nil || d.Opaque || d.Mixed {
		return false
	}
	args := make([]*core.Type, len(m.args))
	changed := false
	for i, a := range m.args {
		args[i] = c.stands(a)
		changed = changed || !core.Same(args[i], a.Logic())
	}
	if !changed {
		return false
	}
	if d.Model != nil {
		return true // an argument holds a t
	}
	c.parts(d, t.Logic(), c.instance(d.Pos, m.of, args, false))
	return d.Model != nil
}

func meaningOf(t *core.Type) string { return core.Meaning + t.String() }

// parts says what a value of type t, which d declares, stands for. If t holds
// itself, as a tree does, that takes a def that calls itself.
func (c *checker) parts(d *core.TypeDecl, t, to *core.Type) {
	like := &core.Expr{Pos: d.Pos}
	call := built(core.Call, like, to, variable(like, "self", t))
	call.Name, call.Index = meaningOf(t), resolved
	d.Model = call // for a part that is of type t again
	c.again[call.Name] = false
	defer delete(c.again, call.Name)
	means := c.piecewise(d, t, to)
	if !c.again[call.Name] {
		d.Model = means
		return
	}
	if means == nil {
		core.Fail(d.Pos, "endless", "nothing says what a %s stands for: it holds itself beside a part whose meaning has another type", t)
	}
	self := call.Args[0]
	def := &core.Def{Pos: d.Pos, Name: call.Name, Params: []core.Param{{Name: "self", Type: t}}, Result: to, ResultName: "result", Body: means}
	def.Decreases = []*core.Expr{built(core.Size, self, integer, self)}
	c.calls[def.Name] = c.meets(means, map[string]bool{})
	c.prog.AddDef(def)
	c.itself[def.Name] = true
}

// unproved lets it be proved at hand that what a value stands for can be told where
// it holds others of its type. The impls on the way may be those of the library,
// which was proved without this type.
func (c *checker) unproved(group map[string]int) {
	circles := map[int]bool{}
	for n := range c.itself {
		circles[group[n]] = true
	}
	for _, d := range c.prog.Defs {
		d.Asked = d.Asked || circles[group[d.Name]]
	}
}

// meets gives the defs that e calls, also those in what the values in it stand
// for.
func (c *checker) meets(e *core.Expr, seen map[string]bool) []string {
	out := callees(e)
	visit(e, func(x *core.Expr) {
		if x.Kind != core.Model || seen[x.Args[0].Type.Name] {
			return
		}
		seen[x.Args[0].Type.Name] = true
		if means := c.prog.Type(x.Args[0].Type.Name).Model; means != nil {
			out = append(out, c.meets(means, seen)...)
		}
	})
	return out
}

// piecewise says that a value of type t, which d declares, stands for the one
// of type to with the same case that holds what the parts stand for. It gives
// nil if some part cannot be turned into what is wanted.
func (c *checker) piecewise(d *core.TypeDecl, t, to *core.Type) *core.Expr {
	into := c.prog.Type(to.Name)
	self := node(core.Var, d.Pos)
	self.Name, self.Type = "self", t
	out := node(core.Case, d.Pos, self)
	out.Type = to
	for i, v := range d.Logic {
		arm := &core.Arm{Pos: d.Pos, Name: v.Name, Variant: i}
		whole := node(core.Make, d.Pos)
		whole.Name, whole.Variant, whole.Type = into.Logic[i].Name, i, to
		for k, f := range v.Fields {
			part := node(core.Var, d.Pos)
			part.Name, part.Type = f.Name, f.Type
			if want := into.Logic[i].Fields[k].Type; !core.Same(f.Type, want) {
				if !core.Same(c.stands(f.Type), want) {
					return nil // the type itself again
				}
				part = c.abstract(part)
			}
			arm.Binds, whole.Args = append(arm.Binds, f.Name), append(whole.Args, part)
		}
		arm.Result = whole
		out.Arms = append(out.Arms, arm)
	}
	return out
}

// endless refuses an impl that says with represents what it stands for, where that
// takes what another value of the impl stands for.
func (c *checker) endless(t *core.Type) {
	if of := c.made[t.Name].of.machine; of.twin == nil {
		core.Fail(of.Pos, "endless", "what a %s stands for is made from what others of its kind stand for; only an impl with the fields of its type, and without a line represents, can hold itself", t)
	}
}

// modelNow checks the model of an impl ahead of its turn, because a signature
// depends on its type.
func (c *checker) modelNow(m made, d *core.TypeDecl, t *core.Type) {
	if c.modelling[t.Name] {
		c.endless(t)
	}
	if !m.of.twins() {
		c.twinsWithin(t, map[string]bool{})
		if d.Model != nil {
			return // one of them holds a t
		}
	}
	c.modelling[t.Name] = true
	defer delete(c.modelling, t.Name)
	save := *c
	c.in(inside(m.of.machine.mod, m.of.params, m.args), func() {
		c.begin([]core.Param{{Name: "self", Type: t.Logic()}}, d.Pos)
		c.owner = m.of.name
		d.Model = c.standsFor(m, d, t.Logic())
	})
	work := c.queue
	*c = save
	c.queue = work
}

// twinsWithin settles first what the twins within a value of type t stand for.
// Each has a def for that, which can lead to itself through the model of an impl
// such as Map, while a model cannot lead to itself.
func (c *checker) twinsWithin(t *core.Type, seen map[string]bool) {
	if t.Elem != nil {
		c.twinsWithin(t.Elem, seen)
	}
	if t.Kind != core.Named || seen[t.Name] {
		return
	}
	seen[t.Name] = true
	d := c.prog.Type(t.Name)
	if c.made[t.Name].of.twins() && d.Model == nil && !c.modelling[t.Name] {
		c.stands(t)
	}
	for _, v := range d.Logic {
		for _, f := range v.Fields {
			c.twinsWithin(f.Type, seen)
		}
	}
}

// adopt gives a method the contract of each interface its type implements.
func (c *checker) adopt(f *core.Fn, t *fnDecl) {
	of := c.types[f.Self]
	self := &core.Type{Kind: core.Named, Name: t.Self}
	for _, q := range of.params {
		self.Args = append(self.Args, &core.Type{Kind: core.Named, Name: q.name})
	}
	if t.Self == listWord {
		self = &core.Type{Kind: core.Vec, Elem: self.Args[0]}
	}
	self = c.resolve(t.Pos, self, !f.Proof || of.machine != nil)
	promised, shows := t.contract == nil || !t.contract.brief, false
	c.promisesOfAll(of, func(of *interfaceDecl) {
		for _, p := range of.fns {
			sign := of.operates(p.Name) && self.Kind == core.Named
			if t.Name != t.Self+"."+p.Name && !(sign && plainName(t.Name) == t.Self+"."+p.Name) {
				continue
			}
			f.Wide, f.Promised = f.Wide || f.Proof, true
			if promised = true; of.open() {
				c.adoptOperator(f, t, of, p)
			}
			if sign {
				c.adoptSign(f, t, self)
			}
			if of.open() {
				continue
			}
			if t.Name != t.Self+"."+p.Name {
				continue
			}
			if t.lemma {
				core.Fail(t.Pos, "syntax", "%s is a law of %s, so what shows it is a proof: write proof %s", p.Name, of.name, p.Name)
			}
			if len(t.Requires) > 0 {
				core.Fail(t.Requires[0].Pos, "weakened-spec", "%s carries out a promise of %s, so it cannot add a require", t.Name, of.name)
			}
			c.in(context{mod: of.mod, args: map[string]*core.Type{selfType: self}}, func() {
				want := &core.Fn{Pos: p.Pos, Name: f.Name, Proof: p.Proof}
				want.Params = c.params(p.decl, p.Params, !p.Proof)
				want.Result = c.resolve(p.Pos, p.Result, true)
				if shows = shows || p.Proof; p.Proof != f.Proof {
					core.Fail(t.Pos, "signature", "%s is a proof where it carries out a law, and only there", t.Name)
				}
				same := core.Same(want.Result, f.Result) && slices.EqualFunc(want.Params, f.Params, func(a, b core.Param) bool {
					// One that leaves alone what it may change does what is asked.
					leaves := a.Mode == core.MutRef && b.Mode == core.Ref
					return a.Name == b.Name && (a.Mode == b.Mode || leaves) && a.Ghost == b.Ghost && core.Same(a.Type, b.Type)
				})
				if !same && c.mistakes != nil && c.mistakes.needs != nil && t.lazy && t.spec {
					c.mistakes.needs.marked(t, p, of.name)
				} else if !same {
					core.Fail(t.Pos, "signature", "%s needs the parameters and the result that %s gives it%s", t.Name, of.name, otherName(f.Params, want.Params))
				}
				called := c.called
				c.contract(want, p)
				f.Requires, f.Ensures = append(f.Requires, want.Requires...), append(f.Ensures, want.Ensures...)
				c.called = append(called, c.called...)
			})
		}
	})
	if f.Proof && !t.lemma && !shows {
		core.Fail(t.Pos, "syntax", "no interface of %s has a law %s for this to prove; write lemma for what only other proofs use", strings.TrimSuffix(t.Self, stored), strings.TrimPrefix(t.Name, t.Self+"."))
	}
	if !promised {
		core.Fail(t.contract.Pos, "syntax", "no interface of %s promises %s, so it needs require and ensure lines of its own", t.Self, strings.TrimPrefix(t.Name, t.Self+"."))
	}
}

// contract checks the clauses of a function that an interface promises.
func (c *checker) contract(f *core.Fn, t *fnDecl) {
	f.Requires, f.Ensures = duplicates(t.Requires), duplicates(t.Ensures)
	c.begin(f.Params, f.Pos)
	c.fnc = f
	c.clauses(f)
}

// promised gives the method that an opaque type has because its interface
// promises it.
func (c *checker) promisedFn(self *core.Type, name string) *core.Fn {
	of := c.opaque[self.Name]
	if of == nil {
		return nil
	}
	full := self.Name + "." + name
	if f := c.prog.Fn(full); f != nil {
		return f
	}
	for _, p := range of.fns {
		if p.Name != name {
			continue
		}
		f := &core.Fn{Pos: p.Pos, Name: full, Proof: p.Proof, Extern: true, From: p.From}
		f.Known = slices.ContainsFunc(of.defs, func(d *defDecl) bool { return d.Name == name })
		q := p.decl
		q.self = self
		c.in(q.context(nil), func() {
			c.signature(f, p)
			c.later(func() { c.contract(f, p) })
		})
		if name != core.GivenUp { // no code calls it
			c.chooses(self, f, nil, name)
		}
		return f
	}
	return nil
}

func (c *checker) promisedDef(self *core.Type, name string) *core.Def {
	of := c.opaque[self.Name]
	if of == nil {
		return nil
	}
	for _, p := range of.defs {
		if p.Name != name {
			continue
		}
		q := *p
		def := *p.Def
		def.Name = self.Name + "." + name
		q.Def, q.params, q.self = &def, nil, self
		if of.sig != nil { // it speaks of what the values stand for that code gives it
			q.with = maps.Clone(p.with)
			for i, t := range of.sig.takes {
				q.with[taking(i)] = c.stands(t)
			}
			q.with[giving] = c.stands(of.sig.gives)
		}
		if d := c.prog.Def(q.mod.full(def.Name)); d != nil {
			return d
		}
		d := c.def(&q, nil)
		if !slices.ContainsFunc(of.fns, func(f *fnDecl) bool { return f.Name == name }) {
			c.proofOnly[d.Name] = true
		}
		c.chooses(self, nil, d, name)
		return d
	}
	return nil
}

func (c *checker) clauses(f *core.Fn) {
	c.before = true
	for i, e := range f.Requires {
		c.tried(func() {
			f.Requires[i] = c.ghost(e, boolean)
			c.learns(c.granted(f.Requires[i]))
		})
	}
	c.tried(func() { c.measure(f.Decreases) })
	c.before = false
	if f.Result.Kind != core.Unit {
		c.result = f.Result
	}
	for i, e := range f.Ensures {
		c.tried(func() { f.Ensures[i] = c.ghost(e, boolean) })
	}
	c.result = nil
}

func (c *checker) body(f *core.Fn, owner string, requires []*core.Expr) {
	c.begin(f.Params, f.Pos)
	c.requires = requires
	c.fnc, c.proof, c.owner = f, f.Proof, owner
	f.Locals = map[string]core.Param{}
	c.clauses(f)
	c.returns = f.Result
	for _, p := range f.Params {
		if f.Proof || p.Ghost {
			continue
		}
		f.Locals[p.Name] = p
		if p.Mode == core.Own && c.owns(p.Type) {
			c.live[p.Name] = true
			c.declared = append(c.declared, p.Name)
		}
	}
	f.Body = c.block(f.Body)
	if !c.done {
		if f.Result.Kind != core.Unit {
			core.Fail(f.Pos, "missing-return", "%s can end without returning a value", f.Name)
		}
		f.Body = append(f.Body, c.release(f.Pos, c.declared)...)
	}
}

func (c *checker) release(pos core.Pos, names []string) []*core.Stmt {
	var drops []string
	for i := len(names) - 1; i >= 0; i-- {
		drops = append(drops, c.left(names[i])...)
	}
	c.waitFirst(drops)
	if drops == nil {
		return nil
	}
	return []*core.Stmt{{Kind: core.Free, Pos: pos, Drops: drops}}
}

func (c *checker) block(b []*core.Stmt) []*core.Stmt {
	if c.mistakes != nil {
		c.mistakes.blocks++
	}
	outer, before, known := c.scope, c.declared, c.facts
	defer func() { c.facts = stillKnown(known, c.facts) }()
	c.scope = map[string]*binding{}
	for k, v := range outer {
		c.scope[k] = v
	}
	c.declared = nil
	held := c.hoisted
	var pos core.Pos
	var out []*core.Stmt
	for i := 0; i < len(b); i++ {
		if !c.proof && partOf(b[i]) >= 0 {
			steps, n := c.moveApart(b[i:])
			b = slices.Concat(b[:i], steps, b[i+n:])
		}
		if !c.proof && chooses(b[i]) {
			b = slices.Concat(b[:i], split(b[i]), b[i+1:])
		}
		s := b[i]
		if c.done && s.Counts {
			continue
		}
		if c.done {
			core.Fail(s.Pos, "unreachable", "this statement can never run")
		}
		pos = s.Pos
		c.hoisted = nil
		c.triedStatement(s)
		out = append(append(out, c.hoisted...), s)
		if !c.done {
			var names []string
			for _, h := range c.hoisted {
				names = append(names, h.Name)
			}
			out = append(out, c.release(s.Pos, names)...)
		}
	}
	if !c.done {
		out = append(out, c.release(pos, c.declared)...)
	}
	c.scope, c.declared, c.hoisted = outer, before, held
	return out
}

// hoist computes a value ahead of the statement that lends it to a call, so
// that it has a place in memory.
func (c *checker) hoist(e *core.Expr) *core.Expr {
	c.taken[".held"]++
	name := fmt.Sprintf(".held%d", c.taken[".held"])
	c.declare(e.Pos, name, &binding{typ: e.Type})
	c.hoisted = append(c.hoisted, &core.Stmt{Kind: core.Let, Pos: e.Pos, Name: name, Type: e.Type, Expr: e})
	return &core.Expr{Kind: core.Var, Pos: e.Pos, Name: name, Type: e.Type}
}

// steady requires that checking an expression needs no value ahead of it,
// because it may run again or not at all. A value that is always the same can be
// there all the same.
func (c *checker) steady(pos core.Pos, run func()) { c.steadyFor(pos, "", run) }

// steadyFor does so where the expression runs for each element, which has a name.
func (c *checker) steadyFor(pos core.Pos, each string, run func()) {
	n := len(c.hoisted)
	c.maybe++
	run()
	c.maybe--
	for _, h := range c.hoisted[n:] {
		if h.Kind != core.Let || !c.prog.Owns(h.Type) && (fixed(h.Expr) || c.constant(h.Expr)) {
			continue
		}
		made, mut := cmp.Or(c.at.mod.textAt(h.Pos), c.at.mod.argumentAt(h.Pos), "..."), ""
		if c.changed[h.Name] {
			mut = "mut "
		}
		if h.Kind == core.Let && h.Expr.Kind == core.Call && strings.HasPrefix(h.Expr.Name, listOfViews+"[") {
			made += ".views()"
		}
		if part, names, _, only, ok := c.at.mod.madeFrom(pos); each != "" && ok && only == "" && slices.ContainsFunc(c.hoisted[n:], func(s *core.Stmt) bool { return s.Expr != nil && s.Expr.Reads(each) }) {
			core.Fail(pos, "nested-call", "a value that is made here is only lent, so it needs a name, and each %[1]s has another one: write a function that takes %[1]s and gives %[2]s, and call it here", names, part)
		}
		if each != "" && h.Expr.Reads(each) {
			core.Fail(pos, "nested-call", "a value that is made here is only lent, so it needs a name, and each %[1]s has another one: write a function that takes %[1]s and begins with %[2]svalue = %[3]s, and call it here", plain(each), mut, made)
		}
		core.Fail(pos, "nested-call", "a value that is made here is only lent, so it needs a name: write %svalue = %s in a line of its own ahead of this, and value here", mut, made)
	}
}

// fixed says that a value is written out in full.
func fixed(e *core.Expr) bool {
	return e.Kind == core.Num || e.Kind == core.Text || e.Kind == core.Make && !slices.ContainsFunc(e.Args, func(a *core.Expr) bool { return !fixed(a) })
}

func (c *checker) declare(pos core.Pos, name string, b *binding) {
	if c.scope[name] != nil {
		core.Fail(pos, "duplicate", "%s is already in scope", strings.TrimPrefix(name, ".from"))
	}
	if c.effectsHere(name) {
		core.Fail(pos, "effects", "effects is what a function does outside of the program, so nothing else can have this name")
	}
	b.id = c.unique(name)
	c.scope[name] = b
	if b.ghost || c.fnc == nil || c.proof {
		return
	}
	c.fnc.Locals[b.id] = core.Param{Name: b.id, Type: b.typ, Mode: b.mode}
	if b.mode == core.Own && c.owns(b.typ) {
		c.live[b.id] = true
		c.declared = append(c.declared, b.id)
	}
}

// unique gives a name that nothing else in the function has. The parser writes some of this form
// itself, such as _'3 for the third value without a name.
func (c *checker) unique(name string) string {
	id := name
	for c.taken[id] > 0 {
		c.taken[name]++
		id = fmt.Sprintf("%s'%d", name, c.taken[name])
	}
	c.taken[id]++
	return id
}

func (c *checker) snapshot() map[string]bool {
	out := map[string]bool{}
	for n := range c.live {
		out[n] = true
	}
	return out
}

// branches checks alternatives that start alike, and makes them end alike: a
// variable moved in one of them is freed in the others.
func (c *checker) branches(pos core.Pos, bodies []*[]*core.Stmt, run func(i int)) {
	start, known := c.snapshot(), c.facts
	left := known
	defer func() { c.facts = left }()
	ends := make([]map[string]bool, len(bodies))
	for i := range bodies {
		c.facts = known
		c.live, c.done = map[string]bool{}, false
		for n := range start {
			c.live[n] = true
		}
		run(i)
		if !c.done {
			ends[i] = c.live
			left = stillKnown(left, c.facts)
		}
	}
	var all map[string]bool
	for _, e := range ends {
		if e == nil {
			continue
		}
		if all == nil {
			all = map[string]bool{}
			for n := range e {
				all[n] = true
			}
		}
		for n := range all {
			if !e[n] {
				delete(all, n)
			}
		}
	}
	c.done = all == nil
	for i, e := range ends {
		if e == nil {
			continue
		}
		var extra []string
		for n := range e {
			if !all[n] {
				extra = append(extra, n)
			}
		}
		sortNames(extra)
		c.live = e
		*bodies[i] = append(*bodies[i], c.release(pos, extra)...)
	}
	c.live = all
	if all == nil {
		c.live = map[string]bool{}
	}
}

// apart turns a statement that gives one of two values into two statements.
func apart(s *core.Stmt) {
	if s.Expr == nil || s.Expr.Kind != core.Cond || s.Kind != core.Return && (s.Kind != core.Assign || s.Ghost) {
		return
	}
	e, yes, no := s.Expr, *s, *s
	yes.Expr, no.Expr = e.Args[1], e.Args[2]
	if s.Kind == core.Assign {
		no.Place = duplicate(s.Place)
	}
	*s = core.Stmt{Kind: core.If, Pos: s.Pos, Expr: e.Args[0], Then: []*core.Stmt{&yes}, Else: []*core.Stmt{&no}}
}

func (c *checker) stmt(s *core.Stmt) {
	if s.Ghost && !c.proof {
		switch s.Kind {
		case core.If, core.Match, core.While, core.Return, core.Break, core.Continue:
			c.proof = true
			defer func() { c.proof = false }()
		}
	}
	if !c.proof {
		apart(s)
	}
	if c.proof && (s.Kind == core.Let || s.Kind == core.Do) {
		s.Ghost = true
	}
	if c.proof && (s.Kind == core.While || s.Kind == core.For || s.Kind == core.Block || s.Kind == core.Assign && !s.Ghost || s.Kind == core.Break || s.Kind == core.Continue) {
		core.Fail(s.Pos, "ghost", "a proof holds only names for values, calls of proofs, assert, if and match")
	}
	if s.Kind == core.Let && s.Alias {
		c.aliased(s)
		return
	}
	if s.Kind == core.Match && (intricate(s.Arms) || c.standsApart(s)) {
		c.unfold(s)
		return
	}
	switch s.Kind {
	case core.Let:
		if s.Later {
			c.unsettled(s)
			return
		}
		if s.Ghost {
			if s.Type != nil {
				s.Type = c.resolve(s.Pos, s.Type, false)
			}
			if s.Type != nil {
				s.Expr = c.ghost(s.Expr, s.Type)
			} else {
				s.Expr = c.raw(s.Expr)
			}
			s.Type = s.Expr.Type
			severally(s.Expr, s.Parts)
			c.declare(s.Pos, s.Name, &binding{typ: s.Type, ghost: true, mut: s.Mut})
		} else {
			if s.Type != nil {
				s.Type = c.resolve(s.Pos, s.Type, true)
			}
			if s.Shows {
				s.Expr = c.shows(s.Expr)
			} else if s.Within {
				s.Expr = c.value(s.Expr, s.Type)
			} else {
				c.naming = s
				s.Expr = c.outermost(s.Expr, s.Type)
				c.naming = nil
			}
			// A number has room in a wider type as it is, and later ones may need that room.
			if s.Type == nil || !s.Type.IsInt() {
				s.Type = s.Expr.Type
			}
			if s.Type.Kind == core.Unit {
				core.Fail(s.Pos, "type", "this call gives no value%s", c.noValue(s.Expr))
			}
			severally(s.Expr, s.Parts)
			c.declare(s.Pos, s.Name, &binding{typ: s.Type, mut: s.Mut, index: s.Index})
		}
		s.Name = c.scope[s.Name].id
	case core.Assign:
		if s.Ghost && s.Place.Kind != core.Var {
			c.assignField(s)
			return
		}
		if s.Ghost {
			b := c.lookup(s.Place)
			if !b.ghost {
				core.Fail(s.Pos, "ghost", "%s exists when the program runs, so a proof cannot change it", s.Place.Name)
			}
			if !b.mut {
				core.Fail(s.Pos, "immutable", "%s is not declared mut", s.Place.Name)
			}
			s.Place.Name, s.Place.Type = b.id, b.typ
			s.Expr = c.ghost(s.Expr, b.typ)
			return
		}
		c.assign(s)
	case core.Do:
		if s.Ghost {
			c.proofCall(s)
			return
		}
		tried := s.Expr.Kind == core.Var && strings.HasPrefix(s.Expr.Name, triedValue)
		s.Expr = c.outermost(s.Expr, nil)
		if tried && isVoid(s.Expr.Type) {
			s.Kind, s.Expr = core.Block, nil
			return
		}
		if tried {
			core.Fail(s.Pos, "unused-result", "the value that this try gives is not used; try stands alone for a Result[Void, E] only")
		}
		if s.Expr.Type.Kind != core.Unit {
			core.Fail(s.Pos, "unused-result", "the result is not used")
		}
	case core.Assert:
		name := s.Expr.Name
		s.Expr = c.ghost(s.Expr, boolean)
		if s.Then != nil {
			c.steps(s, name)
		}
		c.learns(factsOf(s.Expr, true))
	case core.Block:
		s.Then = c.block(s.Then)
	case core.If:
		s.Expr = c.condition(s.Expr)
		if s.Leads {
			if delete(c.led, s.Name); c.led == nil {
				c.led = map[string][]*fact{}
			}
			c.branches(s.Pos, []*[]*core.Stmt{&s.Then, &s.Else}, func(i int) {
				if i == 0 {
					s.Then = c.block(s.Then)
					return
				}
				c.facts = c.led[s.Name]
				s.Else = c.block(s.Else)
			})
			return
		}
		var after []*fact
		c.branches(s.Pos, []*[]*core.Stmt{&s.Then, &s.Else}, func(i int) {
			body := &s.Then
			if i == 1 {
				body = &s.Else
			}
			c.knowing(factsOf(s.Expr, i == 0), func() { *body = c.block(*body) })
			if c.done { // what follows runs only after the other branch
				after = factsOf(s.Expr, i == 1)
			}
		})
		c.learns(after)
	case core.While:
		c.while(s)
	case core.For:
		c.loopOver(s)
	case core.Match:
		c.match(s)
	case core.Lead:
		if known, more := c.led[s.Name]; more {
			c.led[s.Name] = stillKnown(known, c.facts)
		} else {
			c.led[s.Name] = c.facts
		}
		c.done = true
	case core.Break, core.Continue:
		after := "after the loop"
		if s.Kind == core.Continue {
			after = "of the next round"
		}
		if len(c.loops) == 0 {
			core.Fail(s.Pos, "syntax", "there is no loop here to break out of or to continue")
		}
		l := c.loops[len(c.loops)-1]
		for _, n := range slices.Sorted(maps.Keys(l.start)) {
			if !c.live[n] {
				core.Fail(s.Pos, "moved", "%s was moved, and the code %s may need it", c.lost(n), after)
			}
		}
		for _, n := range remaining(c.live) {
			if !l.start[n] {
				s.Drops = append(s.Drops, n)
			}
		}
		c.waitFirst(s.Drops)
		l.broken, c.done = l.broken || s.Kind == core.Break, true
	case core.Return:
		if c.proof && !c.fnc.Proof {
			core.Fail(s.Pos, "ghost", "a proof within code cannot return")
		}
		if (s.Expr == nil) != (c.fnc.Result.Kind == core.Unit) {
			core.Fail(s.Pos, "type", "this function returns %s", c.fnc.Result)
		}
		if s.Expr != nil && c.fnc.Constant {
			s.Expr = c.lasting(s.Expr, c.fnc.Result)
		} else if s.Expr != nil {
			s.Expr = c.outermost(s.Expr, c.fnc.Result)
		}
		s.Drops = remaining(c.live)
		c.waitFirst(s.Drops)
		c.done = true
	}
}

// steps checks the proof given with an assert. When the assert is about all
// values of a variable, the steps speak of one of them by its name, for which
// the condition behind if holds.
func (c *checker) steps(s *core.Stmt, name string) {
	outer := c.proof
	c.proof = true
	run := func(string) { s.Then = c.block(s.Then) }
	if e := s.Expr; e.Kind == core.All {
		t := integer
		if len(e.Args) == 2 {
			t = e.Args[0].Type.Elem
		}
		c.within(name, t, func(string) {
			c.scope[name].id = e.Name
			var known []*fact
			if when, _ := e.Args[len(e.Args)-1].When(); when != nil {
				known = factsOf(when, true)
			}
			c.knowing(known, func() { run("") })
		})
	} else {
		run("")
	}
	c.proof = outer
}

func (c *checker) condition(e *core.Expr) *core.Expr {
	if c.proof {
		return c.ghost(e, boolean)
	}
	return c.value(e, boolean)
}

func (c *checker) while(s *core.Stmt) {
	start := c.snapshot()
	c.steady(s.Pos, func() { s.Expr = c.value(s.Expr, boolean) })
	if !maps.Equal(c.live, start) {
		core.Fail(s.Pos, "moved", "a loop condition cannot move a value")
	}
	for i, e := range s.Invariants {
		s.Invariants[i] = c.ghost(e, boolean)
	}
	if s.Decreases == nil && !s.Hears {
		if !s.Expr.Endless() {
			core.Fail(s.Pos, "termination", "a loop needs a decreases line")
		}
		s.Hears = true
		defer c.waits(s.Pos)()
	}
	c.fnc.Hears = c.fnc.Hears || s.Hears
	c.measure(s.Decreases)
	l := &loop{start: start, hears: s.Hears}
	c.loops = append(c.loops, l)
	s.Then = c.block(s.Then)
	c.loops = c.loops[:len(c.loops)-1]
	if !c.done {
		for _, n := range slices.Sorted(maps.Keys(start)) {
			if !c.live[n] {
				core.Fail(s.Pos, "moved", "%s is moved inside the loop, so the next iteration would not have it", c.lost(n))
			}
		}
		var extra []string
		for n := range c.live {
			if !start[n] {
				extra = append(extra, n)
			}
		}
		sortNames(extra)
		s.Then = append(s.Then, c.release(s.Pos, extra)...)
	}
	c.live, c.done = start, s.Expr.Endless() && !l.broken
}

// waits begins a loop "while true" of which nothing shows that it ends. That is
// for loops that wait for something outside of the program or for a coroutine,
// and whether this one does is seen once it is known what each function calls.
func (c *checker) waits(pos core.Pos) func() {
	f, from, talks := c.fnc, len(c.called), c.fnc.Talks
	f.Talks = false
	return func() {
		// Code for any type may wait where that for one type does not.
		if !f.Talks && !f.Instance {
			c.waiting = append(c.waiting, waiting{pos, slices.Clone(c.called[from:])})
		}
		f.Talks = f.Talks || talks
	}
}

func (c *checker) match(s *core.Stmt) {
	if k := s.Expr.Kind; !c.proof && (s.Try && !s.Move || k == core.Call || k == core.Method) {
		c.matchCall(s)
		return
	}
	var t *core.Type
	var root *binding
	if s.Move {
		if c.proof || s.Expr.Kind != core.Var {
			c.needsVariable(s, s.Expr)
		}
		s.Expr = c.value(s.Expr, nil)
		if t = s.Expr.Type; t.Kind == core.Lent {
			s.Move, s.Expr = false, behind(s.Expr) // the parts stay where they are
			t = t.Elem
		}
	} else if c.proof {
		s.Expr = c.ghost(s.Expr, nil)
		t = s.Expr.Type
	} else {
		s.Expr = c.place(s.Expr)
		t = s.Expr.Type
		root = c.byID(core.Root(s.Expr).Name)
	}
	if root != nil && !root.frozen {
		root.frozen = true
		defer func() { root.frozen = false }()
	}
	decl := c.arms(s.Pos, t, &s.Arms)
	bodies := make([]*[]*core.Stmt, len(s.Arms))
	for i, a := range s.Arms {
		bodies[i] = &a.Body
	}
	c.branches(s.Pos, bodies, func(i int) {
		a := s.Arms[i]
		outer := c.scope
		c.scope = map[string]*binding{}
		for k, v := range outer {
			c.scope[k] = v
		}
		var fields []core.Param
		if c.proof {
			fields = decl.Logic[a.Variant].Fields
		} else {
			fields = decl.Machine[a.Variant].Fields
		}
		var held []string
		for k, n := range a.Binds {
			unseen := !c.proof && fields[k].Ghost // it has no value when the program runs
			owned := s.Move && !unseen && c.owns(fields[k].Type)
			if n == "_" && owned {
				n = fmt.Sprintf(".unused%d", k)
				for c.scope[n] != nil { // within a match that has one too
					n += "'"
				}
			}
			if n == "_" {
				continue
			}
			b := &binding{typ: fields[k].Type, ghost: c.proof || unseen, bound: !s.Move}
			if !s.Move && !c.proof && !unseen && (b.typ.Kind == core.Named || b.typ.Kind == core.Vec || b.typ.IsEnd() || b.typ.Kind == core.Atomic) {
				b.mode = core.Ref
			}
			c.declare(a.Pos, n, b)
			a.Binds[k] = b.id
			if owned {
				held = append(held, b.id)
			}
		}
		a.Body = c.block(a.Body)
		if !c.done {
			a.Body = append(a.Body, c.release(a.Pos, held)...)
		}
		c.scope = outer
	})
}

// matchCall gives the result of a call a name, so that its parts can move.
func (c *checker) matchCall(s *core.Stmt) {
	inner := *s
	inner.Move = true
	c.taken[".match"]++
	inner.Expr = &core.Expr{Kind: core.Var, Pos: s.Expr.Pos, Name: fmt.Sprintf(".match%d", c.taken[".match"])}
	name := &core.Stmt{Kind: core.Let, Pos: s.Pos, Name: inner.Expr.Name, Expr: s.Expr, Within: s.Within}
	*s = core.Stmt{Kind: core.Block, Pos: s.Pos, Then: c.block([]*core.Stmt{name, &inner})}
}

func (c *checker) byID(id string) *binding {
	for _, b := range c.scope {
		if b.id == id {
			return b
		}
	}
	return nil
}

// variant finds the constructor of t with a name, which may leave out the
// module.
func (c *checker) variant(pos core.Pos, t *core.Type, name string) int {
	c.here = pos
	if t.Kind == core.Named && c.made[t.Name].of != nil {
		for _, full := range []string{c.absolute(name), c.absolute(name) + stored} {
			if v, ok := c.variants[full]; ok && v.of == c.made[t.Name].of {
				return v.at
			}
		}
		for i, v := range c.prog.Type(t.Name).Logic {
			if v.Name[strings.LastIndexByte(v.Name, '.')+1:] == name {
				return i
			}
		}
	}
	if strings.HasPrefix(name, core.Several) {
		core.Fail(pos, "type", "this pattern is for %s values at once, and it meets a value of the type %s", strings.TrimPrefix(name, core.Several), t)
	}
	if c.mixes[t.Name] != nil {
		core.Fail(pos, "type", "%s is an interface, and match cannot tell what type a value of it has; give the interface a method for what differs", t)
	}
	core.Fail(pos, "type", "%s is not a constructor of %s%s", name, t, c.nowOfCase(t, name))
	return 0
}

// arms resolves the constructors of a match and requires all of them, once. A
// last arm for _ becomes one for each constructor that is left.
func (c *checker) arms(pos core.Pos, t *core.Type, list *[]*core.Arm) *core.TypeDecl {
	if arms := *list; len(arms) > 0 && arms[0].Name == passes {
		c.settleTry(pos, t, arms)
	}
	if t.Kind != core.Named {
		core.Fail(pos, "type", "match takes a value of a declared type, found %s", t)
	}
	decl := c.prog.Type(t.Name)
	seen := map[int]bool{}
	arms := *list
	var rest *core.Arm
	if n := len(arms) - 1; n >= 0 && arms[n].Name == "_" {
		rest, arms = arms[n], arms[:n:n]
	}
	for _, a := range arms {
		a.Variant = c.variant(a.Pos, t, a.Name)
		c.bareCase(t, a)
		if seen[a.Variant] {
			core.Fail(a.Pos, "duplicate", "%s is matched twice", a.Name)
		}
		seen[a.Variant] = true
		if n := len(decl.Logic[a.Variant].Fields); len(a.Binds) != n {
			core.Fail(a.Pos, "type", "%s has %d fields, the pattern names %d", a.Name, n, len(a.Binds))
		}
	}
	for i, v := range decl.Logic {
		if seen[i] {
			continue
		}
		if rest == nil {
			core.Fail(pos, "missing-case", "the match does not cover %s", v.Name)
		}
		a := &core.Arm{Pos: rest.Pos, Name: v.Name, Variant: i, Body: repeated(rest.Body), Result: duplicate(rest.Result)}
		for range v.Fields {
			a.Binds = append(a.Binds, "_")
		}
		arms = append(arms, a)
	}
	if rest != nil && len(seen) == len(decl.Logic) {
		core.Fail(rest.Pos, "duplicate", "nothing is left for _")
	}
	*list = arms
	return decl
}

func (c *checker) assign(s *core.Stmt) {
	if s.Place.Kind == core.Var {
		b := c.lookup(s.Place)
		if s.First {
			c.first(s, b)
			return
		}
		if !s.Counts {
			c.writable(s.Place, b)
		}
		s.Place.Name, s.Place.Type = b.id, b.typ
		if b.typ.Kind == core.Slice && b.mode == core.MutRef {
			core.Fail(s.Pos, "reference", "a mut view cannot be replaced; assign its elements")
		}
		s.Expr = c.outermost(s.Expr, b.typ)
		c.forget(b.id)
		if c.owns(b.typ) {
			s.DropOld = c.live[b.id] || b.mode == core.MutRef
			if b.mode == core.Own {
				if !s.DropOld {
					s.Drops = c.left(b.id)
				}
				c.live[b.id] = true
			}
		}
		return
	}
	s.Place = c.spot(s.Place)
	c.changes(s.Place)
	s.Expr = c.outermost(s.Expr, s.Place.Type)
	s.DropOld = c.owns(s.Place.Type)
	c.alive(s.Place)
}

// alive requires that nothing e reads was moved after e was checked.
func (c *checker) alive(e *core.Expr) {
	switch e.Kind {
	case core.Var, core.Field, core.Index, core.Shown:
		c.entire(e, "is moved by the same statement")
		for ; e.Kind == core.Field || e.Kind == core.Index || e.Kind == core.Shown; e = e.Args[0] {
			if e.Kind == core.Index {
				c.alive(e.Args[1])
			}
		}
	}
	for _, a := range e.Args {
		c.alive(a)
	}
}

// assignField checks what a proof does to a field that exists only in proofs.
func (c *checker) assignField(s *core.Stmt) {
	for at := s.Place; at.Kind != core.Var; at = at.Args[0] {
		if at.Kind != core.Field && (at.Kind != core.Index || calls(at.Args[1])) {
			core.Fail(s.Pos, "ghost", "a proof changes only names of its own and fields that exist only in proofs")
		}
	}
	defer func(outer bool) { c.proof = outer }(c.proof)
	c.proof = true
	s.Place = c.place(s.Place)
	if e := s.Place; e.Kind != core.Field || !c.unseen(e) {
		core.Fail(s.Pos, "ghost", "this exists when the program runs, so a proof cannot change it")
	}
	c.changes(s.Place)
	s.Expr = c.ghost(s.Expr, s.Place.Type)
}

func calls(e *core.Expr) bool {
	return e.Kind == core.Call || e.Kind == core.Method || slices.ContainsFunc(e.Args, calls)
}

// unseen says that the field of an impl that e reads exists only in proofs.
func (c *checker) unseen(e *core.Expr) bool {
	d := c.prog.Type(e.Args[0].Type.Name)
	return d.Struct && d.Machine[0].Fields[e.Index].Ghost
}

func (c *checker) lookup(e *core.Expr) *binding {
	if e.Name == "result" && c.result != nil {
		return &binding{id: "result", typ: c.result}
	}
	b := c.scope[e.Name]
	if b == nil && c.effectsHere(e.Name) {
		return &binding{id: core.EffectsName, typ: c.effectsType(e.Pos), ghost: true, mut: true}
	}
	if b == nil && e.Name == unwanted {
		core.Fail(e.Pos, "unknown-name", "%s stands for a value that nothing reads; give the value a name", unwanted)
	}
	if b == nil {
		core.Fail(e.Pos, "unknown-name", "%s is not declared%s", e.Name, c.amongClaims(e.Name)+c.ofItsType(e.Name))
	}
	return b
}

func (c *checker) writable(e *core.Expr, b *binding) {
	if b.ghost {
		core.Fail(e.Pos, "ghost", "%s exists only in proofs", plain(e.Name))
	}
	if !b.mut && strings.HasPrefix(e.Name, ".held") {
		core.Fail(e.Pos, "immutable", "only what a variable has can change, and this is a constant or what a call gives; clone it into a variable first")
	}
	if !b.mut {
		core.Fail(e.Pos, "immutable", "%s is not declared mut", e.Name)
	}
	if b.index {
		core.Fail(e.Pos, "immutable", "%s says where the for loop is, so only the loop changes it; continue leaves an element out, and a while loop can go in other steps", e.Name)
	}
	if b.frozen {
		core.Fail(e.Pos, "borrowed", "%s cannot change while a match looks inside it", e.Name)
	}
}

// changes requires that a place may be written to.
func (c *checker) changes(e *core.Expr) {
	root := core.Root(e)
	c.writable(root, c.byID(root.Name))
	c.forget(root.Name)
	for at := e; at != root; at = at.Args[0] {
		in := at.Args[0]
		c.parted(at)
		if at.Kind == core.Shown {
			core.Fail(e.Pos, "immutable", "a view is only for reading")
		}
		if in.Type.Kind == core.Slice && !(in == root && c.byID(root.Name).mode == core.MutRef) {
			core.Fail(e.Pos, "immutable", "a view is only for reading")
		}
		if at.Kind == core.Field && in.Type.Kind == core.Named && !c.prog.Type(in.Type.Name).Struct {
			core.Fail(e.Pos, "immutable", "%s belongs to one case of %s and is only read; assign a whole value", at.Name, in.Type)
		}
		if at.Kind == core.Field && in.Name != "self" {
			if m := c.made[in.Type.Name].of; m != nil && m.machine != nil && len(m.machine.Always) > 0 {
				core.Fail(e.Pos, "private", "a value of %s changes through its methods, which keep what always holds", in.Type)
			}
		}
	}
}

// named resolves a name that is no variable: a constant or a constructor
// without fields, perhaps of another module.
func (c *checker) named(e *core.Expr, machine bool) {
	c.here = e.Pos
	name := e.Name
	if of, short, ok := strings.Cut(name, apartBy); ok && e.Kind == core.Var && e.Index == spelled {
		c.puts(e, c.mods[of], short, machine) // a value that a call leaves out
		return
	}
	switch {
	case e.Kind == core.Field && e.Args[0].Kind == core.Var && c.scope[e.Args[0].Name] == nil:
		of := e.Args[0].Name
		if _, ok := c.at.mod.uses[of]; !ok && c.homeWith(of, e.Name) == nil {
			return
		}
		name = of + "." + name
	case e.Kind != core.Var || c.scope[e.Name] != nil:
		return
	}
	mod, short := c.at.mod, name
	if of, rest, ok := strings.Cut(name, "."); ok {
		if mod, short = c.at.mod.seen[of], rest; mod == nil {
			mod = c.homeWith(of, rest)
		}
	}
	if n := mod.consts[short]; n != nil {
		if c.shown(mod, short); mod == c.at.mod {
			c.promise(short)
		}
		c.puts(e, mod, short, machine)
		return
	}
	if _, ok := c.variants[mod.full(short)]; ok {
		e.Kind, e.Name, e.Args = core.Call, name, nil
		return
	}
	if _, known := mod.open[short]; mod != c.at.mod && !known {
		if now := mod.now(short); now != "" {
			core.Fail(e.Pos, "private", "the module %s has no %s%s", mod.prefix, short, now)
		}
	}
}

// puts puts the constant of a module in the place of e.
func (c *checker) puts(e *core.Expr, mod *module, name string, machine bool) {
	if k := mod.made[name]; k != nil {
		c.gives(e, k, machine)
		return
	}
	if n := mod.consts[name]; n.Kind == core.Num && n.Num.Sign() < 0 {
		e.Kind, e.Name, e.Index = core.Neg, "", 0
		e.Args = []*core.Expr{{Kind: core.Num, Pos: e.Pos, Num: new(big.Int).Neg(n.Num)}}
	} else {
		e.Kind, e.Name, e.Index, e.Num, e.Args = n.Kind, n.Name, 0, n.Num, nil
		if n.Kind == core.Text {
			e.Index = n.Index
		}
	}
}

// constructor turns a call of a constructor into the value it makes.
func (c *checker) constructor(e *core.Expr, want *core.Type, machine bool) bool {
	if e.Kind != core.Call || e.Index == resolved {
		return false
	}
	full := c.full(e)
	v, ok := c.variants[full]
	if s, has := c.variants[full+stored]; has && machine {
		v, ok, full = s, true, full+stored
	}
	if !ok {
		return false
	}
	from := v.of.logic
	if machine || from == nil {
		from = v.of.machine
	}
	if from == nil {
		core.Fail(e.Pos, "unknown-type", "nothing says how %s is stored, so it needs an impl", v.of.name)
	}
	shape := from.Logic
	if from == v.of.machine {
		shape = from.Machine
	}
	fields := shape[v.at].Fields
	self := &core.Type{Kind: core.Named, Name: from.Name}
	for _, q := range v.of.params {
		self.Args = append(self.Args, &core.Type{Kind: core.Named, Name: q.name})
	}
	ordered(e, fields)
	c.bare(e, want)
	args := c.wanted(e, v.of, want)
	if args == nil {
		args = c.solve(e, decl{mod: from.mod, params: v.of.params, pos: e.Pos}, c.targs(e, machine), fields, e.Args, self, want, machine)
		c.caller = core.Pos{} // instance is given the place
	}
	if name := strings.TrimSuffix(v.of.name, stored); from == v.of.machine && v.of.hides() && strings.TrimSuffix(c.owner, stored) != name {
		core.Fail(e.Pos, "private", "%s stands for something else than it stores, so code makes one with a method or a fn of its impl, and only promises and proofs can write %s(...)", name, name)
	}
	for _, f := range fields {
		c.visible(e, v.of, f)
	}
	e.Kind, e.Variant, e.Type = core.Make, v.at, c.instance(e.Pos, v.of, args, machine)
	e.Name = full
	return true
}

// wanted gives the type arguments of a constructor where a type that it makes
// is wanted, or nil.
func (c *checker) wanted(e *core.Expr, of *typeEntry, want *core.Type) []*core.Type {
	if want == nil || want.Kind != core.Named || len(e.Targs) > 0 || c.made[want.Name].of != of {
		return nil
	}
	return c.made[want.Name].args
}

func (c *checker) targs(e *core.Expr, machine bool) []*core.Type {
	out := make([]*core.Type, len(e.Targs))
	for i, t := range e.Targs {
		out[i] = c.resolve(e.Pos, t, machine)
		if !machine {
			out[i] = out[i].Logic()
		}
	}
	return out
}

// hides says that values are stored in another way than promises see them, which the methods of
// the type alone know.
func (e *typeEntry) hides() bool {
	return e.machine != nil && e.machine.Model != nil && e.machine.twin == nil
}

// visible keeps the fields of an impl to its module, and those of one that stands
// for something else to its methods.
func (c *checker) visible(e *core.Expr, of *typeEntry, f core.Param) {
	name := strings.TrimSuffix(of.name, stored)
	own := strings.TrimSuffix(c.owner, stored) == name
	if f.Private && own && c.inner != nil {
		*c.inner = true
	}
	switch m := of.machine; {
	case !f.Private || own || m == nil:
	case of.hides():
		core.Fail(e.Pos, "private", "%s stands for something else than it stores, so only its methods know its field %s", name, f.Name)
	case m.mod != c.at.mod:
		core.Fail(e.Pos, "private", "only the module of %s can use its field %s; it has no pub", name, f.Name)
	}
}

// method finds what a method call names. It returns the full name of the
// function and the type arguments that are known from the text, or a value to
// call it on.
func (c *checker) method(e *core.Expr) (static string, given []*core.Type, ok bool) {
	r := e.Args[0]
	switch {
	case r.Kind == core.Var && c.scope[r.Name] == nil:
		if c.behindIts(e, r.Name) {
			return "", nil, false
		}
		if name, ok := c.ofHome(e, r.Name); ok {
			return name, append(r.Targs[:len(r.Targs):len(r.Targs)], e.Targs...), true
		}
		if now := c.nowIn(r.Name, e.Name); now != "" && r.Name == core.EffectsName {
			core.Fail(e.Pos, "unknown-name", "there is no effects.%s%s", e.Name, now)
		}
		if _, module := c.at.mod.uses[r.Name]; module {
			return r.Name + "." + e.Name, e.Targs, true
		}
		if (capital(r.Name) || textTypes[r.Name]) && c.at.args[r.Name] == nil && c.types[c.absolute(r.Name)] != nil {
			return r.Name + "." + e.Name, append(r.Targs[:len(r.Targs):len(r.Targs)], e.Targs...), true
		}
	case r.Kind == core.Field && r.Args[0].Kind == core.Var && c.scope[r.Args[0].Name] == nil && capital(r.Name):
		if _, module := c.at.mod.uses[r.Args[0].Name]; module && !c.isCase(r) {
			return r.Args[0].Name + "." + r.Name + "." + e.Name, append(r.Targs[:len(r.Targs):len(r.Targs)], e.Targs...), true
		}
	}
	return "", nil, false
}

// isCase says that a name of another module is that of a constructor and of no type,
// so that in ecdh.P256.size() it is the value that the method is called on.
func (c *checker) isCase(e *core.Expr) bool {
	full := c.at.mod.seen[e.Args[0].Name].full(e.Name)
	_, ok := c.variants[full]
	return ok && c.types[full] == nil && c.interfaces[full] == nil
}

// literal gives the type of a number that is written out.
func literal(e *core.Expr) *core.Type {
	switch {
	case word64.Has(e.Num):
		return word64
	case !long.Has(e.Num):
		core.Fail(e.Pos, "overflow", "%s does not fit in u64", e.Num)
	}
	return long
}
