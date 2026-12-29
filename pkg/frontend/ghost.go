package frontend

import (
	"cmp"
	"math/big"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// ghost checks an expression of a spec or a proof. Its types are mathematical.
func (c *checker) ghost(e *core.Expr, want *core.Type) *core.Expr {
	return c.becomes(c.meaning(e, want), want)
}

// becomes gives a value that was checked the type that is wanted.
func (c *checker) becomes(e *core.Expr, want *core.Type) *core.Expr {
	if x := c.given(e, want, false); x != nil {
		return x
	}
	if x := c.asBytes(e, want, false); x != nil {
		return x
	}
	if want == nil && !c.carries(e.Type) || want != nil && !core.Same(e.Type, want) {
		e = c.abstract(e)
	}
	if want != nil && !core.Same(e.Type, want) {
		mistaken(e.Pos, want, e.Type)
		core.Fail(e.Pos, "type", "expected %s, found %s", want, e.Type)
	}
	return e
}

// raw checks an expression without going from an impl to what it stands for.
func (c *checker) raw(e *core.Expr) *core.Expr { return c.meaning(e, nil) }

// abstract gives what a value stands for in specifications.
func (c *checker) abstract(e *core.Expr) *core.Expr {
	t := c.stands(e.Type)
	if core.Same(t, e.Type) {
		return e
	}
	if e.Type.IsSeq() {
		out := replaced(c.prog.Meaning(e.Type), map[string]*core.Expr{"self": e})
		if c.fnc == nil {
			c.called = append(c.called, out.Name)
		}
		return out
	}
	if means := c.prog.Type(e.Type.Name).Model; means != nil && means.Kind == core.Call && means.Index == resolved {
		if _, open := c.again[means.Name]; open {
			c.again[means.Name] = true
		}
		if c.fnc == nil {
			c.called = append(c.called, means.Name)
		}
		return replaced(means, map[string]*core.Expr{"self": e})
	}
	out := node(core.Model, e.Pos, e)
	out.Type = t
	if c.fnc == nil {
		c.called = append(c.called, c.meets(out, map[string]bool{})...)
	}
	return out
}

func (c *checker) within(name string, t *core.Type, run func(id string)) {
	outer := c.scope
	c.scope = map[string]*binding{}
	for k, v := range outer {
		c.scope[k] = v
	}
	delete(c.scope, name)
	id := c.unique(name)
	c.scope[name] = &binding{id: id, typ: t, ghost: true}
	run(id)
	c.scope = outer
}

// met says whether e, which is wanted as a t, is what a t stands for. What it is
// put together with then has to be given up for that too.
func (c *checker) met(e *core.Expr, t *core.Type) bool {
	if core.Same(c.stands(t), t.Logic()) {
		return false
	}
	u, bad := c.attempt(duplicate(e), false)
	return bad == nil && core.Same(u, c.stands(t))
}

// copied gives the value itself for a clone() of it. Promises and proofs own
// nothing, and what the compiled code makes is equal to what it copies, in each
// of its parts. No type can say otherwise, as everyValue shows. So this only has to
// refuse what code cannot copy.
func (c *checker) copied(e *core.Expr) *core.Expr {
	for e.Kind == core.Method && e.Name == "clone" && len(e.Args) == 1 {
		r := e.Args[0]
		if _, _, static := c.method(e); static || r.Kind == core.Var && c.scope[r.Name] == nil && c.at.mod.consts[r.Name] == nil {
			break // a module or a type has it, and not a value
		}
		t := c.raw(duplicate(r)).Type
		if t.Kind == core.Atomic {
			notOfAtomic(e, t)
		}
		// Code gets the same end for another owner, and what it gives has a name in
		// proofs when a function does no more than that.
		if !t.IsEnd() || c.making == "" || c.judged {
			c.copyable(e.Pos, t, map[string]bool{})
		}
		if c.standsForAny() {
			c.needsClone(e.Pos, t, "copied")
		}
		e = r
	}
	return e
}

// copyable refuses what single and still refuse for code. A type of promises has
// no fields that are stored, so this looks at those that it has there as well.
func (c *checker) copyable(pos core.Pos, t *core.Type, seen map[string]bool) {
	still(pos, t)
	c.single(pos, t, "copied")
	if t.IsSeq() {
		c.copyable(pos, t.Elem, seen)
	}
	if t.Kind != core.Named || seen[t.Name] || c.prog.Type(t.Name).Shared {
		return
	}
	seen[t.Name] = true
	if of := c.made[t.Name].of; of != nil {
		if way := c.types[of.name+stored]; way != nil && c.methodOf(way, dropping) != nil {
			core.Fail(pos, "owner", "a %s is closed when its owner gives it up, so there is only one, and nothing that holds one can be copied", t)
		}
	}
	for _, v := range c.prog.Type(t.Name).Logic {
		for _, f := range v.Fields {
			if !f.Ghost {
				c.copyable(pos, f.Type, seen)
			}
		}
	}
}

func (c *checker) meaning(e *core.Expr, want *core.Type) *core.Expr {
	e = c.copied(e)
	c.withType(e)
	c.named(e, false)
	c.applied(e)
	c.holds(e, want, false)
	if e.Kind == core.Method {
		c.ghostMethod(e)
	}
	c.constructor(e, want, false)
	checked := 0 // how many of the sides of an operator were looked at
	sub := func(i int, t *core.Type) {
		if i < checked {
			e.Args[i] = c.becomes(e.Args[i], t)
			return
		}
		e.Args[i] = c.ghost(e.Args[i], t)
	}
	list := func(i int, want *core.Type) *core.Type {
		sub(i, want)
		if !e.Args[i].Type.IsSeq() {
			notListed(e.Args[i])
		}
		return e.Args[i].Type
	}
	seq := func(i int) *core.Type { return list(i, c.listedText(e.Args[i], nil, false)) }
	if _, method := operator(e); method != "" {
		out, both := c.operatesIn(e, want)
		if out != nil {
			return out
		}
		if checked = 1; both {
			checked = 2
		}
	}
	switch e.Kind {
	case core.Num:
		if character(e) {
			if x := c.literalChar(e, want, false); x != nil {
				return x
			}
		}
		e.Type = integer
	case core.Truth:
		e.Type = boolean
	case core.Text:
		return c.literalText(e, want, false)
	case core.Var:
		b := c.lookup(e)
		e.Name, e.Type = b.id, b.typ.Logic()
	case core.Old:
		b := c.scope[e.Name]
		if b == nil || !b.param || c.fnc == nil {
			core.Fail(e.Pos, "unknown-name", "old takes a parameter of the function")
		}
		if c.before {
			core.Fail(e.Pos, "syntax", "require speaks of the start of a call, where %s is not changed yet; leave out old", e.Name)
		}
		e.Type = b.typ.Logic()
	case core.Real:
		e.Type = float
	case core.Math:
		f := core.Functions[e.Name]
		arity(e, f.Params)
		for i := range e.Args {
			sub(i, kind(f.Takes).Logic())
		}
		e.Type = kind(f.Gives).Logic()
	case core.Neg:
		sub(0, nil)
		e.Type = numeric(e, integer)
	case core.Not:
		sub(0, boolean)
		e.Type = boolean
	case core.Add:
		if want != nil && want.Kind == core.Named {
			want = nil // no operation of the language gives that
		}
		sub(0, want)
		if t := e.Args[0].Type; t.IsSeq() {
			e.Kind = core.Concat
			if c.met(e.Args[1], t) {
				e.Args[0] = c.abstract(e.Args[0])
				t = e.Args[0].Type
			}
			sub(1, t)
			e.Type = t
			return e
		}
		e.Type = numeric(e, integer)
		sub(1, e.Type)
	case core.Sub, core.Mul, core.Div, core.Mod:
		sub(0, nil)
		e.Type = numeric(e, integer)
		sub(1, e.Type)
	case core.BitAnd, core.BitOr, core.BitXor, core.Shl, core.Shr:
		sub(0, integer)
		sub(1, integer)
		c.shifted(e, false)
		of := map[core.Kind]string{core.BitAnd: "both", core.BitOr: "either", core.BitXor: "differ", core.Shl: "two", core.Shr: "two"}[e.Kind]
		if of == "" {
			e.Type = integer
			return e
		}
		x, y := e.Args[0], e.Args[1]
		call := node(core.Call, e.Pos, x, y)
		call.Name, call.Type = c.def(c.defs[c.prog.Bits+of], nil).Name, integer
		if c.fnc == nil {
			c.called = append(c.called, call.Name)
		}
		if of != "two" {
			return call
		}
		call.Args = []*core.Expr{y}
		e.Kind = map[core.Kind]core.Kind{core.Shl: core.Mul, core.Shr: core.Div}[e.Kind]
		e.Args = []*core.Expr{x, call}
		e.Type = integer
	case core.Lt, core.Le:
		sub(0, nil)
		sub(1, numeric(e, integer))
		e.Type = boolean
	case core.Eq, core.Ne:
		if e.Args[0].Kind == core.ListOf && len(e.Args[0].Args) == 0 || undecided(e.Args[0]) {
			e.Args[0], e.Args[1] = e.Args[1], e.Args[0]
		}
		sub(0, c.beside(e.Args[0], e.Args[1]))
		if isString(e.Args[0].Type) && !c.wording(e.Args[1], false) {
			if t, bad := c.attempt(duplicate(e.Args[1]), false); bad == nil && isBytes(t) {
				e.Args[0] = bytesIn(e.Args[0], false) // one side is bytes, so both are
			}
		}
		c.comparable(e)
		if c.carries(e.Args[0].Type) {
			if t, bad := c.attempt(duplicate(e.Args[1]), false); bad == nil && !core.Same(t, e.Args[0].Type) {
				e.Args[0] = c.abstract(e.Args[0])
			}
		}
		sub(1, e.Args[0].Type)
		if t := e.Args[0].Type; c.carries(t) && c.prog.Tells(t) {
			e.Args[0], e.Args[1] = c.abstract(e.Args[0]), c.abstract(e.Args[1]) // as code compares them
		}
		e.Type = boolean
	case core.And, core.Or:
		sub(0, boolean)
		c.knowing(factsOf(e.Args[0], e.Kind == core.And), func() { sub(1, boolean) })
		e.Type = boolean
	case core.Cond:
		sub(0, boolean)
		c.knowing(factsOf(e.Args[0], true), func() {
			if want == nil {
				want = c.beside(e.Args[1], e.Args[2])
			}
			sub(1, want)
		})
		c.knowing(factsOf(e.Args[0], false), func() { sub(2, e.Args[1].Type) })
		e.Type = e.Args[1].Type
	case core.Index:
		t := seq(0)
		sub(1, integer)
		e.Type = t.Elem
	case core.SliceOf:
		var of *core.Type
		if handmade(e.Args[0]) && want != nil && numbers(want) {
			of = want
		} else {
			of = c.listedText(e.Args[0], nil, false)
		}
		e.Type = list(0, of)
		sub(1, integer)
		sub(2, integer)
	case core.Len:
		arity(e, 1)
		seq(0)
		e.Type = integer
	case core.Size:
		if c.judged && !c.told {
			core.Fail(e.Pos, "not-executable", "size belongs in a decreases line, a proof, or an ensure line of a fn that says its answer")
		}
		arity(e, 1)
		sub(0, nil)
		e.Args[0] = c.abstract(e.Args[0]) // for a list as for its elements, so that one is smaller
		e.Type = integer
	case core.Set:
		arity(e, 3)
		e.Type = seq(0)
		if c.met(e.Args[2], e.Type.Elem) {
			e.Args[0] = c.abstract(e.Args[0])
			e.Type = e.Args[0].Type
		}
		sub(1, integer)
		sub(2, e.Type.Elem)
	case core.ListOf:
		var elem *core.Type
		if want != nil && want.Kind == core.List {
			elem = want.Elem
		}
		if elem == nil && len(e.Args) == 0 {
			core.Fail(e.Pos, "type", "the element type of [] is not known here; write none: List[int] = [] in a line of its own ahead of this, with the type of its elements, and none here")
		}
		if elem == nil {
			elem = c.followsAll(e.Args, false)
		}
		for i := range e.Args {
			sub(i, elem)
			if elem == nil { // a number has no mark that the place asks for
				elem = e.Args[i].Type
			}
		}
		e.Type = &core.Type{Kind: core.List, Elem: elem}
	case core.Call:
		if e.Index != resolved {
			if x := c.saidOfType(e); x != nil {
				return c.ghost(x, want)
			}
		}
		var d *core.Def
		if e.Index == resolved {
			d = c.prog.Def(e.Name)
		} else {
			d = c.defined(e, want)
		}
		c.spoken(e, d)
		e.Name = d.Name
		ordered(e, d.Params)
		arity(e, len(d.Params))
		for i, p := range d.Params {
			sub(i, p.Type)
		}
		e.Type = d.Result
	case core.Hash:
		if c.judged {
			core.Fail(e.Pos, "not-executable", "hash gives a number that differs between programs, so a promise cannot use it")
		}
		arity(e, 1)
		sub(0, nil)
		e.Type = integer
	case core.Holds, core.Model:
		arity(e, 1)
		e.Args[0] = c.raw(e.Args[0])
		m := c.made[e.Args[0].Type.Name].of
		if e.Kind == core.Model && c.carries(e.Args[0].Type) {
			e.Type = c.stands(e.Args[0].Type)
			break
		}
		if m == nil || m.machine == nil {
			core.Fail(e.Pos, "type", "%s has no fields%s", e.Args[0].Type, c.behind(e))
		}
		if e.Kind == core.Holds {
			e.Type = boolean
			break
		}
		if m.machine.Model == nil {
			core.Fail(e.Pos, "type", "%s has no model", m.name)
		}
		e.Type = c.stands(e.Args[0].Type)
	case core.With:
		return c.with(e, want)
	case core.Make:
		fields := c.prog.Type(e.Type.Name).Logic[e.Variant].Fields
		arity(e, len(fields))
		for i, f := range fields {
			sub(i, f.Type)
		}
	case core.Field:
		e.Args[0] = c.raw(e.Args[0])
		// A type that only holds what an impl stores has the same fields.
		if t := e.Args[0].Type; t.Kind == core.Named && c.made[t.Name].of != nil && !c.carries(t) {
			if of := c.made[t.Name].of; c.owner != of.name || of.twins() || !slices.ContainsFunc(c.prog.Type(t.Name).Logic[0].Fields, func(f core.Param) bool { return f.Name == e.Name }) {
				e.Args[0] = c.abstract(e.Args[0])
			} else if c.inner != nil {
				*c.inner = true
			}
		}
		c.field(e, false)
	case core.Is:
		sub(0, nil)
		c.test(e)
	case core.LetIn:
		if len(e.Targs) > 0 {
			e.Args[0], e.Targs = c.ghost(e.Args[0], c.resolve(e.Pos, e.Targs[0], false)), nil
		} else {
			e.Args[0] = c.raw(e.Args[0])
		}
		severally(e.Args[0], e.Index)
		c.within(e.Name, e.Args[0].Type, func(id string) {
			e.Name = id
			sub(1, want)
		})
		e.Type = e.Args[1].Type
	case core.Case:
		if e.Move || intricate(e.Arms) {
			return c.ghost(c.unfolded(e), want)
		}
		sub(0, nil)
		decl := c.arms(e.Pos, e.Args[0].Type, &e.Arms)
		for _, a := range e.Arms {
			c.bind(a, decl.Logic[a.Variant].Fields, 0, func() {
				a.Result = c.ghost(a.Result, want)
				want = a.Result.Type
			})
		}
		e.Type = want
	case core.Table:
		return c.writtenTable(e, want, false)
	case core.Total, core.Each:
		return c.gather(e, want)
	case core.All, core.Any:
		elem := integer
		switch len(e.Args) {
		case 1:
			if c.judged {
				core.Fail(e.Pos, "not-executable", "a promise quantifies over a range or a list, so it can run")
			}
		case 2:
			if elem = seq(0).Elem; e.Kind == core.Any {
				if x := c.hasMeans(e); x != nil {
					return x
				}
			}
		case 3:
			sub(0, integer)
			sub(1, integer)
		}
		c.within(e.Name, elem, func(id string) {
			e.Name = id
			sub(len(e.Args)-1, boolean)
		})
		e.Type = boolean
	case core.Format:
		return c.joinedAs(e, want)
	case core.Try:
		misplacedTry(e.Pos)
	default:
		core.Fail(e.Pos, "ghost", "this expression cannot be used in a promise or a proof")
	}
	return e
}

// spoken takes note that e speaks of what a def gives.
func (c *checker) spoken(e *core.Expr, d *core.Def) {
	if !e.Echo {
		c.speaks(d)
	}
	if c.judged && d.Ghost && !c.ofCode(d) {
		core.Fail(e.Pos, "weakened-spec", "a promise cannot use %s, which another file defines", d.Name)
	}
	if c.fnc == nil {
		c.called = append(c.called, d.Name)
	}
}

func (c *checker) bind(a *core.Arm, fields []core.Param, i int, run func()) {
	for i < len(a.Binds) && a.Binds[i] == "_" {
		i++
	}
	if i == len(a.Binds) {
		run()
		return
	}
	c.within(a.Binds[i], fields[i].Type, func(id string) {
		a.Binds[i] = id
		c.bind(a, fields, i+1, run)
	})
}

func (c *checker) proofCall(s *core.Stmt) {
	e := s.Expr
	c.withType(e)
	name, given := e.Name, e.Targs
	if e.Kind == core.Method {
		var ok bool
		if name, given, ok = c.method(e); ok {
			e.Args = e.Args[1:]
		} else {
			r := c.raw(duplicate(e.Args[0])).Type
			if m := c.made[r.Name].of; r.Kind == core.Named && m != nil && c.fns[m.name+"."+e.Name] == nil {
				r = c.stands(r)
			}
			m := c.made[r.Name]
			c.atHome(e, r, false)
			if of, _ := c.ownerOf(r, e.Name, false); of != "" {
				if of == "int" {
					of = "i64" // the laws of all whole numbers are the same
				}
				c.proofOf(s, e, c.fns[of+"."+e.Name], nil)
				return
			}
			if r.Kind != core.Named {
				core.Fail(e.Pos, "unknown-name", "%s has no methods", r)
			}
			if c.prog.Type(r.Name).Opaque {
				f := c.promisedFn(&core.Type{Kind: core.Named, Name: r.Name}, e.Name)
				if f == nil || !f.Proof {
					core.Fail(e.Pos, "unknown-name", "nothing promises that %s has a law named %s", r, e.Name)
				}
				c.proves(e, f)
				return
			}
			name = m.of.name + "." + e.Name
			c.proofOf(s, e, c.fns[name], nil)
			return
		}
	} else if e.Kind != core.Call {
		core.Fail(s.Pos, "unknown-name", "this takes a call of a proof")
	}
	c.here = e.Pos
	c.proofOf(s, e, c.fns[c.absolute(name)], given)
}

func (c *checker) proofOf(s *core.Stmt, e *core.Expr, t *fnDecl, given []*core.Type) {
	if t == nil || !t.Proof {
		core.Fail(s.Pos, "unknown-name", "there is no proof named %s", e.Name)
	}
	given = slices.Clone(given) // what the text says is for other types as well
	for i := range given {
		given[i] = c.stands(c.resolve(e.Pos, given[i], false))
	}
	ordered(e, c.asks(t))
	c.proves(e, c.fn(t, c.solve(e, t.decl, given, t.Params, e.Args, nil, nil, false)))
}

func (c *checker) proves(e *core.Expr, f *core.Fn) {
	e.Kind, e.Name = core.Call, f.Name
	c.called = append(c.called, f.Name)
	ordered(e, f.Params)
	arity(e, len(f.Params))
	for i, p := range f.Params {
		e.Args[i] = c.ghost(e.Args[i], p.Type)
	}
	e.Type = nothing
}

// defined finds the def that a call names and settles its type arguments.
func (c *checker) defined(e *core.Expr, want *core.Type) *core.Def {
	full := c.full(e)
	t := c.defs[full]
	if t == nil && c.specs[full] == nil {
		if t = c.judgedBy(full); t == nil {
			t = c.judgedBy(c.tableNew(e.Name))
		}
		if t == nil {
			if s := c.steadyBy(full); s != nil {
				return c.unsaid(e, s, want)
			}
		}
	}
	if t == nil {
		switch {
		case c.specs[full] != nil:
			return c.unsaid(e, c.specs[full], want)
		case c.fns[full] != nil:
			c.behindEntriesIn(c.fns[full])
			core.Fail(e.Pos, "unknown-name", "%s does more than compute a value from names, if, match and return, so promises and proofs cannot use it", e.Name)
		}
		if of, name, ok := strings.Cut(e.Name, "."); ok && len(e.Args) > 0 && c.declaredFor(of, name) {
			core.Fail(e.Pos, "unknown-name", "%[1]s is written behind the value: %[2]s.%[1]s(...)", name, asText(e.Args[0]))
		}
		core.Fail(e.Pos, "unknown-name", "there is no fn named %s%s", e.Name, c.nowOfCall(e)+languageNow(e.Name))
	}
	ordered(e, c.valued(t.mod, t.Name, t.Params))
	return c.def(t, c.solve(e, t.decl, c.targs(e, false), t.Params, e.Args, t.Result, want, false))
}

// ofCode says that a def is a method of a type that code declares, or of one
// that code stores in another way. The file with
// the promises cannot name such a type, so a promise comes to its methods only
// for the code that puts the type in the place of a type parameter.
func (c *checker) ofCode(d *core.Def) bool {
	name, _, _ := strings.Cut(d.Name, "[")
	t := c.defs[name]
	if t == nil || t.promised {
		return t != nil
	}
	owner, _, method := strings.Cut(t.Name, ".")
	e := c.types[t.mod.full(strings.TrimSuffix(owner, stored))]
	if !method || e == nil {
		return false
	}
	from := e.logic
	if from == nil {
		from = e.machine
	}
	return !promising(from.Pos)
}

// ghostMethod turns a method call in a spec or a proof into a plain call.
func (c *checker) ghostMethod(e *core.Expr) {
	c.behindEntries(e)
	if name, given, ok := c.method(e); ok {
		e.Kind, e.Name, e.Targs, e.Args = core.Call, name, given, e.Args[1:]
		return
	}
	if r := e.Args[0]; r.Kind == core.Var && c.scope[r.Name] == nil && c.at.args[r.Name] != nil {
		c.meansOfType(e, c.at.args[r.Name].Logic())
		return
	}
	on := c.raw(duplicate(e.Args[0]))
	t := on.Type
	if !commonly(e) && c.functionField(c.stands(t), e.Name, false) && (c.functionField(t, e.Name, false) || c.prog.Meaning(t) != nil) {
		f := node(core.Field, e.Pos, e.Args[0])
		f.Name, e.Args[0], e.Name = e.Name, f, applies
		t = c.raw(duplicate(f)).Type
	}
	c.calledHere(e, t)
	if c.meansOfTable(e, t) {
		return
	}
	for _, of := range []*core.Type{t, c.keptAs(on)} {
		if of == nil {
			continue
		}
		if x := c.said(e, of); x != nil {
			*e = *x
			return
		}
	}
	if m := c.made[t.Name].of; t.Kind == core.Named && m != nil && c.defs[m.name+"."+e.Name] == nil {
		c.obscures(e, t)
		t = c.stands(t)
	}
	if c.meansAtHome(e, t) {
		return
	}
	if word := c.takesIt(e, t); word != "" {
		if f := c.fns[c.making]; f != nil && !f.spec && c.fnc == nil {
			c.joinsViews(e, t, word) // it may be meant for code as well
		}
		c.notes(e.Pos, "unknown-name", "%s is a function of %s and no method: write %s", e.Name, word, cmp.Or(c.at.mod.aheadOf(e.Pos, word), word+"."+e.Name+"(...)"))
		e.Kind, e.Name = core.Call, word+"."+e.Name
		return
	}
	name, _ := c.ownerOf(t, e.Name, false)
	if args := c.entriesOf(t); args != nil && name == "" {
		if d := c.judgedBy(c.mods[mapPath].full(mapType + "." + e.Name)); d != nil && len(d.params) == len(args) {
			e.Kind, e.Name, e.Index = core.Call, c.def(d, args).Name, resolved
			return
		}
	}
	if t.Kind != core.Named && name == "" {
		core.Fail(e.Pos, "unknown-name", "%s has no method %s in promises and proofs%s", t, e.Name, former[e.Name]+c.nowAtHome(t, e.Name)+c.behind(e))
	}
	if t.Kind == core.Named && c.prog.Type(t.Name).Opaque {
		p := c.promisedDef(t, e.Name)
		if p == nil {
			core.Fail(e.Pos, "unknown-name", "nothing promises that %s has a fn named %s that proofs can use%s", t, e.Name, c.nowOf(t, e.Name))
		}
		e.Kind, e.Name, e.Index = core.Call, p.Name, resolved
		return
	}
	if t.Kind == core.Named {
		name = c.made[t.Name].of.name
	}
	if name += "." + e.Name; c.defs[name] == nil {
		c.noText(e, t)
		if m := c.made[t.Name]; t.Kind == core.Named && m.of != nil {
			if d := c.judgedBy(name); d != nil && len(m.args) == len(d.params) {
				c.offered(e.Pos, t, e.Name, false)
				e.Kind, e.Name, e.Index = core.Call, c.def(d, m.args).Name, resolved
				return
			}
			if s := c.steadyBy(name); s != nil {
				c.offered(e.Pos, t, e.Name, false)
				e.Kind = core.Call
				e.Name, e.Index = c.unsaid(e, s, nil).Name, resolved
				return
			}
		}
	}
	if c.defs[name] != nil || c.behind(e) == "" {
		c.offered(e.Pos, t, e.Name, false)
	}
	if c.defs[name] == nil && c.behind(e) == "" && (c.fns[name] != nil || c.specs[name] != nil) {
		core.Fail(e.Pos, "unknown-name", "a promise or a proof cannot use %[1]s, since it has only ensure lines or steps; it can if %[2]s says with return what it gives, or if it is a fn outside of the type, as %[2]s(%[3]s)", core.Plain(name), e.Name, asText(e.Args[0]))
	}
	if c.defs[name] == nil {
		core.Fail(e.Pos, "unknown-name", "there is no fn named %s that promises and proofs can use%s%s", name, former[name[strings.LastIndexByte(name, '.')+1:]], c.nowOf(t, e.Name)+c.behind(e))
	}
	e.Kind, e.Name = core.Call, name
	// The name is full already, so it is looked up outside every module.
	d := c.defs[name]
	if m := c.made[t.Name]; t.Kind == core.Named && (m.of.nameless || m.of.logic == nil && len(m.args) == len(d.params) && len(e.Targs) == 0) {
		// A method of what is stored has the types of just that. To solve them
		// would give what they stand for.
		e.Name, e.Index = c.def(d, m.args).Name, resolved
		return
	}
	ordered(e, c.valued(d.mod, d.Name, d.Params))
	e.Name = c.def(d, c.solve(e, d.decl, c.targs(e, false), d.Params, e.Args, d.Result, nil, false)).Name
	e.Index = resolved
}

// meansOfType resolves T.name(...) as ofType does, for promises and proofs.
func (c *checker) meansOfType(e *core.Expr, t *core.Type) {
	var d *core.Def
	t = c.withMaps(t)
	if t.Kind == core.Named && c.prog.Type(t.Name).Opaque {
		d = c.promisedDef(t, e.Name)
	} else if m := c.made[t.Name]; t.Kind == core.Named && m.of != nil {
		if of := c.defs[m.of.name+"."+e.Name]; of != nil {
			d = c.def(of, m.args)
		}
	} else if of, args := c.ownerOf(t, e.Name, false); c.defs[of+"."+e.Name] != nil {
		d = c.def(c.defs[of+"."+e.Name], args)
	}
	if d == nil || len(d.Params) > 0 && d.Params[0].Name == "self" {
		core.Fail(e.Pos, "unknown-name", "%s has no fn %s that promises and proofs can call without a value%s", e.Args[0].Name, e.Name, c.nowOf(t, e.Name))
	}
	e.Kind, e.Name, e.Index, e.Args = core.Call, d.Name, resolved, e.Args[1:]
}

// resolved marks a call whose name already is that of an instance.
const resolved = -1

// spelled marks a call whose name is full already.
const spelled = -2

// with makes a record like another one, except for the fields given.
func (c *checker) with(e *core.Expr, want *core.Type) *core.Expr {
	r := c.ghost(e.Args[0], nil)
	d := c.prog.Type(r.Type.Name)
	if r.Type.Kind != core.Named || !d.Struct {
		core.Fail(e.Pos, "type", "with takes a record, found %s", r.Type)
	}
	of := c.made[r.Type.Name].of
	out := node(core.Make, e.Pos)
	out.Type, out.Name = r.Type, d.Logic[0].Name
	for i, f := range d.Logic[0].Fields {
		at := slices.IndexFunc(e.Arms, func(a *core.Arm) bool { return a.Name == f.Name })
		if at < 0 {
			keep := node(core.Field, e.Pos, r)
			keep.Name, keep.Index, keep.Type = f.Name, i, f.Type
			out.Args = append(out.Args, keep)
			continue
		}
		c.visible(e, of, f)
		out.Args = append(out.Args, c.ghost(e.Arms[at].Result, f.Type))
		e.Arms = slices.Delete(e.Arms, at, at+1)
	}
	if len(e.Arms) > 0 {
		core.Fail(e.Arms[0].Pos, "type", "%s has no field %s, or it is given twice%s", r.Type, e.Arms[0].Name, c.nowOf(r.Type, e.Arms[0].Name))
	}
	return out
}

// shifted turns a shift by a known number into the product or the quotient
// that it is. A word moves by fewer places than it has bits, while a number of
// a proof, which has no bound, moves by any.
func (c *checker) shifted(e *core.Expr, word bool) {
	n := e.Args[1]
	if e.Kind != core.Shl && e.Kind != core.Shr || n.Kind != core.Num {
		return
	}
	most := int64(62)
	if e.Type != nil && e.Type.Kind == core.U64 {
		most = 63
	}
	if n.Num.Sign() < 0 {
		core.Fail(n.Pos, "type", "a shift is by 0 bits or more")
	}
	if word && n.Num.Cmp(big.NewInt(most)) > 0 {
		core.Fail(n.Pos, "type", "a shift is by 0 to %d bits", most)
	}
	by := *n
	by.Num = new(big.Int).Lsh(big.NewInt(1), uint(n.Num.Int64()))
	if most == 63 {
		by.Type = e.Type
	}
	e.Args[1] = &by
	e.Kind = map[core.Kind]core.Kind{core.Shl: core.Mul, core.Shr: core.Div}[e.Kind]
}

// numeric gives the type that an operation on numbers works with, which its
// first operand decides: floats, or the type for whole numbers.
func numeric(e *core.Expr, whole *core.Type) *core.Type {
	t := e.Args[0].Type
	switch {
	case t.Kind == core.Float:
		if e.Kind == core.Mod || e.Kind == core.Div && e.Name != "/" {
			core.Fail(e.Pos, "type", "an f64 has no // or %%; write / and f64.floor")
		}
	case !t.IsInt():
		core.Fail(e.Args[0].Pos, "type", "expected a number, found %s", t)
	case e.Name == "/":
		core.Fail(e.Pos, "type", "/ divides f64; write // for whole numbers")
	default:
		return whole
	}
	return t
}
