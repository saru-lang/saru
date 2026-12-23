package frontend

import (
	"fmt"
	"math"
	"math/big"

	"github.com/saltbo/attest/pkg/core"
)

var (
	boolean  = &core.Type{Kind: core.Bool}
	integer  = &core.Type{Kind: core.Int}
	machine  = &core.Type{Kind: core.I64}
	octet    = &core.Type{Kind: core.U8}
	nothing  = &core.Type{Kind: core.Unit}
	text     = &core.Type{Kind: core.List, Elem: integer}
	ownBytes = &core.Type{Kind: core.Vec, Elem: octet}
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
}

type checker struct {
	src       *source
	prog      *core.Program
	variants  map[string]variantRef
	specTypes int

	scope  map[string]*binding
	taken  map[string]int
	called []string
	spec   bool
	// proof says that the statements being checked are steps of a proof.
	proof  bool
	fnc    *core.Fn
	result *core.Type

	// live holds the owned variables that currently have a value.
	live     map[string]bool
	declared []string
	done     bool
	top      bool
}

func (c *checker) begin(ps []core.Param, pos core.Pos) {
	c.scope, c.taken, c.called = map[string]*binding{}, map[string]int{}, nil
	c.spec, c.fnc, c.result = false, nil, nil
	c.live, c.declared, c.done, c.top = map[string]bool{}, nil, false, false
	for _, p := range ps {
		if c.scope[p.Name] != nil {
			core.Fail(pos, "duplicate", "parameter %s is declared twice", p.Name)
		}
		c.scope[p.Name] = &binding{id: p.Name, typ: p.Type, mode: p.Mode, mut: p.Mode == core.MutRef, param: true}
		c.taken[p.Name] = 1
	}
}

func (c *checker) measure(es []*core.Expr) {
	for i, e := range es {
		es[i] = c.ghost(e, integer)
	}
}

func (c *checker) implements(f *core.Fn) {
	s := f.Implements
	bad := func(format string, args ...any) { core.Fail(f.Pos, "signature", format, args...) }
	if f.Proof != s.Law {
		bad("a proof fn implements a law, and any other fn a spec")
	}
	if len(f.Requires) > 0 {
		core.Fail(f.Requires[0].Pos, "weakened-spec", "%s implements a spec, so it cannot add a requires clause", f.Name)
	}
	if len(f.Params) != len(s.Params) {
		bad("%s takes %d parameters, its spec takes %d", f.Name, len(f.Params), len(s.Params))
	}
	muts := 0
	out := f.Result
	for i, p := range f.Params {
		if !core.Same(p.Type.Logic(), s.Params[i].Type) {
			bad("parameter %s stands for %s, its spec says %s", p.Name, p.Type.Logic(), s.Params[i].Type)
		}
		if p.Mode == core.MutRef {
			muts++
			if f.Result.Kind == core.Unit {
				out = p.Type
			}
		}
	}
	switch {
	case s.Law:
	case f.Result.Kind != core.Unit && muts > 0:
		bad("%s returns a value, so it cannot also change a parameter its spec does not mention", f.Name)
	case f.Result.Kind == core.Unit && muts != 1:
		bad("%s returns nothing, so it needs exactly one &mut parameter to hold the result", f.Name)
	case !core.Same(out.Logic(), s.Result.Type):
		bad("%s gives %s, its spec says %s", f.Name, out.Logic(), s.Result.Type)
	}
}

func (c *checker) fn(f *core.Fn) {
	c.begin(f.Params, f.Pos)
	c.fnc, c.proof = f, f.Proof
	f.Locals = map[string]core.Param{}
	for i, e := range f.Requires {
		f.Requires[i] = c.ghost(e, boolean)
	}
	c.measure(f.Decreases)
	if f.Result.Kind != core.Unit {
		c.result = f.Result
	}
	for i, e := range f.Ensures {
		f.Ensures[i] = c.ghost(e, boolean)
	}
	c.result = nil
	for _, p := range f.Params {
		if f.Proof {
			continue
		}
		f.Locals[p.Name] = p
		if p.Mode == core.Own && c.prog.Owns(p.Type) {
			c.live[p.Name] = true
			c.declared = append(c.declared, p.Name)
		}
	}
	f.Body = c.block(f.Body)
	if c.done {
		return
	}
	if f.Result.Kind != core.Unit {
		core.Fail(f.Pos, "missing-return", "%s can end without returning a value", f.Name)
	}
	f.Body = append(f.Body, c.release(f.Pos, c.declared)...)
}

func (c *checker) release(pos core.Pos, names []string) []*core.Stmt {
	var drops []string
	for i := len(names) - 1; i >= 0; i-- {
		if c.live[names[i]] {
			drops = append(drops, names[i])
			delete(c.live, names[i])
		}
	}
	if drops == nil {
		return nil
	}
	return []*core.Stmt{{Kind: core.Free, Pos: pos, Drops: drops}}
}

func (c *checker) block(b []*core.Stmt) []*core.Stmt {
	outer, before := c.scope, c.declared
	c.scope = map[string]*binding{}
	for k, v := range outer {
		c.scope[k] = v
	}
	c.declared = nil
	var pos core.Pos
	for _, s := range b {
		if c.done {
			core.Fail(s.Pos, "unreachable", "this statement can never run")
		}
		pos = s.Pos
		c.stmt(s)
	}
	if !c.done {
		b = append(b, c.release(pos, c.declared)...)
	}
	c.scope, c.declared = outer, before
	return b
}

func (c *checker) declare(pos core.Pos, name string, b *binding) {
	if c.scope[name] != nil {
		core.Fail(pos, "duplicate", "%s is already in scope", name)
	}
	b.id = c.unique(name)
	c.scope[name] = b
	if b.ghost || c.fnc == nil || c.proof {
		return
	}
	c.fnc.Locals[b.id] = core.Param{Name: b.id, Type: b.typ, Mode: b.mode}
	if b.mode == core.Own && c.prog.Owns(b.typ) {
		c.live[b.id] = true
		c.declared = append(c.declared, b.id)
	}
}

func (c *checker) unique(name string) string {
	c.taken[name]++
	if c.taken[name] == 1 {
		return name
	}
	return fmt.Sprintf("%s'%d", name, c.taken[name])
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
	start := c.snapshot()
	ends := make([]map[string]bool, len(bodies))
	for i := range bodies {
		c.live, c.done = map[string]bool{}, false
		for n := range start {
			c.live[n] = true
		}
		run(i)
		if !c.done {
			ends[i] = c.live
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

func (c *checker) stmt(s *core.Stmt) {
	if c.proof && (s.Kind == core.While || s.Kind == core.Block || s.Kind == core.Assign || !s.Ghost && (s.Kind == core.Let || s.Kind == core.Do)) {
		core.Fail(s.Pos, "ghost", "a proof fn holds only ghost let, proof calls, assert, if, match and return")
	}
	switch s.Kind {
	case core.Let:
		if s.Ghost {
			s.Expr = c.ghost(s.Expr, nil)
			s.Type = s.Expr.Type
			c.declare(s.Pos, s.Name, &binding{typ: s.Type, ghost: true})
		} else {
			c.known(s.Pos, s.Type, true)
			s.Expr = c.outermost(s.Expr, s.Type)
			c.declare(s.Pos, s.Name, &binding{typ: s.Type, mut: s.Mut})
		}
		s.Name = c.scope[s.Name].id
	case core.Assign:
		c.assign(s)
	case core.Do:
		if s.Ghost {
			c.proofCall(s)
			return
		}
		s.Expr = c.outermost(s.Expr, nil)
		if s.Expr.Type.Kind != core.Unit {
			core.Fail(s.Pos, "unused-result", "the result is not used")
		}
	case core.Assert:
		name := s.Expr.Name
		s.Expr = c.ghost(s.Expr, boolean)
		if s.Then != nil {
			c.steps(s, name)
		}
	case core.Block:
		s.Then = c.block(s.Then)
	case core.If:
		s.Expr = c.condition(s.Expr)
		c.branches(s.Pos, []*[]*core.Stmt{&s.Then, &s.Else}, func(i int) {
			if i == 0 {
				s.Then = c.block(s.Then)
			} else {
				s.Else = c.block(s.Else)
			}
		})
	case core.While:
		c.while(s)
	case core.Match:
		c.match(s)
	case core.Return:
		if c.proof && !c.fnc.Proof {
			core.Fail(s.Pos, "ghost", "the steps of an assert cannot return")
		}
		if (s.Expr == nil) != (c.fnc.Result.Kind == core.Unit) {
			core.Fail(s.Pos, "type", "this function returns %s", c.fnc.Result)
		}
		if s.Expr != nil {
			s.Expr = c.outermost(s.Expr, c.fnc.Result)
		}
		for n := range c.live {
			s.Drops = append(s.Drops, n)
		}
		sortNames(s.Drops)
		c.done = true
	}
}

// steps checks the proof given with an assert. When the assert is about all
// values of a variable, the steps speak of one of them by its name.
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
			run("")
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
	s.Expr = c.value(s.Expr, boolean)
	if len(c.live) != len(start) {
		core.Fail(s.Pos, "moved", "a loop condition cannot move a value")
	}
	for i, e := range s.Invariants {
		s.Invariants[i] = c.ghost(e, boolean)
	}
	if s.Decreases == nil {
		core.Fail(s.Pos, "termination", "a loop needs a decreases clause")
	}
	c.measure(s.Decreases)
	s.Then = c.block(s.Then)
	if !c.done {
		var extra []string
		for n := range c.live {
			if !start[n] {
				extra = append(extra, n)
			}
		}
		sortNames(extra)
		s.Then = append(s.Then, c.release(s.Pos, extra)...)
		for n := range start {
			if !c.live[n] {
				core.Fail(s.Pos, "moved", "%s is moved inside the loop, so the next iteration would not have it", n)
			}
		}
	}
	c.live, c.done = start, s.Expr.Endless()
}

func (c *checker) match(s *core.Stmt) {
	if s.Expr.Kind == core.Call && !c.proof && c.variants[s.Expr.Name].decl == nil {
		c.matchCall(s)
		return
	}
	var t *core.Type
	var root *binding
	if s.Take {
		if c.proof || s.Expr.Kind != core.Var {
			core.Fail(s.Pos, "moved", "match take needs a variable that holds the value")
		}
		s.Expr = c.value(s.Expr, nil)
		t = s.Expr.Type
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
	decl := c.arms(s.Pos, t, s.Arms)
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
		fields := decl.Logic[a.Variant].Fields
		if !c.proof {
			fields = decl.Machine[a.Variant].Fields
		}
		var held []string
		for k, n := range a.Binds {
			owned := s.Take && c.prog.Owns(fields[k].Type)
			if n == "_" && owned {
				n = fmt.Sprintf(".unused%d", k)
			}
			if n == "_" {
				continue
			}
			b := &binding{typ: fields[k].Type, ghost: c.proof, bound: !s.Take}
			if !s.Take && (b.typ.Kind == core.Named || b.typ.Kind == core.Vec) {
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
	f := c.prog.Fn(s.Expr.Name)
	if f == nil || f.Proof {
		core.Fail(s.Expr.Pos, "unknown-name", "there is no fn named %s that runs", s.Expr.Name)
	}
	inner := *s
	inner.Take = true
	inner.Expr = &core.Expr{Kind: core.Var, Pos: s.Expr.Pos, Name: fmt.Sprintf(".match%d.%d", s.Pos.Line, s.Pos.Col)}
	name := &core.Stmt{Kind: core.Let, Pos: s.Pos, Name: inner.Expr.Name, Type: f.Result, Expr: s.Expr}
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

// arms resolves the constructors of a match and requires all of them, once.
func (c *checker) arms(pos core.Pos, t *core.Type, arms []*core.Arm) *core.TypeDecl {
	if t.Kind != core.Named {
		core.Fail(pos, "type", "match takes a value of a declared type, found %s", t)
	}
	decl := c.prog.Type(t.Name)
	seen := map[int]bool{}
	for _, a := range arms {
		v, ok := c.variants[a.Name]
		if !ok || v.decl != decl {
			core.Fail(a.Pos, "type", "%s is not a constructor of %s", a.Name, t)
		}
		if seen[v.at] {
			core.Fail(a.Pos, "duplicate", "%s is matched twice", a.Name)
		}
		seen[v.at] = true
		a.Variant = v.at
		if n := len(decl.Logic[v.at].Fields); len(a.Binds) != n {
			core.Fail(a.Pos, "type", "%s has %d fields, the pattern names %d", a.Name, n, len(a.Binds))
		}
	}
	for i, v := range decl.Logic {
		if !seen[i] {
			core.Fail(pos, "missing-case", "the match does not cover %s", v.Name)
		}
	}
	return decl
}

func (c *checker) assign(s *core.Stmt) {
	if s.Place.Kind == core.Var {
		b := c.lookup(s.Place)
		c.writable(s.Place, b)
		s.Place.Name, s.Place.Type = b.id, b.typ
		if b.typ.Kind == core.Slice {
			core.Fail(s.Pos, "reference", "a slice cannot be replaced; assign its elements")
		}
		s.Expr = c.outermost(s.Expr, b.typ)
		if c.prog.Owns(b.typ) {
			s.DropOld = c.live[b.id] || b.mode == core.MutRef
			if b.mode == core.Own {
				c.live[b.id] = true
			}
		}
		return
	}
	s.Place = c.place(s.Place)
	root := core.Root(s.Place)
	c.writable(root, c.byID(root.Name))
	s.Expr = c.outermost(s.Expr, s.Place.Type)
	s.DropOld = c.prog.Owns(s.Place.Type)
	c.alive(s.Place)
}

// alive requires that nothing e reads was moved after e was checked.
func (c *checker) alive(e *core.Expr) {
	if e.Kind == core.Var {
		if b := c.byID(e.Name); b != nil && b.mode == core.Own && c.prog.Owns(b.typ) && !c.live[b.id] {
			core.Fail(e.Pos, "moved", "%s is moved by the same statement", e.Name)
		}
	}
	for _, a := range e.Args {
		c.alive(a)
	}
}

func (c *checker) lookup(e *core.Expr) *binding {
	if e.Name == "result" && c.result != nil {
		return &binding{id: "result", typ: c.result}
	}
	b := c.scope[e.Name]
	if b == nil {
		core.Fail(e.Pos, "unknown-name", "%s is not declared", e.Name)
	}
	return b
}

func (c *checker) writable(e *core.Expr, b *binding) {
	if b.ghost {
		core.Fail(e.Pos, "ghost", "%s exists only in proofs", e.Name)
	}
	if !b.mut {
		core.Fail(e.Pos, "immutable", "%s is not declared mut", e.Name)
	}
	if b.frozen {
		core.Fail(e.Pos, "borrowed", "%s cannot change while a match looks inside it", e.Name)
	}
}

func (c *checker) constant(e *core.Expr) bool {
	if e.Kind != core.Var || c.scope[e.Name] != nil {
		return false
	}
	n := c.src.consts[e.Name]
	if n == nil {
		return false
	}
	if n.Sign() < 0 {
		e.Kind, e.Name = core.Neg, ""
		e.Args = []*core.Expr{{Kind: core.Num, Pos: e.Pos, Num: new(big.Int).Neg(n)}}
	} else {
		e.Kind, e.Name, e.Num = core.Num, "", n
	}
	return true
}

func (c *checker) nullary(e *core.Expr) {
	if e.Kind != core.Var && e.Kind != core.Call || c.scope[e.Name] != nil {
		return
	}
	if v, ok := c.variants[e.Name]; ok {
		e.Kind, e.Variant, e.Type = core.Make, v.at, &core.Type{Kind: core.Named, Name: v.decl.Name}
	}
}

func fits(e *core.Expr) {
	if e.Num.Cmp(big.NewInt(math.MaxInt64)) > 0 {
		core.Fail(e.Pos, "overflow", "%s does not fit in i64", e.Num)
	}
}
