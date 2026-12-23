package frontend

import (
	"math"
	"math/big"
	"sort"
	"strings"

	"github.com/saltbo/attest/pkg/core"
)

// Load parses and type-checks a set of files. Names ending in .spec hold the
// specification language, names ending in .impl the implementation language.
func Load(files map[string]string) (prog *core.Program, diag *core.Diagnostic) {
	defer core.Catch(&diag)
	prog = &core.Program{}
	link := map[*core.Fn]token{}
	var names []string
	for n := range files {
		names = append(names, n)
	}
	sort.Strings(names)
	for _, n := range names {
		p := &parser{toks: lex(n, files[n])}
		if strings.HasSuffix(n, ".spec") {
			p.specFile(prog)
		} else {
			p.implFile(prog, link)
		}
	}
	c := &checker{prog: prog, defs: map[string]*core.Def{}, fns: map[string]*core.Fn{}}
	for _, d := range prog.Defs {
		c.def(d)
	}
	specs := map[string]bool{}
	for _, s := range prog.Specs {
		if specs[s.Name] {
			core.Fail(s.Pos, "duplicate", "spec %s is declared twice", s.Name)
		}
		specs[s.Name] = true
		c.declareSpec(s)
	}
	for _, f := range prog.Fns {
		if n, ok := link[f]; ok {
			f.Implements = prog.Spec(n.text)
			if f.Implements == nil {
				core.Fail(n.pos, "unknown-spec", "there is no spec named %s", n.text)
			}
		}
		c.fn(f)
	}
	return prog, nil
}

type binding struct {
	typ   core.Type
	mut   bool
	ghost bool
	param bool
}

type checker struct {
	prog   *core.Program
	defs   map[string]*core.Def
	fns    map[string]*core.Fn
	scope  map[string]binding
	used   map[string]bool
	exec   bool
	spec   bool
	inFn   *core.Fn
	result core.Type
}

func (c *checker) begin(ps []core.Param, pos core.Pos) {
	c.scope, c.used = map[string]binding{}, map[string]bool{}
	c.exec, c.spec, c.inFn, c.result = false, false, nil, core.None
	for _, p := range ps {
		if c.used[p.Name] {
			core.Fail(pos, "duplicate", "parameter %s is declared twice", p.Name)
		}
		c.used[p.Name] = true
		c.scope[p.Name] = binding{typ: p.Type, mut: p.Mut, param: true}
	}
}

func (c *checker) want(e *core.Expr, t core.Type) {
	if got := c.typeOf(e); got != t {
		core.Fail(e.Pos, "type", "expected %s, found %s", t, got)
	}
}

func (c *checker) def(d *core.Def) {
	if c.defs[d.Name] != nil {
		core.Fail(d.Pos, "duplicate", "def %s is declared twice", d.Name)
	}
	if d.Result == core.List {
		core.Fail(d.Pos, "unsupported", "a def cannot return a list yet")
	}
	c.begin(d.Params, d.Pos)
	c.spec = true
	if d.Decreases != nil {
		c.want(d.Decreases, core.Int)
	}
	c.defs[d.Name] = d
	c.want(d.Body, d.Result)
	if d.Decreases == nil && calls(d.Body, d.Name) {
		core.Fail(d.Pos, "termination", "%s calls itself, so it needs a decreases clause", d.Name)
	}
}

func calls(e *core.Expr, name string) bool {
	if e.Kind == core.Call && e.Name == name {
		return true
	}
	for _, a := range e.Args {
		if calls(a, name) {
			return true
		}
	}
	return false
}

func (c *checker) declareSpec(s *core.Spec) {
	c.begin(s.Params, s.Pos)
	c.spec = true
	for _, e := range s.Requires {
		c.want(e, core.Bool)
	}
	if s.Returns != nil {
		c.want(s.Returns, s.Result.Type)
		return
	}
	c.begin(append(append([]core.Param{}, s.Params...), s.Result), s.Pos)
	c.spec = true
	for _, e := range s.Checks {
		c.want(e, core.Bool)
	}
}

func (c *checker) fn(f *core.Fn) {
	if c.fns[f.Name] != nil {
		core.Fail(f.Pos, "duplicate", "fn %s is declared twice", f.Name)
	}
	c.begin(f.Params, f.Pos)
	c.inFn = f
	muts := 0
	for _, p := range f.Params {
		if p.Mut {
			muts++
		}
	}
	if f.Implements != nil {
		c.implements(f, muts)
	}
	for _, e := range f.Requires {
		c.want(e, core.Bool)
	}
	if f.Decreases != nil {
		c.want(f.Decreases, core.Int)
	}
	c.result = f.Result
	for _, e := range f.Ensures {
		c.want(e, core.Bool)
	}
	c.result = core.None
	c.fns[f.Name] = f
	c.block(f.Body)
	if f.Result != core.None && !returns(f.Body) {
		core.Fail(f.Pos, "missing-return", "%s can end without returning a value", f.Name)
	}
}

func (c *checker) implements(f *core.Fn, muts int) {
	s := f.Implements
	bad := func(format string, args ...any) { core.Fail(f.Pos, "signature", format, args...) }
	if f.Proof {
		bad("a proof fn cannot implement a spec")
	}
	if len(f.Requires) > 0 {
		core.Fail(f.Requires[0].Pos, "weakened-spec", "%s implements a spec, so it cannot add a requires clause", f.Name)
	}
	if len(f.Params) != len(s.Params) {
		bad("%s takes %d parameters, its spec takes %d", f.Name, len(f.Params), len(s.Params))
	}
	for i, p := range f.Params {
		if p.Type != s.Params[i].Type {
			bad("parameter %s is %s, its spec says %s", p.Name, p.Type, s.Params[i].Type)
		}
	}
	switch {
	case f.Result != core.None && (muts > 0 || f.Result != s.Result.Type):
		bad("%s must return %s and change no parameter", f.Name, s.Result.Type)
	case f.Result == core.None && (muts != 1 || s.Result.Type != core.List):
		bad("%s returns nothing, so it needs exactly one &mut parameter to hold the %s result", f.Name, s.Result.Type)
	}
}

func returns(b []*core.Stmt) bool {
	if len(b) == 0 {
		return false
	}
	s := b[len(b)-1]
	return s.Kind == core.Return || s.Kind == core.If && returns(s.Then) && returns(s.Else)
}

func (c *checker) block(b []*core.Stmt) {
	outer := c.scope
	c.scope = map[string]binding{}
	for k, v := range outer {
		c.scope[k] = v
	}
	for _, s := range b {
		c.stmt(s)
	}
	c.scope = outer
}

func (c *checker) declare(s *core.Stmt) {
	if c.used[s.Name] {
		core.Fail(s.Pos, "duplicate", "%s is already declared in this function", s.Name)
	}
	c.used[s.Name] = true
	c.scope[s.Name] = binding{typ: s.Type, mut: s.Mut, ghost: s.Ghost}
}

func (c *checker) execWant(e *core.Expr, t core.Type) {
	c.exec = !c.inFn.Proof
	c.want(e, t)
	c.exec = false
}

func (c *checker) target(s *core.Stmt) core.Type {
	b, ok := c.scope[s.Name]
	if !ok {
		core.Fail(s.Pos, "unknown-name", "%s is not declared", s.Name)
	}
	if !b.mut {
		core.Fail(s.Pos, "immutable", "%s is not declared mut", s.Name)
	}
	return b.typ
}

func (c *checker) stmt(s *core.Stmt) {
	proof := c.inFn.Proof
	if proof && (s.Kind == core.While || s.Kind == core.Assign || s.Kind == core.Store ||
		s.Kind == core.Let && !s.Ghost || s.Kind == core.CallStmt && !s.Ghost) {
		core.Fail(s.Pos, "ghost", "a proof fn holds only ghost let, proof calls, assert, if and return")
	}
	switch s.Kind {
	case core.Let:
		if s.Ghost {
			s.Type = c.typeOf(s.Expr)
		} else {
			if s.Type == core.List {
				core.Fail(s.Pos, "reference", "a reference cannot be stored in a variable yet")
			}
			c.execWant(s.Expr, s.Type)
		}
		c.declare(s)
	case core.Assign:
		if c.target(s) == core.List {
			core.Fail(s.Pos, "reference", "a reference cannot be reassigned")
		}
		c.execWant(s.Expr, c.target(s))
	case core.Store:
		if c.target(s) != core.List {
			core.Fail(s.Pos, "type", "%s is not a slice", s.Name)
		}
		c.execWant(s.Index, core.Int)
		c.execWant(s.Expr, core.Int)
	case core.If:
		c.execWant(s.Expr, core.Bool)
		c.block(s.Then)
		c.block(s.Else)
	case core.While:
		c.execWant(s.Expr, core.Bool)
		for _, e := range s.Invariants {
			c.want(e, core.Bool)
		}
		if s.Decreases == nil {
			core.Fail(s.Pos, "termination", "a loop needs a decreases clause")
		}
		c.want(s.Decreases, core.Int)
		c.block(s.Then)
	case core.CallStmt:
		c.call(s)
	case core.Assert:
		c.want(s.Expr, core.Bool)
	case core.Return:
		want := c.inFn.Result
		if (s.Expr == nil) != (want == core.None) {
			core.Fail(s.Pos, "type", "this function returns %s", want)
		}
		if s.Expr != nil {
			c.execWant(s.Expr, want)
		}
	}
}

func (c *checker) call(s *core.Stmt) {
	f := c.fns[s.Callee]
	if f == nil {
		core.Fail(s.Pos, "unknown-name", "there is no fn named %s above this one", s.Callee)
	}
	if f.Proof != s.Ghost {
		core.Fail(s.Pos, "ghost", "a proof fn is called with proof, and only a proof fn")
	}
	if f == c.inFn && f.Decreases == nil {
		core.Fail(s.Pos, "termination", "%s calls itself, so it needs a decreases clause", f.Name)
	}
	if len(s.Args) != len(f.Params) {
		core.Fail(s.Pos, "type", "%s takes %d arguments, found %d", f.Name, len(f.Params), len(s.Args))
	}
	shared, changed := map[string]bool{}, map[string]bool{}
	for i, a := range s.Args {
		p := f.Params[i]
		name, isMut := strings.CutPrefix(a.Name, "mut ")
		isMut = isMut && a.Kind == core.Var
		if isMut != p.Mut {
			core.Fail(a.Pos, "reference", "argument %s must be written mut exactly when the parameter is &mut", p.Name)
		}
		if isMut {
			a.Name, a.Type = name, core.List
			b, ok := c.scope[name]
			if !ok || !b.mut || b.typ != core.List {
				core.Fail(a.Pos, "immutable", "%s is not a &mut slice", name)
			}
			if changed[name] {
				core.Fail(a.Pos, "aliasing", "%s is passed as &mut twice", name)
			}
			changed[name] = true
			continue
		}
		c.exec = !s.Ghost
		c.want(a, p.Type)
		c.exec = false
		if p.Type == core.List && !s.Ghost {
			shared[a.Name] = true
		}
	}
	for n := range changed {
		if shared[n] {
			core.Fail(s.Pos, "aliasing", "%s is passed both as &mut and shared", n)
		}
	}
	if s.Name == "" {
		if f.Result != core.None {
			core.Fail(s.Pos, "unused-result", "the result of %s is not used", f.Name)
		}
		return
	}
	want := s.Type
	if !s.Declares {
		want = c.target(s)
	}
	if f.Result != want {
		core.Fail(s.Pos, "type", "%s returns %s, expected %s", f.Name, f.Result, want)
	}
	if s.Declares {
		c.declare(s)
	}
}

func (c *checker) typeOf(e *core.Expr) core.Type {
	e.Type = c.infer(e)
	return e.Type
}

func (c *checker) infer(e *core.Expr) core.Type {
	arity := func(n int) {
		if len(e.Args) != n {
			core.Fail(e.Pos, "type", "expected %d arguments, found %d", n, len(e.Args))
		}
	}
	ghostOnly := func(what string) {
		if c.exec {
			core.Fail(e.Pos, "ghost", "%s cannot be used in code that runs", what)
		}
	}
	both := func(t core.Type) {
		c.want(e.Args[0], t)
		c.want(e.Args[1], t)
	}
	switch e.Kind {
	case core.Num:
		if c.exec && e.Num.Cmp(big.NewInt(math.MaxInt64)) > 0 {
			core.Fail(e.Pos, "overflow", "%s does not fit in i64", e.Num)
		}
		return core.Int
	case core.Truth:
		return core.Bool
	case core.Var:
		if e.Name == "result" && c.result != core.None {
			return c.result
		}
		b, ok := c.scope[e.Name]
		if !ok {
			core.Fail(e.Pos, "unknown-name", "%s is not declared", e.Name)
		}
		if b.ghost {
			ghostOnly("ghost variable " + e.Name)
		}
		return b.typ
	case core.Old:
		ghostOnly("old")
		if b := c.scope[e.Name]; !b.param || c.inFn == nil {
			core.Fail(e.Pos, "unknown-name", "old takes a parameter of the function")
		}
		return c.scope[e.Name].typ
	case core.Neg:
		c.want(e.Args[0], core.Int)
		return core.Int
	case core.Not:
		c.want(e.Args[0], core.Bool)
		return core.Bool
	case core.Add, core.Sub, core.Mul:
		both(core.Int)
		return core.Int
	case core.Div, core.Mod:
		both(core.Int)
		if e.Args[1].Kind != core.Num || e.Args[1].Num.Sign() == 0 {
			core.Fail(e.Args[1].Pos, "unsupported", "the divisor must be a positive literal")
		}
		return core.Int
	case core.Lt, core.Le:
		both(core.Int)
		return core.Bool
	case core.Eq, core.Ne:
		t := c.typeOf(e.Args[0])
		if t == core.List {
			core.Fail(e.Pos, "unsupported", "lists are compared element by element")
		}
		c.want(e.Args[1], t)
		return core.Bool
	case core.And, core.Or:
		both(core.Bool)
		return core.Bool
	case core.Cond:
		ghostOnly("a conditional expression")
		c.want(e.Args[0], core.Bool)
		t := c.typeOf(e.Args[1])
		if t == core.List {
			core.Fail(e.Pos, "unsupported", "a conditional cannot choose a list")
		}
		c.want(e.Args[2], t)
		return t
	case core.Index:
		if c.exec && e.Args[0].Kind != core.Var {
			core.Fail(e.Pos, "type", "only a slice variable can be indexed")
		}
		c.want(e.Args[0], core.List)
		c.want(e.Args[1], core.Int)
		return core.Int
	case core.Len:
		arity(1)
		c.want(e.Args[0], core.List)
		return core.Int
	case core.Set:
		ghostOnly("set")
		arity(3)
		c.want(e.Args[0], core.List)
		c.want(e.Args[1], core.Int)
		c.want(e.Args[2], core.Int)
		return core.List
	case core.Call:
		if c.exec {
			core.Fail(e.Pos, "nested-call", "a call stands alone, as in let x: i64 = %s(...)", e.Name)
		}
		d := c.defs[e.Name]
		if d == nil {
			core.Fail(e.Pos, "unknown-name", "there is no def named %s above this one", e.Name)
		}
		arity(len(d.Params))
		for i, p := range d.Params {
			c.want(e.Args[i], p.Type)
		}
		return d.Result
	case core.All, core.Any:
		ghostOnly("a quantifier")
		body := e.Args[len(e.Args)-1]
		switch len(e.Args) {
		case 1:
			if c.spec {
				core.Fail(e.Pos, "not-executable", "a spec quantifies over a range or a list, so it can run")
			}
		case 2:
			c.want(e.Args[0], core.List)
		case 3:
			both(core.Int)
		}
		outer, shadowed := c.scope[e.Name]
		c.scope[e.Name] = binding{typ: core.Int}
		c.want(body, core.Bool)
		if shadowed {
			c.scope[e.Name] = outer
		} else {
			delete(c.scope, e.Name)
		}
		return core.Bool
	}
	panic("unknown expression")
}
