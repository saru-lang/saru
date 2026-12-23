package verify

import (
	"fmt"

	"github.com/saltbo/attest/pkg/core"
	"github.com/saltbo/attest/pkg/kernel"
)

// Obligations lists everything that must hold for the program to be correct.
func Obligations(prog *core.Program) []*Obligation {
	g := &gen{prog: prog, env: kernel.Env{}}
	for _, d := range prog.Defs {
		g.def(d)
	}
	for _, f := range prog.Fns {
		g.function(f)
	}
	return g.out
}

func (g *gen) def(d *core.Def) {
	g.name, g.count = d.Name, 0
	params := map[string]*kernel.Term{}
	def := &kernel.Def{Name: d.Name, Sort: sortOf(d.Result)}
	for _, p := range d.Params {
		v := kernel.Var(p.Name, sortOf(p.Type))
		params[p.Name] = v
		def.Params = append(def.Params, v)
	}
	earlier := kernel.Env{}
	for n, x := range g.env {
		earlier[n] = x
	}
	g.env = earlier
	var rank *kernel.Term
	if d.Decreases != nil {
		rank = g.meaning(d.Decreases, params)
	}
	def.Body = g.term(d.Body, params, nil, func(e *core.Expr, guard, terms []*kernel.Term) {
		if e.Kind != core.Call || e.Name != d.Name {
			return
		}
		at := map[string]*kernel.Term{}
		for i, p := range d.Params {
			at[p.Name] = terms[i]
		}
		st := &state{}
		names := map[string]*kernel.Term{}
		for _, f := range append(guard, terms...) {
			for n := range f.Free() {
				if kernel.IsBound(n) {
					names[n] = g.fresh("any", core.Int)
				}
			}
		}
		for _, f := range guard {
			st.assume(f.Subst(names))
		}
		next := g.meaning(d.Decreases, at).Subst(names)
		g.prove(st, e.Pos, "the recursion of "+d.Name+" ends", kernel.And(kernel.Le(kernel.Num(0), rank), kernel.Lt(next, rank)))
	})
	full := kernel.Env{}
	for n, x := range earlier {
		full[n] = x
	}
	full[d.Name] = def
	g.env = full
}

type contract struct {
	pos  core.Pos
	what string
	f    *kernel.Term
}

// before is the environment of the caller-visible inputs, after adds the
// outputs. Both are keyed by the names the contract's author used.
func (g *gen) requires(f *core.Fn, in map[string]*kernel.Term) []contract {
	var out []contract
	es, env := f.Requires, in
	if f.Implements != nil {
		es, env = f.Implements.Requires, g.specInputs(f, in)
	}
	for _, e := range es {
		out = append(out, contract{e.Pos, "the precondition of " + f.Name, g.meaning(e, env)})
	}
	return out
}

func (g *gen) specInputs(f *core.Fn, in map[string]*kernel.Term) map[string]*kernel.Term {
	env := map[string]*kernel.Term{}
	for i, p := range f.Implements.Params {
		env[p.Name] = in[f.Params[i].Name]
	}
	return env
}

func (g *gen) ensures(f *core.Fn, in, final map[string]*kernel.Term, result *kernel.Term) []contract {
	env := map[string]*kernel.Term{"result": result}
	for n, t := range final {
		env[n] = t
	}
	for n, t := range in {
		env["old "+n] = t
	}
	var out []contract
	for _, e := range f.Ensures {
		out = append(out, contract{e.Pos, "a promise of " + f.Name, g.meaning(e, env)})
	}
	s := f.Implements
	if s == nil {
		return out
	}
	env = g.specInputs(f, in)
	if result == nil {
		result = final[f.Output()]
	}
	if s.Returns != nil {
		want := g.meaning(s.Returns, env)
		what := "the result equals spec " + s.Name
		switch s.Result.Type {
		case core.Int:
			out = append(out, contract{s.Returns.Pos, what, kernel.Eq(result, want)})
		case core.Bool:
			out = append(out, contract{s.Returns.Pos, what, kernel.Iff(result, want)})
		case core.List:
			g.bound++
			v := kernel.Var(fmt.Sprintf("#%d", g.bound), kernel.Int)
			out = append(out,
				contract{s.Returns.Pos, what, kernel.Eq(kernel.Len(result), kernel.Len(want))},
				contract{s.Returns.Pos, what, kernel.Forall(v, kernel.Eq(kernel.At(result, v), kernel.At(want, v)))})
		}
	}
	env[s.Result.Name] = result
	for _, e := range s.Checks {
		out = append(out, contract{e.Pos, "a check of spec " + s.Name, g.meaning(e, env)})
	}
	return out
}

func (g *gen) function(f *core.Fn) {
	g.fn, g.name, g.count, g.rank = f, f.Name, 0, nil
	st := &state{env: map[string]*kernel.Term{}}
	in := map[string]*kernel.Term{}
	for _, p := range f.Params {
		v := kernel.Var(p.Name, sortOf(p.Type))
		in[p.Name], st.env[p.Name], st.env["old "+p.Name] = v, v, v
		if !f.Proof {
			st.assume(typed(v)...)
		}
	}
	g.entry = in
	for _, c := range g.requires(f, in) {
		st.assume(c.f)
	}
	if f.Decreases != nil {
		g.rank = g.meaning(f.Decreases, st.env)
	}
	g.block(f.Body, st, func(st *state) { g.finish(st, f.Pos, nil) })
}

func (g *gen) finish(st *state, pos core.Pos, result *kernel.Term) {
	final := map[string]*kernel.Term{}
	for n := range g.entry {
		final[n] = st.env[n]
	}
	for _, c := range g.ensures(g.fn, g.entry, final, result) {
		g.prove(st, pos, fmt.Sprintf("%s (%s)", c.what, c.pos), c.f)
		st.assume(c.f)
	}
}

func (g *gen) run(st *state, e *core.Expr) *kernel.Term {
	if g.fn.Proof {
		return g.meaning(e, st.env)
	}
	return g.term(e, st.env, nil, func(e *core.Expr, guard, terms []*kernel.Term) {
		claim := func(what string, goal *kernel.Term) {
			local := st.fork()
			local.assume(guard...)
			g.prove(local, e.Pos, what, goal)
		}
		out := terms[len(terms)-1]
		switch e.Kind {
		case core.Add, core.Sub, core.Mul, core.Neg:
			claim("arithmetic stays within i64", machineInt(out))
		case core.Div, core.Mod:
			claim("the dividend is not negative", kernel.Le(kernel.Num(0), terms[0]))
		case core.Index:
			claim("the index is in range", inRange(terms[0], terms[1]))
			st.assume(machineInt(out))
		}
	})
}

func inRange(list, i *kernel.Term) *kernel.Term {
	return kernel.And(kernel.Le(kernel.Num(0), i), kernel.Lt(i, kernel.Len(list)))
}

func (g *gen) block(b []*core.Stmt, st *state, then func(*state)) {
	if len(b) == 0 {
		then(st)
		return
	}
	s := b[0]
	rest := func(st *state) { g.block(b[1:], st, then) }
	switch s.Kind {
	case core.Let, core.Assign:
		if s.Ghost {
			st.env[s.Name] = g.meaning(s.Expr, st.env)
		} else {
			st.env[s.Name] = g.run(st, s.Expr)
		}
		rest(st)
	case core.Store:
		i, v := g.run(st, s.Index), g.run(st, s.Expr)
		g.prove(st, s.Pos, "the index is in range", inRange(st.env[s.Name], i))
		st.env[s.Name] = kernel.Set(st.env[s.Name], i, v)
		rest(st)
	case core.Assert:
		f := g.meaning(s.Expr, st.env)
		g.prove(st, s.Pos, "the assertion holds", f)
		st.assume(f)
		rest(st)
	case core.If:
		c := g.run(st, s.Expr)
		yes, no := st.fork(), st.fork()
		yes.assume(c)
		no.assume(kernel.Not(c))
		g.block(s.Then, yes, rest)
		g.block(s.Else, no, rest)
	case core.Return:
		var r *kernel.Term
		if s.Expr != nil {
			r = g.run(st, s.Expr)
		}
		g.finish(st, s.Pos, r)
	case core.CallStmt:
		g.call(s, st)
		rest(st)
	case core.While:
		g.loop(s, st, rest)
	}
}

func (g *gen) loop(s *core.Stmt, st *state, rest func(*state)) {
	hold := func(st *state, when string) {
		for _, e := range s.Invariants {
			f := g.meaning(e, st.env)
			g.prove(st, e.Pos, "the invariant holds "+when, f)
			st.assume(f)
		}
	}
	hold(st.fork(), "before the loop")
	changed := map[string]bool{}
	assigned(s.Then, changed)
	at := st.fork()
	for _, n := range sortedNames(changed) {
		old, ok := at.env[n]
		if !ok {
			continue
		}
		g.count++
		v := kernel.Var(fmt.Sprintf("%s@%d", n, g.count), old.Sort)
		at.env[n] = v
		at.assume(typed(v)...)
		if v.Sort == kernel.List {
			at.assume(kernel.Eq(kernel.Len(v), kernel.Len(old)))
		}
	}
	for _, e := range s.Invariants {
		at.assume(g.meaning(e, at.env))
	}
	c := g.run(at, s.Expr)
	body, after := at.fork(), at.fork()
	body.assume(c)
	after.assume(kernel.Not(c))
	rank := g.meaning(s.Decreases, body.env)
	g.prove(body, s.Decreases.Pos, "the loop's measure is not negative", kernel.Le(kernel.Num(0), rank))
	g.block(s.Then, body, func(st *state) {
		hold(st, "after an iteration")
		g.prove(st, s.Decreases.Pos, "the loop's measure decreases", kernel.Lt(g.meaning(s.Decreases, st.env), rank))
	})
	rest(after)
}

func (g *gen) call(s *core.Stmt, st *state) {
	f := g.prog.Fn(s.Callee)
	in, final := map[string]*kernel.Term{}, map[string]*kernel.Term{}
	for i, a := range s.Args {
		p := f.Params[i]
		if s.Ghost {
			in[p.Name] = g.meaning(a, st.env)
		} else {
			in[p.Name] = g.run(st, a)
		}
		final[p.Name] = in[p.Name]
		if p.Mut {
			v := g.fresh(a.Name, core.List)
			final[p.Name] = v
		}
	}
	for _, c := range g.requires(f, in) {
		g.prove(st, s.Pos, fmt.Sprintf("%s (%s)", c.what, c.pos), c.f)
		st.assume(c.f)
	}
	if f == g.fn {
		next := g.meaning(f.Decreases, in)
		g.prove(st, s.Pos, "the recursion of "+f.Name+" ends", kernel.And(kernel.Le(kernel.Num(0), g.rank), kernel.Lt(next, g.rank)))
	}
	for i, p := range f.Params {
		if p.Mut {
			v := final[p.Name]
			st.assume(typed(v)...)
			st.assume(kernel.Eq(kernel.Len(v), kernel.Len(in[p.Name])))
			st.env[s.Args[i].Name] = v
		}
	}
	var result *kernel.Term
	if f.Result != core.None {
		result = g.fresh(s.Name, f.Result)
		st.assume(typed(result)...)
		st.env[s.Name] = result
	}
	for _, c := range g.ensures(f, in, final, result) {
		st.assume(c.f)
	}
}

func assigned(b []*core.Stmt, out map[string]bool) {
	for _, s := range b {
		switch s.Kind {
		case core.Assign, core.Store:
			out[s.Name] = true
		case core.CallStmt:
			if s.Name != "" && !s.Declares {
				out[s.Name] = true
			}
			if !s.Ghost {
				for _, a := range s.Args {
					if a.Type == core.List {
						out[a.Name] = true
					}
				}
			}
		}
		assigned(s.Then, out)
		assigned(s.Else, out)
	}
}
