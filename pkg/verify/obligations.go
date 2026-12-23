package verify

import (
	"fmt"

	"github.com/saltbo/attest/pkg/core"
	"github.com/saltbo/attest/pkg/kernel"
)

// Obligations lists everything that must hold for the program to be correct.
func Obligations(prog *core.Program) []*Obligation {
	g := &gen{prog: prog, env: &kernel.Env{Defs: map[string]*kernel.Def{}, Data: map[kernel.Sort]*kernel.Data{}}}
	for _, t := range prog.Types {
		d := &kernel.Data{Name: t.Name}
		for _, v := range t.Logic {
			w := kernel.Variant{Name: v.Name}
			for _, f := range v.Fields {
				w.Fields = append(w.Fields, sortOf(f.Type))
			}
			d.Variants = append(d.Variants, w)
		}
		g.env.Data[kernel.Sort(t.Name)] = d
	}
	for i := 0; i < len(prog.Defs); {
		j := i
		for j < len(prog.Defs) && prog.Defs[j].Group == prog.Defs[i].Group {
			j++
		}
		g.defs(prog.Defs[i:j])
		i = j
	}
	for _, f := range prog.Fns {
		g.function(f)
	}
	return g.out
}

// defs handles functions that call each other. That they end is proved before
// any of their definitions may be used.
func (g *gen) defs(ds []*core.Def) {
	full := &kernel.Env{Defs: map[string]*kernel.Def{}, Data: g.env.Data}
	for n, x := range g.env.Defs {
		full.Defs[n] = x
	}
	for _, d := range ds {
		g.name, g.count = d.Name, 0
		params := env{}
		def := &kernel.Def{Name: d.Name, Sort: sortOf(d.Result)}
		for _, p := range d.Params {
			v := kernel.Var(p.Name, sortOf(p.Type))
			params[p.Name] = v
			def.Params = append(def.Params, v)
		}
		rank := g.meanings(d.Decreases, params)
		def.Body = g.term(d.Body, params, nil, func(e *core.Expr, guard, args []*kernel.Term) {
			to := g.prog.Def(e.Name)
			if to.Group != d.Group {
				return
			}
			at := env{}
			for i, p := range to.Params {
				at[p.Name] = args[i]
			}
			names := map[string]*kernel.Term{}
			for _, f := range append(guard[:len(guard):len(guard)], args...) {
				for n := range f.Free() {
					if kernel.IsBound(n) && names[n] == nil {
						names[n] = g.fresh("any", kernel.Int)
					}
				}
			}
			st := &state{}
			for _, f := range guard {
				st.assume(f.Subst(names))
			}
			next := g.meanings(to.Decreases, at)
			for i := range next {
				next[i] = next[i].Subst(names)
			}
			g.prove(st, e.Pos, "the recursion of "+d.Name+" ends", smaller(next, rank))
		})
		full.Defs[d.Name] = def
	}
	g.env = full
}

type contract struct {
	pos  core.Pos
	what string
	f    *kernel.Term
}

func (g *gen) requires(f *core.Fn, in env) []contract {
	var out []contract
	es, at := f.Requires, in
	if f.Implements != nil {
		es, at = f.Implements.Requires, g.specInputs(f, in)
	}
	for _, e := range es {
		out = append(out, contract{e.Pos, "the precondition of " + f.Name, g.meaning(e, at)})
	}
	return out
}

func (g *gen) specInputs(f *core.Fn, in env) env {
	at := env{}
	for i, p := range f.Implements.Params {
		at[p.Name] = in[f.Params[i].Name]
	}
	return at
}

// ensures states what f promises: in holds its inputs, final the values its
// parameters end with.
func (g *gen) ensures(f *core.Fn, in, final env, result *kernel.Term) []contract {
	at := env{"result": result}
	for n, t := range final {
		at[n] = t
	}
	for n, t := range in {
		at["old "+n] = t
	}
	var out []contract
	for _, e := range f.Ensures {
		out = append(out, contract{e.Pos, "a promise of " + f.Name, g.meaning(e, at)})
	}
	s := f.Implements
	if s == nil {
		return out
	}
	at = g.specInputs(f, in)
	if result == nil {
		result = final[f.Output()]
	}
	if s.Returns != nil {
		out = append(out, contract{s.Returns.Pos, "the result equals spec " + s.Name, same(result, g.meaning(s.Returns, at))})
	}
	at[s.Result.Name] = result
	for _, e := range s.Checks {
		out = append(out, contract{e.Pos, "a check of spec " + s.Name, g.meaning(e, at)})
	}
	return out
}

func (g *gen) function(f *core.Fn) {
	g.fn, g.name, g.count = f, f.Name, 0
	st := &state{env: env{}}
	in := env{}
	for _, p := range f.Params {
		v := kernel.Var(p.Name, sortOf(p.Type))
		in[p.Name], st.env[p.Name], st.env["old "+p.Name] = v, v, v
		st.assume(g.stored(v, p.Type)...)
	}
	g.entry = in
	for _, c := range g.requires(f, in) {
		st.assume(c.f)
	}
	g.rank = g.meanings(f.Decreases, st.env)
	g.block(f.Body, st, func(st *state) { g.finish(st, f.Pos, nil) })
}

func (g *gen) finish(st *state, pos core.Pos, result *kernel.Term) {
	final := env{}
	for n := range g.entry {
		final[n] = st.env[n]
	}
	for _, c := range g.ensures(g.fn, g.entry, final, result) {
		g.prove(st, pos, fmt.Sprintf("%s (%s)", c.what, c.pos), c.f)
		st.assume(c.f)
	}
}

func (g *gen) block(b []*core.Stmt, st *state, then func(*state)) {
	if len(b) == 0 {
		then(st)
		return
	}
	s := b[0]
	rest := func(st *state) { g.block(b[1:], st, then) }
	switch s.Kind {
	case core.Free:
		rest(st)
	case core.Let:
		if s.Ghost {
			st.env[s.Name] = g.meaning(s.Expr, st.env)
		} else {
			st.env[s.Name] = g.run(st, s.Expr)
		}
		rest(st)
	case core.Assign:
		v := g.run(st, s.Expr)
		g.write(st, g.place(st, s.Place), v)
		rest(st)
	case core.Do:
		if s.Ghost {
			g.call(st, s.Expr)
		} else {
			g.run(st, s.Expr)
		}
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
	case core.Match:
		g.match(s, st, rest)
	case core.Return:
		var r *kernel.Term
		if s.Expr != nil {
			r = g.run(st, s.Expr)
		}
		g.finish(st, s.Pos, r)
	case core.While:
		g.loop(s, st, rest)
	}
}

func (g *gen) match(s *core.Stmt, st *state, rest func(*state)) {
	var t *kernel.Term
	if g.fn.Proof {
		t = g.meaning(s.Expr, st.env)
	} else {
		t = g.place(st, s.Expr).term
	}
	for _, a := range s.Arms {
		arm := st.fork()
		arm.assume(hasTag(t, a.Variant))
		arm.env = g.bind(a, t, arm.env)
		if !g.fn.Proof {
			for i, f := range g.prog.Type(s.Expr.Type.Name).Machine[a.Variant].Fields {
				if a.Binds[i] != "_" {
					arm.assume(g.stored(arm.env[a.Binds[i]], f.Type)...)
				}
			}
		}
		g.block(a.Body, arm, rest)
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
		v := g.fresh(n, old.Sort)
		at.env[n] = v
		t := g.fn.Locals[n].Type
		at.assume(g.stored(v, t)...)
		if t.Kind == core.Slice {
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
	rank := g.meanings(s.Decreases, body.env)
	g.block(s.Then, body, func(st *state) {
		hold(st, "after an iteration")
		g.prove(st, s.Decreases[0].Pos, "the loop ends", smaller(g.meanings(s.Decreases, st.env), rank))
	})
	rest(after)
}

func assigned(b []*core.Stmt, out map[string]bool) {
	for _, s := range b {
		if s.Ghost {
			continue
		}
		if s.Kind == core.Assign {
			out[core.Root(s.Place).Name] = true
		}
		if s.Expr != nil {
			for _, a := range s.Expr.Args {
				if a.Kind == core.Borrow && a.Mut {
					out[core.Root(a.Args[0]).Name] = true
				}
			}
		}
		assigned(s.Then, out)
		assigned(s.Else, out)
		for _, a := range s.Arms {
			assigned(a.Body, out)
		}
	}
}
