package verify

import (
	"fmt"
	"math"

	"github.com/saltbo/attest/pkg/core"
	"github.com/saltbo/attest/pkg/kernel"
)

func sortOf(t core.Type) kernel.Sort {
	return map[core.Type]kernel.Sort{core.Int: kernel.Int, core.Bool: kernel.Bool, core.List: kernel.List}[t]
}

// Obligation is one claim that must be proved before a program may be built.
type Obligation struct {
	Fn      string
	Pos     core.Pos
	What    string
	Sequent kernel.Sequent
	Env     kernel.Env
}

type state struct {
	env  map[string]*kernel.Term
	hyps []*kernel.Term
}

func (s *state) fork() *state {
	env := make(map[string]*kernel.Term, len(s.env))
	for k, v := range s.env {
		env[k] = v
	}
	return &state{env, s.hyps[:len(s.hyps):len(s.hyps)]}
}

func (s *state) assume(f ...*kernel.Term) { s.hyps = append(s.hyps, f...) }

type gen struct {
	prog  *core.Program
	env   kernel.Env
	out   []*Obligation
	count int
	bound int
	fn    *core.Fn
	name  string
	entry map[string]*kernel.Term
	rank  *kernel.Term
}

func (g *gen) prove(st *state, pos core.Pos, what string, goal *kernel.Term) {
	g.out = append(g.out, &Obligation{g.name, pos, what, kernel.Sequent{Hyps: st.hyps, Goal: goal}, g.env})
}

func (g *gen) fresh(name string, t core.Type) *kernel.Term {
	g.count++
	return kernel.Var(fmt.Sprintf("%s@%d", name, g.count), sortOf(t))
}

func machineInt(t *kernel.Term) *kernel.Term {
	return kernel.And(kernel.Le(kernel.Num(math.MinInt64), t), kernel.Le(t, kernel.Num(math.MaxInt64)))
}

// maxLen bounds a slice's length: eight-byte elements in a 64-bit address space.
const maxLen = 1 << 60

func typed(v *kernel.Term) []*kernel.Term {
	switch v.Sort {
	case kernel.Int:
		return []*kernel.Term{machineInt(v)}
	case kernel.List:
		return []*kernel.Term{kernel.Le(kernel.Len(v), kernel.Num(maxLen))}
	}
	return nil
}

// term gives an expression its meaning. visit, when set, sees each
// subexpression with the conditions under which it is evaluated.
func (g *gen) term(e *core.Expr, env map[string]*kernel.Term, guard []*kernel.Term, visit func(*core.Expr, []*kernel.Term, []*kernel.Term)) *kernel.Term {
	under := func(a *core.Expr, extra ...*kernel.Term) *kernel.Term {
		return g.term(a, env, append(guard[:len(guard):len(guard)], extra...), visit)
	}
	switch e.Kind {
	case core.And, core.Or, core.Cond:
		c := under(e.Args[0])
		if e.Kind == core.And {
			return kernel.And(c, under(e.Args[1], c))
		}
		if e.Kind == core.Or {
			return kernel.Or(c, under(e.Args[1], kernel.Not(c)))
		}
		a, b := under(e.Args[1], c), under(e.Args[2], kernel.Not(c))
		if e.Type == core.Bool {
			return kernel.Or(kernel.And(c, a), kernel.And(kernel.Not(c), b))
		}
		return kernel.Ite(c, a, b)
	case core.All, core.Any:
		return g.quantified(e, env, guard, visit)
	}
	args := make([]*kernel.Term, len(e.Args))
	for i, a := range e.Args {
		args[i] = under(a)
	}
	var out *kernel.Term
	switch e.Kind {
	case core.Num:
		out = kernel.BigNum(e.Num)
	case core.Truth:
		out = kernel.False()
		if e.Name == "True" {
			out = kernel.True()
		}
	case core.Var:
		out = env[e.Name]
	case core.Old:
		out = env["old "+e.Name]
	case core.Neg:
		out = kernel.Mul(kernel.Num(-1), args[0])
	case core.Not:
		out = kernel.Not(args[0])
	case core.Add:
		out = kernel.Add(args...)
	case core.Sub:
		out = kernel.Sub(args[0], args[1])
	case core.Mul:
		out = kernel.Mul(args[0], args[1])
	case core.Div:
		out = kernel.Div(args[0], args[1])
	case core.Mod:
		out = kernel.Mod(args[0], args[1])
	case core.Lt:
		out = kernel.Lt(args[0], args[1])
	case core.Le:
		out = kernel.Le(args[0], args[1])
	case core.Eq, core.Ne:
		out = kernel.Eq(args[0], args[1])
		if args[0].Sort == kernel.Bool {
			out = kernel.Iff(args[0], args[1])
		}
		if e.Kind == core.Ne {
			out = kernel.Not(out)
		}
	case core.Index:
		out = kernel.At(args[0], args[1])
	case core.Len:
		out = kernel.Len(args[0])
	case core.Set:
		out = kernel.Set(args[0], args[1], args[2])
	case core.Call:
		out = kernel.App(e.Name, sortOf(e.Type), args...)
	}
	if out == nil {
		panic("no meaning for expression at " + e.Pos.String())
	}
	if visit != nil {
		visit(e, guard, append(args, out))
	}
	return out
}

func (g *gen) quantified(e *core.Expr, env map[string]*kernel.Term, guard []*kernel.Term, visit func(*core.Expr, []*kernel.Term, []*kernel.Term)) *kernel.Term {
	g.bound++
	v := kernel.Var(fmt.Sprintf("#%d", g.bound), kernel.Int)
	inner := make(map[string]*kernel.Term, len(env)+1)
	for k, t := range env {
		inner[k] = t
	}
	inner[e.Name] = v
	var domain []*kernel.Term
	switch len(e.Args) {
	case 2:
		l := g.term(e.Args[0], env, guard, visit)
		inner[e.Name] = kernel.At(l, v)
		domain = []*kernel.Term{kernel.Le(kernel.Num(0), v), kernel.Lt(v, kernel.Len(l))}
	case 3:
		lo, hi := g.term(e.Args[0], env, guard, visit), g.term(e.Args[1], env, guard, visit)
		domain = []*kernel.Term{kernel.Le(lo, v), kernel.Lt(v, hi)}
	}
	var out []*kernel.Term
	for _, d := range domain {
		out = append(out, kernel.Not(d))
	}
	body := g.term(e.Args[len(e.Args)-1], inner, append(guard[:len(guard):len(guard)], domain...), visit)
	if e.Kind == core.All {
		return kernel.Forall(v, kernel.Or(append(out, body)...))
	}
	return kernel.Not(kernel.Forall(v, kernel.Or(append(out, kernel.Not(body))...)))
}

func (g *gen) meaning(e *core.Expr, env map[string]*kernel.Term) *kernel.Term {
	return g.term(e, env, nil, nil)
}
