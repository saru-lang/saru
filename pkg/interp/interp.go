// Package interp runs specifications and implementations directly. It is the
// reference the backend is compared with, and it finds counterexamples.
package interp

import (
	"errors"
	"fmt"
	"math/big"
	"strings"

	"github.com/saltbo/attest/pkg/core"
)

type Value struct {
	Type core.Type
	I    *big.Int
	B    bool
	L    []*big.Int
}

func IntValue(n int64) Value { return Value{Type: core.Int, I: big.NewInt(n)} }

func ListValue(ns ...int64) Value {
	v := Value{Type: core.List}
	for _, n := range ns {
		v.L = append(v.L, big.NewInt(n))
	}
	return v
}

func (v Value) String() string {
	switch v.Type {
	case core.Int:
		return v.I.String()
	case core.Bool:
		if v.B {
			return "True"
		}
		return "False"
	}
	parts := make([]string, len(v.L))
	for i, x := range v.L {
		parts[i] = x.String()
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func (v Value) equal(w Value) bool { return v.Type == w.Type && v.String() == w.String() }

func (v Value) copy() Value {
	v.L = append([]*big.Int{}, v.L...)
	return v
}

type fault struct{ msg string }

var errBudget = errors.New("step budget exhausted")

type machine struct {
	prog  *core.Program
	steps int
	exec  bool
}

type scope map[string]Value

func (m *machine) fail(e core.Pos, format string, args ...any) {
	panic(fault{fmt.Sprintf(format, args...) + " at " + e.String()})
}

func (m *machine) tick() {
	if m.steps--; m.steps < 0 {
		panic(errBudget)
	}
}

func guard(err *error) {
	switch r := recover().(type) {
	case nil:
	case fault:
		*err = errors.New(r.msg)
	case error:
		if r != errBudget {
			panic(r)
		}
		*err = r
	default:
		panic(r)
	}
}

func (m *machine) eval(e *core.Expr, env scope) Value {
	m.tick()
	truth := func(b bool) Value { return Value{Type: core.Bool, B: b} }
	arg := func(i int) Value { return m.eval(e.Args[i], env) }
	number := func(n *big.Int) Value {
		if m.exec && !n.IsInt64() {
			m.fail(e.Pos, "i64 overflow")
		}
		return Value{Type: core.Int, I: n}
	}
	switch e.Kind {
	case core.Num:
		return number(e.Num)
	case core.Truth:
		return truth(e.Name == "True")
	case core.Var:
		return env[e.Name]
	case core.Neg:
		return number(new(big.Int).Neg(arg(0).I))
	case core.Not:
		return truth(!arg(0).B)
	case core.Add:
		return number(new(big.Int).Add(arg(0).I, arg(1).I))
	case core.Sub:
		return number(new(big.Int).Sub(arg(0).I, arg(1).I))
	case core.Mul:
		return number(new(big.Int).Mul(arg(0).I, arg(1).I))
	case core.Div, core.Mod:
		a, b := arg(0).I, arg(1).I
		if m.exec && a.Sign() < 0 {
			m.fail(e.Pos, "negative dividend")
		}
		q, r := new(big.Int).DivMod(a, b, new(big.Int))
		if e.Kind == core.Div {
			return number(q)
		}
		return number(r)
	case core.Eq:
		return truth(arg(0).equal(arg(1)))
	case core.Ne:
		return truth(!arg(0).equal(arg(1)))
	case core.Lt:
		return truth(arg(0).I.Cmp(arg(1).I) < 0)
	case core.Le:
		return truth(arg(0).I.Cmp(arg(1).I) <= 0)
	case core.And:
		return truth(arg(0).B && arg(1).B)
	case core.Or:
		return truth(arg(0).B || arg(1).B)
	case core.Cond:
		if arg(0).B {
			return arg(1)
		}
		return arg(2)
	case core.Index:
		l, i := arg(0).L, arg(1).I
		if i.Sign() < 0 || i.Cmp(big.NewInt(int64(len(l)))) >= 0 {
			if m.exec {
				m.fail(e.Pos, "index %s out of range for length %d", i, len(l))
			}
			return IntValue(0)
		}
		return Value{Type: core.Int, I: l[i.Int64()]}
	case core.Len:
		return IntValue(int64(len(arg(0).L)))
	case core.Call:
		d := m.prog.Def(e.Name)
		in := scope{}
		for i, p := range d.Params {
			in[p.Name] = arg(i)
		}
		return m.eval(d.Body, in)
	case core.All, core.Any:
		return truth(m.quantify(e, env))
	}
	panic(fault{"a proof-only expression cannot run at " + e.Pos.String()})
}

func (m *machine) quantify(e *core.Expr, env scope) bool {
	if len(e.Args) == 1 {
		panic(fault{"an unbounded quantifier cannot run at " + e.Pos.String()})
	}
	inner := scope{}
	for k, v := range env {
		inner[k] = v
	}
	stop := e.Kind == core.Any
	holds := func(n *big.Int) bool {
		inner[e.Name] = Value{Type: core.Int, I: n}
		return m.eval(e.Args[len(e.Args)-1], inner).B
	}
	if len(e.Args) == 2 {
		for _, n := range m.eval(e.Args[0], env).L {
			if holds(n) == stop {
				return stop
			}
		}
		return !stop
	}
	hi := m.eval(e.Args[1], env).I
	for n := m.eval(e.Args[0], env).I; n.Cmp(hi) < 0; n = new(big.Int).Add(n, big.NewInt(1)) {
		if holds(n) == stop {
			return stop
		}
	}
	return !stop
}

func (m *machine) call(f *core.Fn, args []Value) Value {
	env := scope{}
	for i, p := range f.Params {
		env[p.Name] = args[i]
	}
	r, _ := m.block(f.Body, env)
	return r
}

func (m *machine) block(b []*core.Stmt, env scope) (Value, bool) {
	for _, s := range b {
		m.tick()
		if s.Ghost {
			continue
		}
		switch s.Kind {
		case core.Let, core.Assign:
			env[s.Name] = m.eval(s.Expr, env)
		case core.Store:
			l, i, v := env[s.Name].L, m.eval(s.Index, env).I, m.eval(s.Expr, env).I
			if i.Sign() < 0 || i.Cmp(big.NewInt(int64(len(l)))) >= 0 {
				m.fail(s.Pos, "index %s out of range for length %d", i, len(l))
			}
			l[i.Int64()] = v
		case core.If:
			branch := s.Else
			if m.eval(s.Expr, env).B {
				branch = s.Then
			}
			if r, done := m.block(branch, env); done {
				return r, true
			}
		case core.While:
			for m.eval(s.Expr, env).B {
				if r, done := m.block(s.Then, env); done {
					return r, true
				}
			}
		case core.CallStmt:
			var args []Value
			for _, a := range s.Args {
				args = append(args, m.eval(a, env))
			}
			r := m.call(m.prog.Fn(s.Callee), args)
			if s.Name != "" {
				env[s.Name] = r
			}
		case core.Return:
			if s.Expr == nil {
				return Value{}, true
			}
			return m.eval(s.Expr, env), true
		}
	}
	return Value{}, false
}

const budget = 200000

// Run executes a fn and returns its result, or the final value of its &mut
// parameter when it returns none.
func Run(prog *core.Program, f *core.Fn, args []Value) (out Value, err error) {
	defer guard(&err)
	m := &machine{prog: prog, steps: budget, exec: true}
	own := make([]Value, len(args))
	for i, a := range args {
		own[i] = a.copy()
	}
	out = m.call(f, own)
	if f.Result == core.None {
		for i, p := range f.Params {
			if p.Mut {
				out = own[i]
			}
		}
	}
	return out, nil
}

// Admits says whether args meet the precondition of s.
func Admits(prog *core.Program, s *core.Spec, args []Value) (ok bool, err error) {
	defer guard(&err)
	m := &machine{prog: prog, steps: budget}
	for _, e := range s.Requires {
		if !m.eval(e, bind(s, args)).B {
			return false, nil
		}
	}
	return true, nil
}

func bind(s *core.Spec, args []Value) scope {
	env := scope{}
	for i, p := range s.Params {
		env[p.Name] = args[i]
	}
	return env
}

// Judge returns why out is a wrong answer for args, or "" when it is right.
func Judge(prog *core.Program, s *core.Spec, args []Value, out Value) (why string, err error) {
	defer guard(&err)
	m := &machine{prog: prog, steps: budget}
	env := bind(s, args)
	if s.Returns != nil {
		if want := m.eval(s.Returns, env); !want.equal(out) {
			return "the spec says " + want.String(), nil
		}
		return "", nil
	}
	env[s.Result.Name] = out
	for _, e := range s.Checks {
		if !m.eval(e, env).B {
			return "the check at " + e.Pos.String() + " fails", nil
		}
	}
	return "", nil
}
