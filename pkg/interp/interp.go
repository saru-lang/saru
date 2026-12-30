// Package interp runs specifications and implementations directly. It is the
// reference the backend is compared with, and it finds counterexamples.
package interp

import (
	"errors"
	"fmt"
	"hash/fnv"
	"math/big"
	"runtime"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// fault ends a run that goes wrong, with the read outside of a list if that is why.
type fault struct {
	msg    string
	read   *core.Expr
	index  *Value
	length int
	// under is the call that led there from what is looked at.
	under *core.Expr
}

var errBudget = errors.New("step budget exhausted")

// unknown stops a run that needs what only a program that runs has, or a proof.
type unknown struct {
	what string
	at   core.Pos
}

func (u unknown) Error() string { return u.what + " at " + u.at.String() }

func unknowable(e *core.Expr, format string, args ...any) {
	panic(unknown{fmt.Sprintf(format, args...), e.Pos})
}

// Budget is how many steps a run may take.
var Budget = 200000

const maxDepth = 2000

// purse is how many steps some runs may take together, or nil if nobody counts them.
type purse struct {
	left int
	free *answers // what functions may answer, or nil if they give what their code does
	asks bool     // whether a run ends where the function calls another one that requires more
}

// machine gives one that may take so many steps, which pay takes from the purse.
func (p *purse) machine(prog *core.Program, steps int) *machine {
	m := &machine{prog: prog, steps: steps, given: steps}
	if p != nil {
		m.free, m.asks = p.free, p.asks
	}
	return m
}

func (p *purse) pay(m *machine) {
	if p != nil {
		p.left -= m.given - max(m.steps, 0)
	}
}

type machine struct {
	prog  *core.Program
	steps int
	given int
	depth int
	lead  string // the steps that a Lead goes to
	// constants has those that were worked out, by their names in code and in promises.
	constants map[string]*Value
	free      *answers
	asks      bool
	// under is the call at hand of those in own.
	own   map[*core.Expr]bool
	under *core.Expr
	// strict notes what code could not compute the way that a promise says it, or is nil.
	strict *strict
	fixed  bool // whether the value of a constant is worked out, which is the same in each run
}

type scope map[string]*Value

func (s scope) with(name string, v *Value) scope {
	out := make(scope, len(s)+1)
	for k, x := range s {
		out[k] = x
	}
	out[name] = v
	return out
}

func fail(e core.Pos, format string, args ...any) {
	panic(fault{msg: fmt.Sprintf(format, args...) + " at " + e.String()})
}

func (m *machine) tick() {
	if m.steps--; m.steps < 0 {
		panic(errBudget)
	}
}

func (m *machine) enter() func() {
	if m.depth++; m.depth > maxDepth {
		panic(errBudget)
	}
	return func() { m.depth-- }
}

func guard(err *error) {
	switch r := recover().(type) {
	case nil:
	case fault:
		*err = errors.New(r.msg)
	case unknown:
		*err = r
	case error:
		if r != errBudget {
			panic(r)
		}
		*err = r
	default:
		panic(r)
	}
}

func number(n *big.Int) *Value { return &Value{Kind: core.Int, I: n} }

// pure computes the operations that mean the same in specs and in code.
func pure(e *core.Expr, a []*Value) *Value {
	if e.Kind == core.Real || e.Kind == core.Math || len(a) > 0 && a[0].Kind == core.Float {
		if v := float(e, a); v != nil {
			return v
		}
	}
	if (e.Kind == core.Div || e.Kind == core.Mod) && a[1].I.Sign() <= 0 {
		fail(e.Pos, "division by %s", a[1].I)
	}
	switch e.Kind {
	case core.Num:
		return number(e.Num)
	case core.Truth:
		return BoolValue(e.Name == "True" || e.Name == core.OnLinux && runtime.GOOS == "linux" || e.Name == core.OnX86 && runtime.GOARCH == "amd64")
	case core.Text:
		return TextValue(e.Name)
	case core.Neg:
		return number(new(big.Int).Neg(a[0].I))
	case core.Not:
		return BoolValue(!a[0].B)
	case core.Add:
		return number(new(big.Int).Add(a[0].I, a[1].I))
	case core.Sub:
		return number(new(big.Int).Sub(a[0].I, a[1].I))
	case core.Mul:
		return number(new(big.Int).Mul(a[0].I, a[1].I))
	case core.Div:
		q, _ := new(big.Int).DivMod(a[0].I, a[1].I, new(big.Int))
		return number(q)
	case core.Mod:
		_, r := new(big.Int).DivMod(a[0].I, a[1].I, new(big.Int))
		return number(r)
	case core.BitAnd:
		return number(new(big.Int).And(a[0].I, a[1].I))
	case core.BitOr:
		return number(new(big.Int).Or(a[0].I, a[1].I))
	case core.BitXor:
		return number(new(big.Int).Xor(a[0].I, a[1].I))
	case core.Shl, core.Shr:
		if n := a[1].I; n.Sign() < 0 || n.Cmp(big.NewInt(63)) > 0 {
			fail(e.Pos, "a shift by %s bits", n)
		}
		by := uint(a[1].I.Int64())
		if e.Kind == core.Shl {
			return number(new(big.Int).Lsh(a[0].I, by))
		}
		return number(new(big.Int).Rsh(a[0].I, by))
	case core.Eq:
		return BoolValue(a[0].equal(a[1]))
	case core.Ne:
		return BoolValue(!a[0].equal(a[1]))
	case core.Lt:
		return BoolValue(a[0].I.Cmp(a[1].I) < 0)
	case core.Le:
		return BoolValue(a[0].I.Cmp(a[1].I) <= 0)
	case core.Len:
		return IntValue(int64(len(a[0].Parts)))
	case core.Hash:
		h := fnv.New64a()
		h.Write([]byte(a[0].String()))
		return IntValue(int64(h.Sum64() >> 1))
	case core.Is:
		return BoolValue(a[0].Variant == e.Variant)
	case core.Make:
		return &Value{Kind: core.Named, Name: e.Name, Variant: e.Variant, Parts: a}
	case core.ListOf:
		return &Value{Kind: core.List, Parts: a}
	case core.Field:
		return part(e, a[0])
	}
	panic(fault{msg: "a proof-only expression cannot run at " + e.Pos.String()})
}

// part gives a field of a value, which has it only in one of its cases.
func part(e *core.Expr, v *Value) *Value {
	if v.Variant != e.Variant {
		fail(e.Pos, "%s is read of a value that is another case", e.Name)
	}
	p := v.Parts[e.Index]
	if p.Hidden {
		unknowable(e, "%s is a field that only proofs know", e.Name)
	}
	return p
}

// eval computes a specification expression. Values are shared, never changed.
func (m *machine) eval(e *core.Expr, in scope) *Value {
	m.tick()
	arg := func(i int) *Value { return m.eval(e.Args[i], in) }
	switch e.Kind {
	case core.Var:
		return in[e.Name]
	case core.Old:
		return in["old "+e.Name]
	case core.And:
		return BoolValue(arg(0).B && arg(1).B)
	case core.Or:
		return BoolValue(arg(0).B || arg(1).B)
	case core.Cond:
		if arg(0).B {
			return arg(1)
		}
		return arg(2)
	case core.LetIn:
		return m.eval(e.Args[1], in.with(e.Name, arg(0)))
	case core.Case:
		v := arg(0)
		for _, a := range e.Arms {
			if a.Variant != v.Variant {
				continue
			}
			for i, n := range a.Binds {
				if n != "_" {
					in = in.with(n, v.Parts[i])
				}
			}
			return m.eval(a.Result, in)
		}
	case core.Index:
		l, i := arg(0).Parts, arg(1).I
		if i.Sign() < 0 || i.Cmp(big.NewInt(int64(len(l)))) >= 0 {
			m.outOfRange(e, number(i), len(l))
		}
		return l[i.Int64()]
	case core.Set:
		l, i, v := arg(0).Parts, arg(1).I, arg(2)
		if i.Sign() < 0 || i.Cmp(big.NewInt(int64(len(l)))) >= 0 {
			m.strict.lost(e, "sets place %s of a list of length %d", i, len(l))
			fail(e.Pos, "the spec sets index %s of a list of length %d", i, len(l))
		}
		m.steps -= len(l)
		out := append([]*Value{}, l...)
		out[i.Int64()] = v
		return &Value{Kind: core.List, Parts: out}
	case core.SliceOf:
		l := arg(0).Parts
		clamp := func(n *big.Int) int {
			if n.Sign() < 0 {
				return 0
			}
			if !n.IsInt64() || n.Int64() > int64(len(l)) {
				return len(l)
			}
			return int(n.Int64())
		}
		low, high := arg(1).I, arg(2).I
		if low.Sign() < 0 || low.Cmp(high) > 0 || high.Cmp(big.NewInt(int64(len(l)))) > 0 {
			m.strict.note(e, "goes from %s to %s in a list of length %d", low, high, len(l))
		}
		from, to := clamp(low), clamp(high)
		return &Value{Kind: core.List, Parts: l[from:max(from, to)]}
	case core.Concat:
		a, b := arg(0).Parts, arg(1).Parts
		m.steps -= len(a) + len(b)
		return &Value{Kind: core.List, Parts: append(a[:len(a):len(a)], b...)}
	case core.Holds:
		v := scope{"self": arg(0)}
		for _, x := range m.prog.Type(e.Args[0].Type.Name).Always {
			if !m.eval(x, v).B {
				return BoolValue(false)
			}
		}
		return BoolValue(true)
	case core.Model:
		return m.eval(m.prog.Type(e.Args[0].Type.Name).Model, scope{"self": arg(0)})
	case core.Call:
		defer m.enter()()
		if m.own[e] {
			defer func(was *core.Expr) { m.under = was }(m.under)
			m.under = e
		}
		d := m.prog.Def(e.Name)
		if d.Constant {
			return m.constant("def "+d.Name, func() *Value { return m.eval(d.Body, scope{}) })
		}
		args, at := make([]*Value, len(d.Params)), scope{}
		for i, p := range d.Params {
			if i > 0 && d.Gathers && d.Body != nil && p.Name != fromRound && noRound(d, args) {
				return m.eval(d.Body, at) // so nothing reads the others
			}
			args[i] = arg(i)
			at[p.Name] = args[i]
		}
		m.strict.calls(m, e, d, at)
		body := d.Body
		if body == nil {
			body = d.Sense
		}
		if body == nil && m.free != nil && d.Steady {
			if v := m.promised(d, args); v != nil {
				return v
			}
		}
		if body == nil && m.strict != nil && !d.Steady && len(d.Checks)+len(d.Lemmas) == 0 {
			if v := m.strict.any(d); v != nil {
				return v
			}
		}
		if body == nil {
			unknowable(e, "no code says what %s gives", core.Plain(d.Name))
		}
		if of, ok := strings.CutPrefix(d.Name, m.prog.Bits); ok && operations[of] != 0 {
			k := operations[of]
			return pure(&core.Expr{Kind: k, Pos: e.Pos}, args[:2])
		}
		return m.eval(body, at)
	case core.All, core.Any:
		return BoolValue(m.quantify(e, in))
	}
	args := make([]*Value, len(e.Args))
	for i := range args {
		args[i] = arg(i)
	}
	if (e.Kind == core.Div || e.Kind == core.Mod) && args[1].Kind == core.Int && args[1].I.Sign() <= 0 {
		m.strict.lost(e, "divides by %s", args[1].I)
	}
	v := pure(e, args)
	m.strict.gives(m, e, args, v)
	return v
}

// operations are the defs of std::math::bits that need not be worked out bit by bit.
var operations = map[string]core.Kind{"both": core.BitAnd, "either": core.BitOr, "differ": core.BitXor}

func (m *machine) quantify(e *core.Expr, in scope) bool {
	if len(e.Args) == 1 {
		panic(unknown{"something is said of all numbers", e.Pos}) // which nobody can go through
	}
	stop := e.Kind == core.Any
	holds := func(v *Value) bool { return m.eval(e.Args[len(e.Args)-1], in.with(e.Name, v)).B }
	if len(e.Args) == 2 {
		for _, v := range m.eval(e.Args[0], in).Parts {
			if holds(v) == stop {
				return stop
			}
		}
		return !stop
	}
	hi := m.eval(e.Args[1], in).I
	for n := m.eval(e.Args[0], in).I; n.Cmp(hi) < 0; n = new(big.Int).Add(n, big.NewInt(1)) {
		if holds(number(n)) == stop {
			return stop
		}
	}
	return !stop
}

// Run executes a fn and returns its result, or the final value of its &mut
// parameter when it returns none.
func Run(prog *core.Program, f *core.Fn, args []*Value) (out *Value, err error) {
	out, final, err := run(nil, prog, f, args)
	if err == nil && f.Result.Kind == core.Unit {
		for i, p := range f.Params {
			if p.Mode == core.MutRef {
				out = final[i]
			}
		}
	}
	return out, err
}

// run also returns the values that the parameters end with.
func run(p *purse, prog *core.Program, f *core.Fn, args []*Value) (out *Value, final []*Value, err error) {
	defer guard(&err)
	m := p.machine(prog, Budget)
	defer p.pay(m)
	final = make([]*Value, len(args))
	for i, a := range args {
		final[i] = a.copy()
	}
	return m.call(f, final), final, nil
}

func holds(p *purse, prog *core.Program, es []*core.Expr, at scope) (failed *core.Expr, err error) {
	defer guard(&err)
	m := p.machine(prog, 10*Budget)
	defer p.pay(m)
	for _, e := range es {
		if !m.eval(e, at).B {
			return e, nil
		}
	}
	return nil, nil
}

// modelled gives what a value stands for in specifications.
func modelled(p *purse, prog *core.Program, v *Value, t *core.Type) (out *Value, err error) {
	means := prog.Meaning(t)
	if means == nil {
		return v, nil
	}
	defer guard(&err)
	m := p.machine(prog, Budget)
	defer p.pay(m)
	return m.eval(means, scope{"self": v}), nil
}

// sound says whether a value and its parts meet what always holds of them.
func sound(p *purse, prog *core.Program, v *Value, t *core.Type) (ok bool) {
	var err error
	defer func() { ok = ok && err == nil }()
	defer guard(&err)
	if prog.Partial(t) {
		return false
	}
	switch {
	case t.Kind == core.Coroutine || t.Kind == core.Lent:
		return sound(p, prog, v, t.Elem)
	case t.IsSeq():
		for _, part := range v.Parts {
			if !sound(p, prog, part, t.Elem) {
				return false
			}
		}
	case t.Kind == core.Named && prog.Type(t.Name).Machine != nil:
		d := prog.Type(t.Name)
		for i, f := range d.Machine[v.Variant].Fields {
			if !sound(p, prog, v.Parts[i], f.Type) {
				return false
			}
		}
		m := p.machine(prog, Budget)
		defer p.pay(m)
		for _, x := range d.Always {
			if !m.eval(x, scope{"self": v}).B {
				return false
			}
		}
	}
	return true
}

func bind(ps []core.Param, args []*Value) scope {
	at := scope{}
	for i, p := range ps {
		at[p.Name] = args[i]
	}
	return at
}

// Admits says whether args meet the precondition of s.
func Admits(prog *core.Program, s *core.Spec, args []*Value) (bool, error) {
	return admits(nil, prog, s, args)
}

func admits(p *purse, prog *core.Program, s *core.Spec, args []*Value) (bool, error) {
	failed, err := holds(p, prog, s.Requires, bind(s.Params, args))
	return failed == nil && err == nil, err
}

// Judge returns why out is a wrong answer for args, or "" when it is right.
func Judge(prog *core.Program, s *core.Spec, args []*Value, out *Value) (why string, err error) {
	return judge(nil, prog, s, args, out)
}

func judge(p *purse, prog *core.Program, s *core.Spec, args []*Value, out *Value) (why string, err error) {
	at := bind(s.Params, args)
	if s.Returns != nil {
		defer guard(&err)
		m := p.machine(prog, 10*Budget)
		defer p.pay(m)
		if want := m.eval(s.Returns, at); !want.equal(out) {
			return "the spec says " + want.String(), nil
		}
		return "", nil
	}
	at[s.Result.Name] = out
	return complaint(holds(p, prog, s.Checks, at))
}

func complaint(failed *core.Expr, err error) (string, error) {
	if failed == nil {
		return "", err
	}
	return "the check at " + failed.Pos.String() + " fails", err
}

// fromRound is the parameter with the first round of a sum or a list over a range, see gatherer.
const fromRound = "from'0"

// noRound says that a sum or a list goes through nothing. args has how far it goes and, if it
// does not begin with 0, from where.
func noRound(d *core.Def, args []*Value) bool {
	from := new(big.Int)
	if d.Params[1].Name == fromRound {
		from = args[1].I
	}
	return args[0].Kind == core.Int && args[0].I.Cmp(from) <= 0
}
