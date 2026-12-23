package kernel

import (
	"errors"
	"fmt"
	"math/big"
)

type Def struct {
	Name   string
	Params []*Term
	Sort   Sort
	Body   *Term
}

type Env map[string]*Def

type Rule uint8

const (
	Linear Rule = iota
	Contradiction
	Conj
	Split
	Inst
	Skolem
	Unfold
	IteCases
	LenNonNegative
	SetRead
	SetLen
	DivMod
	Congruence
)

type Coef struct {
	Hyp int
	By  *big.Rat
}

type Step struct {
	Rule    Rule
	Hyp     int
	Other   int
	Term    *Term
	Partner *Term
	Coefs   []Coef
	Out     int
	Next    []*Step
}

type Sequent struct {
	Hyps []*Term
	Goal *Term
}

func (s Sequent) Assumptions() []*Term {
	return append(append([]*Term{}, s.Hyps...), Not(s.Goal))
}

func Check(env Env, s Sequent, proof *Step) error {
	scope := map[int]*Term{}
	for i, h := range s.Assumptions() {
		if err := wellFormed(h); err != nil {
			return err
		}
		if !h.Closed() {
			return fmt.Errorf("assumption %d is not closed", i)
		}
		scope[i] = h
	}
	return check(env, scope, proof)
}

func check(env Env, scope map[int]*Term, s *Step) error {
	if s == nil {
		return errors.New("proof is incomplete")
	}
	branches, err := Apply(env, scope, s)
	if err != nil {
		return err
	}
	if len(branches) != len(s.Next) {
		return fmt.Errorf("rule %d needs %d branches, proof has %d", s.Rule, len(branches), len(s.Next))
	}
	id := s.Out
	for i, facts := range branches {
		first := id
		for _, f := range facts {
			if _, used := scope[id]; used {
				return fmt.Errorf("fact %d is already in scope", id)
			}
			scope[id] = f
			id++
		}
		err := check(env, scope, s.Next[i])
		for k := first; k < id; k++ {
			delete(scope, k)
		}
		if err != nil {
			return err
		}
	}
	return nil
}

func Apply(env Env, scope map[int]*Term, s *Step) ([][]*Term, error) {
	for _, t := range []*Term{s.Term, s.Partner} {
		if t == nil {
			continue
		}
		if err := wellFormed(t); err != nil {
			return nil, err
		}
		if !t.Closed() {
			return nil, fmt.Errorf("term %s is not closed", t)
		}
	}
	hyp := scope[s.Hyp]
	need := func(ok bool, what string) error {
		if !ok {
			return fmt.Errorf("rule needs %s", what)
		}
		return nil
	}
	one := func(facts ...*Term) ([][]*Term, error) { return [][]*Term{facts}, nil }

	switch s.Rule {
	case Linear:
		return nil, checkLinear(scope, s.Coefs)

	case Contradiction:
		if hyp != nil && hyp.Op == OpFalse {
			return nil, nil
		}
		other := scope[s.Other]
		return nil, need(hyp != nil && other != nil && Not(hyp).Key() == other.Key(), "two opposite facts")

	case Conj:
		if hyp != nil && hyp.Op == OpAnd {
			return one(hyp.Args...)
		}
		if err := need(hyp != nil && hyp.Op == OpNot && hyp.Args[0].Op == OpOr, "a conjunction"); err != nil {
			return nil, err
		}
		return one(negate(hyp.Args[0].Args)...)

	case Split:
		if hyp == nil {
			return nil, errors.New("rule needs a disjunction")
		}
		if hyp.Op == OpOr {
			return singles(hyp.Args), nil
		}
		if hyp.Op == OpNot && hyp.Args[0].Op == OpAnd {
			return singles(negate(hyp.Args[0].Args)), nil
		}
		if hyp.Op == OpNot && hyp.Args[0].Op == OpEq {
			a, b := hyp.Args[0].Args[0], hyp.Args[0].Args[1]
			return singles([]*Term{Lt(a, b), Lt(b, a)}), nil
		}
		return nil, errors.New("rule needs a disjunction")

	case Inst:
		ok := hyp != nil && hyp.Op == OpForall && s.Term != nil && s.Term.Sort == hyp.Args[0].Sort
		if err := need(ok, "a universal fact and a term of its sort"); err != nil {
			return nil, err
		}
		return one(hyp.Args[1].Subst(map[string]*Term{hyp.Args[0].Name: s.Term}))

	case Skolem:
		ok := hyp != nil && hyp.Op == OpNot && hyp.Args[0].Op == OpForall && s.Term != nil && s.Term.Op == OpVar
		if err := need(ok, "a negated universal fact and a variable"); err != nil {
			return nil, err
		}
		all := hyp.Args[0]
		if s.Term.Sort != all.Args[0].Sort {
			return nil, errors.New("witness has the wrong sort")
		}
		for _, f := range scope {
			if f.Free()[s.Term.Name] {
				return nil, fmt.Errorf("witness %s is not fresh", s.Term.Name)
			}
		}
		return one(Not(all.Args[1].Subst(map[string]*Term{all.Args[0].Name: s.Term})))
	}

	t := s.Term
	is := func(op Op) error { return need(t != nil && t.Op == op, "a term of another shape") }
	switch s.Rule {
	case Unfold:
		if err := is(OpApp); err != nil {
			return nil, err
		}
		def := env[t.Name]
		if def == nil || len(def.Params) != len(t.Args) || def.Sort != t.Sort {
			return nil, fmt.Errorf("no definition for %s", t.Name)
		}
		m := map[string]*Term{}
		for i, p := range def.Params {
			if p.Sort != t.Args[i].Sort {
				return nil, fmt.Errorf("argument %d of %s has the wrong sort", i, t.Name)
			}
			m[p.Name] = t.Args[i]
		}
		return one(equal(t, def.Body.Subst(m)))

	case IteCases:
		if err := is(OpIte); err != nil {
			return nil, err
		}
		c := t.Args[0]
		return one(Or(And(c, Eq(t, t.Args[1])), And(Not(c), Eq(t, t.Args[2]))))

	case LenNonNegative:
		if err := is(OpLen); err != nil {
			return nil, err
		}
		return one(Le(Num(0), t))

	case SetLen:
		if err := is(OpSet); err != nil {
			return nil, err
		}
		return one(Eq(Len(t), Len(t.Args[0])))

	case SetRead:
		if err := need(t != nil && t.Op == OpAt && t.Args[0].Op == OpSet, "a read of an updated list"); err != nil {
			return nil, err
		}
		l, i, v := t.Args[0].Args[0], t.Args[0].Args[1], t.Args[0].Args[2]
		j := t.Args[1]
		return one(
			Or(Lt(i, Num(0)), Le(Len(l), i), Not(Eq(i, j)), Eq(t, v)),
			Or(Eq(i, j), Eq(t, At(l, j))),
		)

	case DivMod:
		ok := t != nil && (t.Op == OpDiv || t.Op == OpMod) && t.Args[1].Op == OpNum && t.Args[1].Num.Sign() > 0
		if err := need(ok, "a division by a positive literal"); err != nil {
			return nil, err
		}
		a, b := t.Args[0], t.Args[1]
		q, r := Div(a, b), Mod(a, b)
		return one(Eq(a, Add(Mul(b, q), r)), Le(Num(0), r), Lt(r, b))

	case Congruence:
		u := s.Partner
		ok := t != nil && u != nil && t.Op == u.Op && t.Name == u.Name && t.Sort == u.Sort &&
			len(t.Args) == len(u.Args) && (t.Op == OpApp || t.Op == OpAt)
		if err := need(ok, "two applications of one function"); err != nil {
			return nil, err
		}
		var cases []*Term
		for i := range t.Args {
			if t.Args[i].Key() == u.Args[i].Key() {
				continue
			}
			if t.Args[i].Sort != Int || u.Args[i].Sort != Int {
				return nil, errors.New("arguments that differ must be integers")
			}
			cases = append(cases, Not(Eq(t.Args[i], u.Args[i])))
		}
		return one(Or(append(cases, equal(t, u))...))
	}
	return nil, fmt.Errorf("unknown rule %d", s.Rule)
}

func equal(a, b *Term) *Term {
	if a.Sort == Bool {
		return Iff(a, b)
	}
	return Eq(a, b)
}

func negate(ts []*Term) []*Term {
	out := make([]*Term, len(ts))
	for i, t := range ts {
		out[i] = Not(t)
	}
	return out
}

func singles(ts []*Term) [][]*Term {
	out := make([][]*Term, len(ts))
	for i, t := range ts {
		out[i] = []*Term{t}
	}
	return out
}

type Bound struct {
	Coef  map[int]*big.Int
	Atoms map[int]*Term
	Const *big.Rat
	Exact bool
}

func LinearBound(f *Term) *Bound {
	var p *Poly
	exact := false
	switch {
	case f.Op == OpLe:
		p = Sub(f.Args[1], f.Args[0]).Poly()
	case f.Op == OpNot && f.Args[0].Op == OpLe:
		p = Sub(Sub(f.Args[0].Args[0], f.Args[0].Args[1]), Num(1)).Poly()
	case f.Op == OpEq:
		p, exact = Sub(f.Args[0], f.Args[1]).Poly(), true
	default:
		return nil
	}
	g := new(big.Int)
	for _, c := range p.Coef {
		g.GCD(nil, nil, g, new(big.Int).Abs(c))
	}
	b := &Bound{Coef: map[int]*big.Int{}, Atoms: p.Atoms, Const: new(big.Rat).SetInt(p.Const), Exact: exact}
	if g.Sign() == 0 {
		return b
	}
	for k, c := range p.Coef {
		b.Coef[k] = new(big.Int).Quo(c, g)
	}
	if exact {
		b.Const.SetFrac(p.Const, g)
	} else {
		b.Const.SetInt(new(big.Int).Div(p.Const, g))
	}
	return b
}

func checkLinear(scope map[int]*Term, coefs []Coef) error {
	total := new(big.Rat)
	sum := map[int]*big.Rat{}
	for _, c := range coefs {
		h := scope[c.Hyp]
		if h == nil || c.By == nil {
			return fmt.Errorf("fact %d is not in scope", c.Hyp)
		}
		b := LinearBound(h)
		if b == nil {
			return fmt.Errorf("fact %d is not linear", c.Hyp)
		}
		if !b.Exact && c.By.Sign() < 0 {
			return errors.New("an inequality has a negative factor")
		}
		total.Add(total, new(big.Rat).Mul(b.Const, c.By))
		for k, v := range b.Coef {
			if sum[k] == nil {
				sum[k] = new(big.Rat)
			}
			sum[k].Add(sum[k], new(big.Rat).Mul(new(big.Rat).SetInt(v), c.By))
		}
	}
	for _, v := range sum {
		if v.Sign() != 0 {
			return errors.New("linear combination does not cancel")
		}
	}
	if total.Sign() >= 0 {
		return errors.New("linear combination is not contradictory")
	}
	return nil
}

var shapes = map[Op]struct {
	sort Sort
	args []Sort
}{
	OpMul: {Int, []Sort{Int, Int}}, OpDiv: {Int, []Sort{Int, Int}}, OpMod: {Int, []Sort{Int, Int}},
	OpIte: {Int, []Sort{Bool, Int, Int}}, OpLen: {Int, []Sort{List}}, OpAt: {Int, []Sort{List, Int}},
	OpSet: {List, []Sort{List, Int, Int}}, OpTrue: {Bool, nil}, OpFalse: {Bool, nil},
	OpLe: {Bool, []Sort{Int, Int}}, OpEq: {Bool, []Sort{Int, Int}}, OpNot: {Bool, []Sort{Bool}},
}

func wellFormed(t *Term) error {
	bad := fmt.Errorf("malformed term with operator %d", t.Op)
	for _, a := range t.Args {
		if a == nil {
			return bad
		}
		if err := wellFormed(a); err != nil {
			return err
		}
	}
	every := func(s Sort) bool {
		for _, a := range t.Args {
			if a.Sort != s {
				return false
			}
		}
		return t.Sort == s
	}
	ok := true
	switch t.Op {
	case OpVar:
		ok = t.Name != "" && len(t.Args) == 0
	case OpNum:
		ok = t.Num != nil && t.Sort == Int && len(t.Args) == 0
	case OpAdd:
		ok = every(Int)
	case OpAnd, OpOr:
		ok = every(Bool)
	case OpApp:
		ok = t.Name != ""
	case OpForall:
		ok = len(t.Args) == 2 && t.Args[0].Op == OpVar && IsBound(t.Args[0].Name) && t.Args[1].Sort == Bool && t.Sort == Bool
	default:
		shape, known := shapes[t.Op]
		ok = known && t.Sort == shape.sort && len(t.Args) == len(shape.args)
		if ok {
			for i, s := range shape.args {
				ok = ok && t.Args[i].Sort == s
			}
		}
	}
	if !ok {
		return bad
	}
	return nil
}
