package kernel

import (
	"errors"
	"fmt"
	"math/big"
	"slices"
	"sync"
	"sync/atomic"
)

type Def struct {
	Name   string
	Params []*Term
	Sort   Sort
	Body   *Term
	// Promise holds for every result, which it names Out. It was proved
	// before the definition was admitted.
	Promise *Term
	Out     *Term
	Lemmas  []*Lemma
	// Shut tells a search that the lemmas say all it needs.
	Shut bool
	// Means tells a search that this says what a value stands for, or each of a list, so that
	// one which is put together there can be taken apart at once.
	Means bool
	// Nameless tells a search that this computes a function without a name, which the first
	// parameter is. Its call says no more than the values put into its text.
	Nameless bool
	// Within is what the parameters have to be for all that is promised to be known. No rule
	// reads it: Promise says so itself, and this is for messages.
	Within []*Term
}

// Lemma holds for all values of its parameters. It was proved before it was
// admitted. Arg and Form tell a search which calls it is about.
type Lemma struct {
	Params []*Term
	Claim  *Term
	Arg    int
	Form   Op
	Tail   bool
	// Tells says that it leaves nothing open, so the call need not be unfolded.
	Tells bool
	// Whole says that it is about every call, whatever the arguments.
	Whole bool
	// Decides tells a search that this is for the steps that are decided by rules, where nothing else
	// follows, and that others find more without it.
	Decides bool
	// List names the def that gives the list, where that is the form.
	List string
}

type Variant struct {
	Name   string
	Fields []Sort
	Names  []string
}

type Data struct {
	Name     string
	Variants []Variant
}

type Env struct {
	Defs map[string]*Def
	Data map[Sort]*Data
	// Opaque lists sorts of which nothing is known but equality.
	Opaque map[Sort]bool
	// Computed is for a search to remember values in. The kernel does not look
	// at it.
	Computed *sync.Map
	// finite tells what there was when all data was last found to have a finite value.
	finite atomic.Pointer[formed]
}

// Bounds gives Within for a call.
func (d *Def) Bounds(call *Term) []*Term {
	out := make([]*Term, len(d.Within))
	for i, f := range d.Within {
		out[i] = d.at(f, call)
	}
	return out
}

// at gives f, which speaks of the parameters of d, for one call of d.
func (d *Def) at(f, call *Term) *Term {
	m := map[string]*Term{}
	for i, p := range d.Params {
		m[p.Name] = call.Args[i]
	}
	if d.Out != nil {
		m[d.Out.Name] = call
	}
	return f.Subst(m)
}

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
	ListRead
	ListLen
	DivMod
	Congruence
	Chain
	ConFacts
	TagRange
	DataDiffer
	ListDiffer
	RankNonNegative
	RankPart
	Product
	Decide
	Promised
	Known
	Regroup
	Sliced
	Adjoin
	Compute
	SliceEnds
	PushesMatch
	Lucas
	Least
)

type Coef struct {
	Hyp int
	By  *big.Rat
}

// Step is one inference. Hyps are the facts it uses, Terms the terms it is
// about. The facts it yields are numbered from Out, across all of Next.
type Step struct {
	Rule  Rule
	Hyps  []int
	Terms []*Term
	Coefs []Coef
	Out   int
	Next  []*Step
}

type Sequent struct {
	Hyps []*Term
	Goal *Term
}

func (s Sequent) Assumptions() []*Term {
	return append(append([]*Term{}, s.Hyps...), Not(s.Goal))
}

// Check accepts a proof only when every step follows from the rules below.
func Check(env *Env, s Sequent, proof *Step) error {
	if err := env.inhabited(); err != nil {
		return err
	}
	scope := map[int]*Term{}
	for i, h := range s.Assumptions() {
		if err := env.wellFormed(h); err != nil {
			return err
		}
		if !h.Closed() {
			return fmt.Errorf("assumption %d is not closed", i)
		}
		scope[i] = h
	}
	return check(env, scope, proof)
}

func check(env *Env, scope map[int]*Term, s *Step) error {
	if s == nil {
		return errors.New("proof is incomplete")
	}
	for _, t := range s.Terms {
		if t == nil {
			return errors.New("a step names no term")
		}
		if err := env.wellFormed(t); err != nil {
			return err
		}
		if !t.Closed() {
			return fmt.Errorf("term %s is not closed", t)
		}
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

func one(facts ...*Term) ([][]*Term, error) { return [][]*Term{facts}, nil }

func refuse(need string) ([][]*Term, error) { return nil, errors.New("rule needs " + need) }

// Apply computes what a step yields: one list of facts per branch. Its terms
// must be closed and well formed.
func Apply(env *Env, scope map[int]*Term, s *Step) ([][]*Term, error) {
	hyp := func(i int) *Term {
		if i < len(s.Hyps) {
			return scope[s.Hyps[i]]
		}
		return nil
	}
	h := hyp(0)
	var t *Term
	if len(s.Terms) > 0 {
		t = s.Terms[0]
	}

	switch s.Rule {
	case Linear:
		return nil, checkLinear(scope, s.Coefs)

	case Contradiction:
		if h != nil && h.Op == OpFalse {
			return nil, nil
		}
		if h != nil && h.Op == OpNot && h.Args[0].Op == OpEq && h.Args[0].Args[0].Key() == h.Args[0].Args[1].Key() {
			return nil, nil
		}
		if o := hyp(1); h != nil && o != nil && Not(h).Key() == o.Key() {
			return nil, nil
		}
		return refuse("two opposite facts")

	case Conj:
		if h != nil && h.Op == OpAnd {
			return one(h.Args...)
		}
		if h != nil && h.Op == OpNot && h.Args[0].Op == OpOr {
			return one(negate(h.Args[0].Args)...)
		}
		return refuse("a conjunction")

	case Split:
		if h != nil {
			if cases := Cases(h); cases != nil {
				return singles(cases), nil
			}
		}
		return refuse("a disjunction")

	case Inst:
		if h == nil || h.Op != OpForall || t == nil || t.Sort != h.Args[0].Sort {
			return refuse("a universal fact and a term of its sort")
		}
		return one(h.Args[1].Subst(map[string]*Term{h.Args[0].Name: t}))

	case Skolem:
		if h == nil || h.Op != OpNot || h.Args[0].Op != OpForall || t == nil || t.Op != OpVar || t.Sort != h.Args[0].Args[0].Sort {
			return refuse("a negated universal fact and a variable of its sort")
		}
		if err := fresh(scope, t); err != nil {
			return nil, err
		}
		all := h.Args[0]
		return one(Not(all.Args[1].Subst(map[string]*Term{all.Args[0].Name: t})))

	case Least:
		return least(scope, s)

	case Chain:
		if len(s.Terms) != 3 || h == nil || hyp(1) == nil ||
			Eq(t, s.Terms[1]).Key() != h.Key() || Eq(s.Terms[1], s.Terms[2]).Key() != hyp(1).Key() {
			return refuse("two equalities that share a term")
		}
		return one(Eq(t, s.Terms[2]))

	case Congruence:
		return congruence(scope, s)

	case Regroup:
		return regroup(s)

	case Compute:
		if t == nil {
			return refuse("a term")
		}
		f, _, err := Value(env, t, MaxSteps)
		if err != nil {
			return nil, err
		}
		return one(f)

	case Adjoin:
		if len(s.Terms) != 2 {
			return refuse("two slices")
		}
		a, b := s.Terms[0], s.Terms[1]
		if a.Op != OpSlice || b.Op != OpSlice || a.Args[0].Key() != b.Args[0].Key() || a.Args[2].Key() != b.Args[1].Key() {
			return refuse("two slices that meet")
		}
		l, from, mid, to := a.Args[0], a.Args[1], a.Args[2], b.Args[2]
		return one(Or(Lt(from, Num(0)), Lt(mid, from), Lt(to, mid), Lt(Len(l), to), Eq(Slice(l, from, to), Concat(a, b))))

	case Product:
		if h == nil || hyp(1) == nil || difference(h) == nil || difference(hyp(1)) == nil {
			return refuse("two inequalities")
		}
		return one(Le(Num(0), Mul(difference(h), difference(hyp(1)))))

	case Decide:
		if len(s.Terms) != 2 || t.Sort != Int || s.Terms[1].Op != OpNum {
			return refuse("an integer term and a number")
		}
		return one(Or(Le(t, s.Terms[1]), Lt(s.Terms[1], t)))

	case Known:
		// The terms are a call of a def, the number of a lemma on that def and
		// what the lemma's parameters stand for.
		if t == nil || t.Op != OpApp || len(s.Terms) < 2 || s.Terms[1].Op != OpNum || !s.Terms[1].Num.IsInt64() {
			return refuse("a call and the number of a lemma")
		}
		def, k, args := env.Defs[t.Name], s.Terms[1].Num.Int64(), s.Terms[2:]
		if def == nil || k < 0 || k >= int64(len(def.Lemmas)) || len(args) != len(def.Lemmas[k].Params) {
			return refuse("a lemma that was proved")
		}
		m := map[string]*Term{}
		for i, p := range def.Lemmas[k].Params {
			if args[i].Sort != p.Sort {
				return refuse("arguments of the lemma's types")
			}
			m[p.Name] = args[i]
		}
		return one(def.Lemmas[k].Claim.Subst(m))

	case DataDiffer:
		if h == nil || h.Op != OpNot || h.Args[0].Op != OpEq || env.Data[h.Args[0].Args[0].Sort] == nil {
			return refuse("two data values that differ")
		}
		a, b := h.Args[0].Args[0], h.Args[0].Args[1]
		out := []*Term{Not(Eq(Tag(a), Tag(b)))}
		for k, v := range env.Data[a.Sort].Variants {
			var differ []*Term
			for i, f := range v.Fields {
				differ = append(differ, Not(equal(Field(a, k, i, f), Field(b, k, i, f))))
			}
			if len(differ) > 0 {
				out = append(out, And(Eq(Tag(a), Num(int64(k))), Or(differ...)))
			}
		}
		return one(Or(out...))

	case Lucas:
		return lucas(env, scope, s)

	case PushesMatch:
		if h == nil || h.Op != OpEq || h.Args[0].Op != OpPush || h.Args[1].Op != OpPush {
			return refuse("two pushes that are equal")
		}
		a, b := h.Args[0], h.Args[1]
		return one(equal(a.Args[1], b.Args[1]), Eq(a.Args[0], b.Args[0]))

	case ListDiffer:
		if h == nil || h.Op != OpNot || h.Args[0].Op != OpEq || h.Args[0].Args[0].Sort.Elem() == "" {
			return refuse("two lists that differ")
		}
		a, b := h.Args[0].Args[0], h.Args[0].Args[1]
		k := Var("#at", Int)
		return one(Or(Not(Eq(Len(a), Len(b))),
			Not(Forall(k, Or(Lt(k, Num(0)), Le(Len(a), k), equal(At(a, k), At(b, k)))))))
	}
	if t == nil {
		return refuse("a term")
	}
	return define(env, s.Rule, t)
}

// fresh says that no fact in scope speaks of the variable w.
func fresh(scope map[int]*Term, w *Term) error {
	for _, f := range scope {
		if f.Free()[w.Name] {
			return fmt.Errorf("witness %s is not fresh", w.Name)
		}
	}
	return nil
}

// least is induction: a claim holds for each number from 0 on, or there is a
// least one of these for which it does not. The terms are the claim about all
// numbers and a variable that stands for the least one.
func least(scope map[int]*Term, s *Step) ([][]*Term, error) {
	if len(s.Terms) != 2 || s.Terms[0].Op != OpForall || s.Terms[0].Args[0].Sort != Int || s.Terms[1].Op != OpVar || s.Terms[1].Sort != Int {
		return refuse("a claim about all numbers and a variable for one")
	}
	all, w := s.Terms[0], s.Terms[1]
	if err := fresh(scope, w); err != nil {
		return nil, err
	}
	if all.Free()[w.Name] {
		return nil, fmt.Errorf("the claim speaks of %s", w.Name)
	}
	k, claim := all.Args[0], all.Args[1]
	return [][]*Term{
		{Forall(k, Or(Lt(k, Num(0)), claim))},
		{Le(Num(0), w), Not(claim.Subst(map[string]*Term{k.Name: w})), Forall(k, Or(Lt(k, Num(0)), Le(w, k), claim))},
	}, nil
}

// Parts lists the pieces a list is joined from, in order: single elements as
// one-element pushes on nothing, and lists that are not joined further.
func Parts(t *Term) []*Term {
	switch t.Op {
	case OpEmpty:
		return nil
	case OpPush:
		return append(Parts(t.Args[0]), Push(Empty(t.Sort), t.Args[1]))
	case OpConcat:
		return append(Parts(t.Args[0]), Parts(t.Args[1])...)
	}
	return []*Term{t}
}

// regroup equates two lists joined from the same pieces in the same order.
func regroup(s *Step) ([][]*Term, error) {
	if len(s.Terms) != 2 || s.Terms[0].Sort != s.Terms[1].Sort || s.Terms[0].Sort.Elem() == "" {
		return refuse("two lists")
	}
	a, b := Parts(s.Terms[0]), Parts(s.Terms[1])
	if len(a) != len(b) {
		return refuse("lists of the same pieces")
	}
	for i := range a {
		if a[i].Key() != b[i].Key() {
			return refuse("lists of the same pieces")
		}
	}
	return one(Eq(s.Terms[0], s.Terms[1]))
}

// Cases lists the alternatives of a disjunctive fact, or nil.
func Cases(h *Term) []*Term {
	if h.Op == OpOr {
		return h.Args
	}
	if h.Op != OpNot {
		return nil
	}
	switch in := h.Args[0]; {
	case in.Op == OpAnd:
		return negate(in.Args)
	case in.Op == OpEq && in.Args[0].Sort == Int:
		return []*Term{Lt(in.Args[0], in.Args[1]), Lt(in.Args[1], in.Args[0])}
	}
	return nil
}

// congruence yields t == u from equal arguments. Hyps[i], when not negative,
// is the fact that argument i is equal; otherwise it becomes an alternative that
// it is not. Two truths are not equal in two ways.
func congruence(scope map[int]*Term, s *Step) ([][]*Term, error) {
	if len(s.Terms) != 2 {
		return refuse("two terms")
	}
	t, u := s.Terms[0], s.Terms[1]
	if t.Op != u.Op || t.Name != u.Name || t.Sort != u.Sort || t.Variant != u.Variant || t.Index != u.Index ||
		len(t.Args) != len(u.Args) || len(s.Hyps) != len(t.Args) || len(t.Args) == 0 || t.Op == OpForall || t.Op == OpVar {
		return refuse("two applications of one function")
	}
	var cases []*Term
	for i := range t.Args {
		x, y := t.Args[i], u.Args[i]
		if x.Key() == y.Key() {
			continue
		}
		if x.Sort != y.Sort {
			return nil, errors.New("arguments that differ must be comparable")
		}
		if x.Sort == Bool {
			cases = append(cases, And(x, Not(y)), And(Not(x), y))
			continue
		}
		if s.Hyps[i] >= 0 {
			if f := scope[s.Hyps[i]]; f == nil || f.Key() != Eq(x, y).Key() {
				return nil, fmt.Errorf("argument %d is not known to be equal", i)
			}
			continue
		}
		cases = append(cases, Not(Eq(x, y)))
	}
	if len(cases) == 0 {
		return one(equal(t, u))
	}
	return one(Or(append(cases, equal(t, u))...))
}

// difference returns the term that an inequality says is not negative.
func difference(f *Term) *Term {
	if f.Op == OpLe {
		return Sub(f.Args[1], f.Args[0])
	}
	if f.Op == OpNot && f.Args[0].Op == OpLe {
		return Sub(Sub(f.Args[0].Args[0], f.Args[0].Args[1]), Num(1))
	}
	return nil
}

func outside(i, list *Term) []*Term { return []*Term{Lt(i, Num(0)), Le(Len(list), i)} }

// define holds the facts that give each built-in operation its meaning.
func define(env *Env, rule Rule, t *Term) ([][]*Term, error) {
	switch {
	case rule == Unfold && t.Op == OpApp:
		def := env.Defs[t.Name]
		if def == nil || def.Body == nil || len(def.Params) != len(t.Args) {
			return nil, fmt.Errorf("no definition for %s", t.Name)
		}
		return one(equal(t, Reduce(def.at(def.Body, t))))

	case rule == Promised && t.Op == OpApp:
		def := env.Defs[t.Name]
		if def == nil || def.Promise == nil || len(def.Params) != len(t.Args) {
			return nil, fmt.Errorf("%s promises nothing", t.Name)
		}
		return one(def.at(def.Promise, t))

	case rule == IteCases && t.Op == OpIte:
		c := t.Args[0]
		return one(Or(And(c, equal(t, t.Args[1])), And(Not(c), equal(t, t.Args[2]))))

	case rule == LenNonNegative && t.Op == OpLen, rule == RankNonNegative && t.Op == OpRank:
		return one(Le(Num(0), t))

	case rule == DivMod && (t.Op == OpDiv || t.Op == OpMod):
		a, b := t.Args[0], t.Args[1]
		q, r := Div(a, b), Mod(a, b)
		if b.Op != OpNum {
			return one(Or(Le(b, Num(0)), And(Eq(a, Add(Mul(b, q), r)), Le(Num(0), r), Lt(r, b),
				Or(Lt(a, Num(0)), And(Le(Num(0), q), Le(q, a))))))
		}
		if b.Num.Sign() <= 0 {
			return refuse("a positive divisor")
		}
		facts := []*Term{Eq(a, Add(Mul(b, q), r)), Le(Num(0), r), Lt(r, b)}
		// Dividing twice is dividing by the product.
		x, by := a, b.Num
		for x.Op == OpDiv && x.Args[1].Op == OpNum && x.Args[1].Num.Sign() > 0 {
			x, by = x.Args[0], new(big.Int).Mul(by, x.Args[1].Num)
		}
		if x != a {
			facts = append(facts, Eq(q, Div(x, BigNum(by))))
		}
		// Multiples of b leave nothing over.
		sum := a.Poly()
		if len(sum.Parts) > 0 && !slices.ContainsFunc(sum.Parts, func(p Part) bool { return new(big.Int).Rem(p.By, b.Num).Sign() != 0 }) {
			facts = append(facts, Eq(r, BigNum(new(big.Int).Mod(sum.Const, b.Num))))
		}
		return one(facts...)

	case rule == ConFacts && t.Op == OpCon:
		facts := []*Term{Eq(Tag(t), Num(int64(t.Variant)))}
		for i, a := range t.Args {
			facts = append(facts, equal(Field(t, t.Variant, i, a.Sort), a))
		}
		return one(facts...)

	case rule == TagRange && t.Op == OpTag:
		return one(Le(Num(0), t), Lt(t, Num(int64(len(env.Data[t.Args[0].Sort].Variants)))))

	case rule == RankPart && t.Op == OpField:
		x := t.Args[0]
		return one(Or(Not(Eq(Tag(x), Num(int64(t.Variant)))), Lt(Rank(t), Rank(x))))

	case rule == RankPart && t.Op == OpAt:
		return one(Or(append(outside(t.Args[1], t.Args[0]), Lt(Rank(t), Rank(t.Args[0])))...))

	case rule == ListLen:
		a := t.Args
		switch t.Op {
		case OpEmpty:
			return one(Eq(Len(t), Num(0)))
		case OpSet:
			return one(Eq(Len(t), Len(a[0])))
		case OpPush:
			return one(Eq(Len(t), Add(Len(a[0]), Num(1))))
		case OpConcat:
			return one(Eq(Len(t), Add(Len(a[0]), Len(a[1]))))
		case OpSlice:
			l, from, to := Len(a[0]), a[1], a[2]
			return one(
				Or(Lt(from, Num(0)), Lt(to, from), Lt(l, to), Eq(Len(t), Sub(to, from))),
				Or(Lt(from, Num(0)), Lt(l, from), Le(to, l), Eq(Len(t), Sub(l, from))),
				Or(Lt(from, to), Eq(Len(t), Num(0))))
		}

	// A part begins and ends within the list, whatever its bounds are.
	case rule == SliceEnds && t.Op == OpSlice:
		l, from, to := t.Args[0], t.Args[1], t.Args[2]
		return one(
			Or(Lt(from, Len(l)), Eq(Len(t), Num(0))),
			Le(Len(t), Len(l)),
			Or(Le(Num(0), from), Eq(t, Slice(l, Num(0), to))))

	case rule == Sliced && t.Op == OpSlice:
		l, from, to := t.Args[0], t.Args[1], t.Args[2]
		is := func(a, b, whole *Term) *Term {
			return Or(Not(Eq(from, a)), Not(Eq(to, b)), Eq(t, whole))
		}
		facts := []*Term{is(Num(0), Len(l), l)}
		switch l.Op {
		case OpPush:
			facts = append(facts, is(Num(0), Len(l.Args[0]), l.Args[0]))
		case OpConcat:
			first := Len(l.Args[0])
			facts = append(facts, is(Num(0), first, l.Args[0]), is(first, Len(l), l.Args[1]))
		case OpSlice:
			a, b := l.Args[1], l.Args[2]
			facts = append(facts, Or(Lt(a, Num(0)), Lt(from, Num(0)), Lt(to, from), Lt(Len(l), to), Lt(Len(l.Args[0]), b),
				Eq(t, Slice(l.Args[0], Add(a, from), Add(a, to)))))
		}
		return one(facts...)

	case rule == ListRead && t.Op == OpAt:
		l, j := t.Args[0], t.Args[1]
		a := l.Args
		switch l.Op {
		case OpSet:
			return one(
				Or(append(outside(a[1], a[0]), Not(Eq(a[1], j)), equal(t, a[2]))...),
				Or(Eq(a[1], j), equal(t, At(a[0], j))))
		case OpPush:
			return one(
				Or(Not(Eq(j, Len(a[0]))), equal(t, a[1])),
				Or(append(outside(j, a[0]), equal(t, At(a[0], j)))...))
		case OpConcat:
			k := Sub(j, Len(a[0]))
			return one(
				Or(append(outside(j, a[0]), equal(t, At(a[0], j)))...),
				Or(append(outside(k, a[1]), equal(t, At(a[1], k)))...))
		case OpSlice:
			return one(Or(Lt(a[1], Num(0)), Lt(j, Num(0)), Le(Len(l), j),
				equal(t, At(a[0], Add(a[1], j)))))
		}
	}
	return refuse("a term of another shape")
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

// Bound is a linear fact: Coef·Atoms + Const is zero when Exact, and is not
// negative otherwise. An equation without whole solutions becomes -1 >= 0.
// Its parts are in an order that is the same in every run.
type Bound struct {
	Parts []Part
	Const *big.Rat
	Exact bool
}

func LinearBound(f *Term) *Bound {
	var p *Poly
	exact := false
	switch {
	case f.Op == OpLe:
		p = less(f.Args[1], f.Args[0])
	case f.Op == OpNot && f.Args[0].Op == OpLe:
		p = less(f.Args[0].Args[0], f.Args[0].Args[1])
		p.Const = new(big.Int).Sub(p.Const, unit)
	case f.Op == OpEq && f.Args[0].Sort == Int:
		p, exact = less(f.Args[0], f.Args[1]), true
	default:
		return nil
	}
	b := &Bound{Parts: p.Parts, Exact: exact}
	if len(p.Parts) == 0 {
		b.Const = new(big.Rat).SetInt(p.Const)
		return b
	}
	g := new(big.Int)
	for _, x := range p.Parts {
		if x.By.IsInt64() && (x.By.Int64() == 1 || x.By.Int64() == -1) {
			g = unit
			break
		}
		g.GCD(nil, nil, g, new(big.Int).Abs(x.By))
	}
	if g.Cmp(unit) == 0 {
		b.Const = new(big.Rat).SetInt(p.Const)
		return b
	}
	b.Parts = slices.Clone(b.Parts)
	for i, x := range b.Parts {
		b.Parts[i].By = new(big.Int).Quo(x.By, g)
	}
	if exact {
		b.Const = new(big.Rat).SetFrac(p.Const, g)
		if !b.Const.IsInt() {
			return &Bound{Const: big.NewRat(-1, 1)}
		}
	} else {
		b.Const = new(big.Rat).SetInt(new(big.Int).Div(p.Const, g))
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
		for _, x := range b.Parts {
			if sum[x.Key] == nil {
				sum[x.Key] = new(big.Rat)
			}
			sum[x.Key].Add(sum[x.Key], new(big.Rat).Mul(new(big.Rat).SetInt(x.By), c.By))
		}
	}
	for _, v := range sum {
		if v.Sign() != 0 {
			return errors.New("linear combination does not cancel")
		}
	}
	if total.Sign() < 0 {
		return nil
	}
	return errors.New("linear combination is not contradictory")
}
