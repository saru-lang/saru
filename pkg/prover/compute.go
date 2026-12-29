package prover

import (
	"fmt"
	"math/big"
	"slices"

	"github.com/saru-lang/saru/pkg/kernel"
)

// longList is how many parts the value of a list may have for it to be
// worth writing out.
const longList = 100

// fewSteps are what most ways spend on one term. A table whose value is known has no
// definition any more, which is what other proofs need of it.
const fewSteps = 1 << 14

// computed is what became of a term: the fact that says its value, or how many
// steps were too few.
type computed struct {
	of    *kernel.Term
	fact  *kernel.Term
	tried int
	took  int
	// large says that a search found it to take too long.
	large bool
}

// stepsPerEffort is how many steps of a computation cost as much as one unit of
// effort.
const stepsPerEffort = 256

// mostForValue is the share of what a search has left that may go into one term.
const mostForValue = 4

// fact gives what the kernel computes a term without variables to be, or nil.
func (s *search) fact(t *kernel.Term) *kernel.Term {
	if len(t.Free()) > 0 {
		return nil
	}
	return s.value(t)
}

// value pays for what it asks for, which is at most a part of what is left. It also
// pays for what another claim has computed, so that a search takes the same course
// in every run.
func (s *search) value(t *kernel.Term) *kernel.Term {
	if v, asked := s.values[t.Key()]; asked {
		if sameText(v.of, t) {
			return v.fact
		}
		return s.buy(t)
	}
	if s.written && s.hasLarge(t) {
		s.values[t.Key()] = computed{of: t, large: true}
		return nil
	}
	budget := s.budget
	f := s.buy(t)
	s.values[t.Key()] = computed{of: t, fact: f, large: f == nil && budget-s.budget >= fewSteps/stepsPerEffort}
	return f
}

// hasLarge says that nobody can compute a term without computing a part of it that is known to take
// too long. The parts of and and or are computed in their order until one decides.
//
// It asks for the values of such parts, which are remembered, so it goes through each part once,
// however many places it stands in.
func (s *search) hasLarge(t *kernel.Term) bool {
	large := func(a *kernel.Term) bool {
		v, asked := s.values[a.Key()]
		return asked && v.large && sameText(v.of, a)
	}
	switch t.Op {
	case kernel.OpNot:
		s.value(t.Args[0])
		return large(t.Args[0])
	case kernel.OpEq, kernel.OpLe, kernel.OpAdd, kernel.OpMul, kernel.OpDiv, kernel.OpMod, kernel.OpLen, kernel.OpAt, kernel.OpTag, kernel.OpField:
		return slices.ContainsFunc(t.Args, large)
	case kernel.OpAnd, kernel.OpOr:
		for _, a := range t.Args {
			if v := s.value(a); v == nil || (v.Key() == a.Key()) != (t.Op == kernel.OpAnd) {
				return large(a)
			}
		}
	}
	return false
}

// sameText says that two terms are written in the same way. Terms that mean the same have one
// key, and yet the kernel may compute one and not the other: x < x has the key of 0 < 0, also
// where x is an element that is not there.
func sameText(a, b *kernel.Term) bool {
	if a == b {
		return true
	}
	a.Settle()
	b.Settle()
	return a.Print() == b.Print()
}

func (s *search) buy(t *kernel.Term) *kernel.Term {
	steps := fewSteps
	if s.patient {
		steps = min(max(s.budget/mostForValue, 1)*stepsPerEffort, kernel.MaxSteps)
	}
	pay := func(c computed) *kernel.Term {
		s.budget -= min(c.took, steps) / stepsPerEffort
		if c.fact == nil && c.took >= steps {
			s.held, s.cut = true, s.cut || !s.patient
		}
		if c.took > steps {
			s.held = true
			s.cut = s.cut || !s.patient
			return nil // another try had more to spend
		}
		return c.fact
	}
	if s.env.Computed != nil {
		if c, ok := s.env.Computed.Load(t.Key()); ok && sameText(c.(computed).of, t) && (c.(computed).fact != nil || c.(computed).tried >= steps) {
			return pay(c.(computed))
		}
	}
	return pay(computes(s.env, t, steps))
}

// computes asks the kernel for the value of a term, and keeps it for all claims.
func computes(env *kernel.Env, t *kernel.Term, steps int) computed {
	f, took, err := kernel.Value(env, t, steps)
	if f != nil {
		f.Settle()
	}
	c := computed{of: t, fact: f, tried: steps, took: took}
	t.Settle() // others may look at it
	if env.Computed != nil && (err == nil || err == kernel.ErrLarge) {
		env.Computed.Store(t.Key(), c)
	}
	return c
}

// compute learns the value of a term that has no variables, so that nothing
// has to be known of its parts. It says no if there is none to learn.
func (s *search) compute(t *kernel.Term, gen int) (done bool, end *result) {
	switch t.Op {
	case kernel.OpNum, kernel.OpAdd, kernel.OpMul, kernel.OpEmpty, kernel.OpPush, kernel.OpCon, kernel.OpVar:
		return false, nil
	}
	f := s.fact(t)
	if f == nil || long(f, t) {
		return false, nil
	}
	s.computed[t.Key()] = true
	s.undo = append(s.undo, func() { delete(s.computed, t.Key()) })
	if r := s.see(t, gen); r != nil {
		return true, r
	}
	return true, s.take(&kernel.Step{Rule: kernel.Compute, Terms: []*kernel.Term{t}}, gen)
}

// settle decides a fact without variables. It says no if the fact has more to
// tell: what a term is equal to, or what holds for all numbers and so for those
// that come up later.
func (s *search) settle(f *kernel.Term, gen int) (done bool, end *result) {
	if len(f.Free()) > 0 {
		return false, nil
	}
	t := f
	if f.Op == kernel.OpNot {
		t = f.Args[0]
	}
	v := s.fact(t)
	if v == nil {
		return false, nil
	}
	if (v.Key() == t.Key()) != (f == t) {
		return true, s.take(&kernel.Step{Rule: kernel.Compute, Terms: []*kernel.Term{t}}, gen)
	}
	return f.Op != kernel.OpEq && f.Op != kernel.OpForall, nil
}

// long says that the value of t is a list too long to look at in passing.
func long(f, t *kernel.Term) bool {
	return t.Sort != kernel.Int && t.Sort != kernel.Bool && larger(f.Args[1], longList)
}

// larger says whether a term has more than so many parts, and looks at no more than that.
func larger(t *kernel.Term, most int) bool {
	var in func(t *kernel.Term) bool
	in = func(t *kernel.Term) bool {
		most--
		return most < 0 || slices.ContainsFunc(t.Args, in)
	}
	return in(t)
}

// amount gives the number that a sum comes to, if its parts are known.
func (s *search) amount(t *kernel.Term) *kernel.Term {
	p := t.Poly()
	sum := new(big.Int).Set(p.Const)
	for _, x := range p.Parts {
		n := s.eq.rootOf(x.Atom)
		if n.Op != kernel.OpNum {
			return nil
		}
		sum.Add(sum, new(big.Int).Mul(x.By, n.Num))
	}
	return kernel.BigNum(sum)
}

// concrete puts what is known to equal the arguments of a call in their place,
// if the value of the call can then be computed. It says whether that is so.
func (s *search) concrete(k known, try maker) (known bool, end *result) {
	t := k.t
	if len(t.Free()) == 0 {
		return false, nil
	}
	args, plan := make([]*kernel.Term, len(t.Args)), plan{map[int]*kernel.Term{}, map[int]*kernel.Term{}}
	for i, a := range t.Args {
		if len(a.Free()) == 0 {
			args[i] = a
			continue
		}
		if args[i] = s.plainly(a); args[i] == nil && a.Sort == kernel.Int {
			args[i] = s.amount(a)
		}
		if args[i] == nil && !(s.goal[t.Key()] && s.canBuild(a, plan)) {
			return false, nil
		}
	}
	for i, a := range t.Args {
		if args[i] != nil {
			continue
		}
		if r := s.build(a, plan, k.gen); r != nil {
			return true, r
		}
		args[i] = s.plainly(a)
	}
	u := &kernel.Term{Op: t.Op, Sort: t.Sort, Name: t.Name, Args: args, Variant: t.Variant, Index: t.Index}
	name := fmt.Sprintf("concrete:%d:%d", t.Key(), u.Key())
	if s.lemmas[name] {
		return true, nil
	}
	if s.fact(u) == nil {
		return false, nil
	}
	if u.Key() == t.Key() {
		return true, try(name, k.gen, &kernel.Step{Rule: kernel.Compute, Terms: []*kernel.Term{u}})
	}
	hyps := make([]int, len(args))
	for i, a := range args {
		hyps[i] = -1
		if a.Key() == t.Args[i].Key() || s.eq.find(a) != s.eq.find(t.Args[i]) {
			continue // the arithmetic knows
		}
		id, r := s.equate(t.Args[i], a, k.gen)
		if r != nil {
			return true, r
		}
		hyps[i] = id
	}
	return true, try(name, k.gen, &kernel.Step{Rule: kernel.Congruence, Hyps: hyps, Terms: []*kernel.Term{t, u}})
}

// plainly gives a term without variables that t is known to equal, or nil.
func (s *search) plainly(t *kernel.Term) *kernel.Term {
	if len(t.Free()) == 0 {
		return t
	}
	for _, m := range s.eq.group(s.eq.rootOf(t)) {
		if len(m.Free()) == 0 {
			return m
		}
	}
	return nil
}

// plan says from which equal term, whose parts all are known, each of some terms is
// put together without variables.
type plan struct {
	terms map[int]*kernel.Term
	// classes has the same for each class of equal terms that was looked at, or nil
	// for one that has no such term or is being looked at.
	classes map[int]*kernel.Term
}

// canBuild plans how to write t, such as a list of values that have names, without
// variables. It says no if something in it is not known.
func (s *search) canBuild(t *kernel.Term, p plan) bool {
	if s.looks++; s.plainly(t) != nil {
		return true
	}
	if t.Sort == kernel.Bool {
		return false // equal truths are not in classes
	}
	k := s.eq.find(t)
	from, been := p.classes[k]
	if !been {
		p.classes[k] = nil
		for _, m := range s.eq.group(s.eq.rootOf(t)) {
			if made(m) && !slices.ContainsFunc(m.Args, func(a *kernel.Term) bool { return !s.canBuild(a, p) }) {
				from = m
				break
			}
		}
		p.classes[k] = from
	}
	if from != nil {
		p.terms[t.Key()] = from
	}
	return from != nil
}

// made says that a term is made of its arguments, so that it can be written without
// variables if they can.
func made(t *kernel.Term) bool {
	switch t.Op {
	case kernel.OpPush, kernel.OpConcat, kernel.OpCon, kernel.OpApp:
		return true
	}
	return false
}

// build derives, as planned, that t equals a term without variables.
func (s *search) build(t *kernel.Term, p plan, gen int) *result {
	if s.plainly(t) != nil {
		return nil
	}
	m := p.terms[t.Key()]
	hyps, args := make([]int, len(m.Args)), make([]*kernel.Term, len(m.Args))
	for i, a := range m.Args {
		if r := s.build(a, p, gen); r != nil {
			return r
		}
		args[i] = s.plainly(a)
		id, r := s.link(a, args[i], gen)
		if r != nil {
			return r
		}
		hyps[i] = id
	}
	u := &kernel.Term{Op: m.Op, Sort: m.Sort, Name: m.Name, Args: args, Variant: m.Variant, Index: m.Index}
	return s.take(&kernel.Step{Rule: kernel.Congruence, Hyps: hyps, Terms: []*kernel.Term{m, u}}, gen)
}

// fewRounds is how often a call may repeat itself that is worked out although
// some of its arguments are not known.
const fewRounds = 8

// computable says that a call can be worked out, however deep its recursion
// goes: all its arguments are numbers, or one of them is that counts a few
// rounds, so that no condition of this round is left open.
func (s *search) computable(t *kernel.Term) bool {
	if ground(t) {
		return true
	}
	few := false
	for _, a := range t.Args {
		n := kernel.Constant(a)
		few = few || n != nil && n.Sign() >= 0 && n.IsInt64() && n.Int64() <= fewRounds
	}
	if !few {
		return false
	}
	is, known := s.counts[t.Key()]
	if !known {
		is = repeats(s.env.Defs[t.Name].Body, t.Name) && !undecided(s.round(t))
		s.counts[t.Key()] = is
	}
	return is
}

// recurs says whether a def calls itself.
func (s *search) recurs(name string) bool {
	is, known := s.loops[name]
	if !known {
		is = s.env.Defs[name] != nil && s.env.Defs[name].Body != nil && repeats(s.env.Defs[name].Body, name)
		s.loops[name] = is
	}
	return is
}

// short says that a def is but a name for what its body is made of, so that to take it leads no
// further.
func (s *search) short(name string) bool {
	is, known := s.names[name]
	if !known {
		is = !has(s.env.Defs[name].Body, func(t *kernel.Term) bool {
			return t.Op == kernel.OpApp || t.Op == kernel.OpIte || t.Op == kernel.OpForall
		})
		s.names[name] = is
	}
	return is
}

// repeats says whether a call of name is in t.
func repeats(t *kernel.Term, name string) bool {
	return has(t, func(t *kernel.Term) bool { return t.Op == kernel.OpApp && t.Name == name })
}

// round gives what a call is by its definition, with all worked out that can be.
func (s *search) round(call *kernel.Term) *kernel.Term {
	def := s.env.Defs[call.Name]
	args := map[string]*kernel.Term{}
	for i, p := range def.Params {
		args[p.Name] = call.Args[i]
	}
	return kernel.Reduce(def.Body.Subst(args))
}

// follow marks the calls that the value of one depends on, so that they are
// unfolded without counting against the depth limit. It gives up when a
// condition cannot be decided, because the recursion may then never end.
func (s *search) follow(call *kernel.Term) {
	body := s.round(call)
	if undecided(body) {
		return
	}
	var visit func(t *kernel.Term)
	visit = func(t *kernel.Term) {
		if key := t.Key(); t.Op == kernel.OpApp && (ground(t) || t.Name == call.Name && s.computable(t)) && !s.needed[key] {
			s.needed[key] = true
			s.undo = append(s.undo, func() { delete(s.needed, key) })
		}
		for _, a := range t.Args {
			visit(a)
		}
	}
	visit(body)
}

func undecided(t *kernel.Term) bool {
	switch t.Op {
	case kernel.OpIte, kernel.OpAnd, kernel.OpOr, kernel.OpForall:
		return true
	}
	for _, a := range t.Args {
		if undecided(a) {
			return true
		}
	}
	return false
}

func ground(t *kernel.Term) bool {
	for _, a := range t.Args {
		if kernel.Constant(a) == nil {
			return false
		}
	}
	return true
}

// circular says whether a def calls itself, be it through others.
func (s *search) circular(name string) bool {
	is, known := s.circles[name]
	if !known {
		is = s.leads(name, name, map[string]bool{})
		s.circles[name] = is
	}
	return is
}

func (s *search) leads(from, to string, seen map[string]bool) (is bool) {
	d := s.env.Defs[from]
	if d == nil || d.Body == nil || seen[from] {
		return false
	}
	seen[from] = true
	d.Body.Calls(func(name string) { is = is || name == to || s.leads(name, to, seen) })
	return is
}

// far says how many steps away from the claim the meaning of a call is. That of a def which
// calls others in a circle leads on and on, so only the calls that the claim itself is about
// are near. Nor does it tell much where what the call gives is known, or how a list is made that
// laws speak of.
func (s *search) far(k known) int {
	far := 1
	if s.circular(k.t.Name) && (!s.recurs(k.t.Name) && !s.asked[k.t.Key()] || k.gen > 1 && s.recurs(k.t.Name)) {
		far = 2
	}
	if k.t.Sort.Elem() != "" && !s.asked[k.t.Key()] {
		far = 3
	}
	if slices.ContainsFunc(s.eq.group(s.eq.rootOf(k.t)), func(m *kernel.Term) bool { return m.Op == kernel.OpCon }) {
		far++
	}
	s.matched = s.matched || far > 1 || s.circular(k.t.Name)
	return far
}
