package prover

import (
	"fmt"
	"math/big"
	"slices"

	"github.com/saru-lang/saru/pkg/kernel"
)

type fact struct {
	f   *kernel.Term
	gen int
}

type known struct {
	t   *kernel.Term
	gen int
}

type result struct {
	step *kernel.Step
	uses map[int]bool
}

type pending struct {
	step  *kernel.Step
	facts int
	// other is the proof of the second branch of a step that has one.
	other *result
}

// search is a tableau prover. Every step it takes is computed by the kernel's
// own Apply, so what it returns can be replayed by kernel.Check.
type search struct {
	*notes
	env      *kernel.Env
	scope    map[int]*kernel.Term
	gens     map[int]int
	byKey    map[int]int
	terms    []known
	termSeen map[int]bool
	alls     []int
	ors      []int
	closed   map[int]bool
	lemmas   map[string]bool
	arith    *simplex
	eq       *classes
	// nonlinear holds the products that linear facts treat as unknowns.
	nonlinear map[int]known
	thorough  bool
	// helping says that it uses the helpers, and eager that it also does where it
	// is not known that what they require holds.
	helping, eager bool
	// hasty says that no simpler form of a count is worth waiting for.
	hasty  bool
	folded bool
	goal   map[int]bool
	differ []int
	needed map[int]bool
	// computed holds the terms whose value is known, and telling says that the
	// next fact is what the kernel computed.
	computed map[int]bool
	telling  bool
	// patient lets the kernel compute for long.
	patient bool
	undo    []func()
	steps   []pending
	next    int
	limit   int
	held    bool // whether the limit kept anything back
	out     map[int]bool
	// budget is spent by the work done: looks counts what was looked at since
	// it was last charged.
	budget int
	looks  int
	given  map[[3]int]bool
	// reads has the first read of each list at each place, by the list and the
	// place as known writes it.
	reads  map[[2]int]*kernel.Term
	solved map[solving]*kernel.Term
	cuts   int
	// apart counts how often two calls that count were not shown to agree.
	apart map[[2]int]int
}

const (
	maxGeneration = 4
	maxCuts       = 40
	effortLimit   = 250000
)

// try is one way to search: which facts to take apart, how often what was
// found may be used to find more, and how much effort to spend. A unit of
// effort takes one or two microseconds.
type try struct {
	mode   mode
	limit  int
	effort int
	// near is how many facts it looks at, those nearest to the goal, or 0 for all.
	near int
}

// No way fits all claims. These orders cost least on fifteen hundred claims of
// the standard library and the examples, and on five hundred of a program with
// long functions, each of which was searched in every way. The first two tries find
// 99 of 100 proofs. Those that look at the nearest facts alone find most others at a
// tenth of the cost, where hundreds of facts are known.
var (
	glance = []try{{folded, 1, 6000, 0}, {usual, 2, 25000, 0}}
	quick  = []try{
		{folded, 1, 12000, 0}, {usual, 2, 25000, 0}, {folded, 1, 12000, 8}, {folded, 1, 25000, 16},
		{thorough, 2, 12000, 8}, {thorough, 2, 25000, 28}, {usual, 1, 80000, 0}, {folded, 3, 25000, 0},
	}
	steady = []try{
		{plainOnly, 1, effortLimit, 0}, {folded, 2, 80000, 40}, {folded, 2, effortLimit / 3, 0}, {usual, 2, effortLimit, 0},
		{thorough, 1, 80000, 0}, {thorough, 3, effortLimit, 0},
	}
	soon    = []try{{eagerly, 1, 6000, 0}}
	helped  = []try{{eagerly, 1, 25000, 0}, {eagerly, 2, 25000, 12}, {withHelpers, 2, 25000, 0}}
	patient = []try{
		{usual, 1, effortLimit, 0}, {usual, 3, effortLimit, 0}, {thorough, 1, effortLimit, 0}, {thorough, 2, effortLimit, 0}, {thorough, 4, effortLimit, 0},
		{usual, 4, effortLimit, 0}, {sealed, 2, 80000, 0},
	}
)

// Quick searches for a proof with little effort, which is enough for nearly all
// claims that hold.
func Quick(env *kernel.Env, sq kernel.Sequent) *kernel.Step { return schedule(env, sq, quick) }

// Glance gives up at once on what is not plain.
func Glance(env *kernel.Env, sq kernel.Sequent) *kernel.Step { return schedule(env, sq, glance) }

// Steady does what mostly helps after Quick.
func Steady(env *kernel.Env, sq kernel.Sequent) *kernel.Step { return schedule(env, sq, steady) }

// Prove tries all that is left. It is for claims that no input is known to
// break.
func Prove(env *kernel.Env, sq kernel.Sequent) *kernel.Step { return schedule(env, sq, patient) }

// HelpedSoon searches with lemmas that no step names, and gives up at once. It
// finds two of three proofs that Helped finds.
func HelpedSoon(env *kernel.Env, sq kernel.Sequent, by []*Helper) *kernel.Step {
	return with(by).schedule(env, sq, soon)
}

// Helped does what mostly helps after HelpedSoon.
func Helped(env *kernel.Env, sq kernel.Sequent, by []*Helper) *kernel.Step {
	return with(by).schedule(env, sq, helped)
}

func with(by []*Helper) *notes {
	n := newNotes()
	n.helpers = by
	return n
}

func schedule(env *kernel.Env, sq kernel.Sequent, tries []try) *kernel.Step {
	return newNotes().schedule(env, sq, tries)
}

func (n *notes) schedule(env *kernel.Env, sq kernel.Sequent, tries []try) *kernel.Step {
	// ended has the lowest limit of each mode with which it saw all there is
	// to see. More of the same would find nothing new.
	ended := map[mode]int{}
	if !n.plain(sq.Goal) {
		ended[plainOnly] = 0
	}
	for _, t := range tries {
		if limit, ok := ended[t.mode]; ok && t.limit >= limit || t.near*worthChoosing > len(sq.Hyps) {
			continue
		}
		p, more := attempt(env, sq, n, t)
		if p != nil {
			return p
		}
		if !more && t.near == 0 {
			ended[t.mode] = t.limit
		}
	}
	return nil
}

type mode uint8

const (
	usual mode = iota
	// plainOnly looks at the arithmetic facts alone.
	plainOnly
	// folded takes apart no def but the one the goal is about. It is quick to
	// see what follows from facts that speak of the same defs.
	folded
	// sealed takes apart no def at all: what defs promise is often enough.
	sealed
	// thorough also finds that products of equal factors are equal and looks
	// for elements of joined lists and of parts of lists, and computes calls that could be unfolded
	// just as well. This matters seldom and takes effort away from other steps.
	thorough
	// withHelpers is usual with the helpers, and eagerly also uses them where
	// what they require is not known to hold.
	withHelpers
	eagerly
)

func (n *notes) plain(t *kernel.Term) bool {
	is, ok := n.plains[t]
	if !ok {
		is = t.Op != kernel.OpApp && t.Op != kernel.OpForall && (t.Op != kernel.OpEq || t.Args[0].Sort == kernel.Int)
		for _, a := range t.Args {
			is = is && n.plain(a)
		}
		n.plains[t] = is
	}
	return is
}

// attempt also says whether a higher limit or more effort could make a
// difference.
func attempt(env *kernel.Env, sq kernel.Sequent, n *notes, t try) (*kernel.Step, bool) {
	limit, m, effort := t.limit, t.mode, t.effort
	s := &search{
		env: env, notes: n, scope: map[int]*kernel.Term{}, gens: map[int]int{}, byKey: map[int]int{},
		termSeen: map[int]bool{}, closed: map[int]bool{}, lemmas: map[string]bool{},
		arith: newSimplex(), eq: newClasses(), out: map[int]bool{}, nonlinear: map[int]known{}, needed: map[int]bool{}, computed: map[int]bool{}, patient: effort >= effortLimit/3, limit: limit, budget: effort, given: map[[3]int]bool{}, reads: map[[2]int]*kernel.Term{}, solved: map[solving]*kernel.Term{}, apart: map[[2]int]int{}, thorough: m == thorough, folded: m == folded || m == sealed,
	}
	s.helping, s.eager = m == withHelpers || m == eagerly, m == eagerly
	if m == folded {
		s.goal = map[int]bool{sq.Goal.Key(): true}
		for _, a := range sq.Goal.Args {
			s.goal[a.Key()] = true
		}
	}
	as := sq.Assumptions()
	s.next = len(as)
	order := n.order(as, t.near)
	var end *result
	for _, i := range order {
		h := as[i]
		if m == plainOnly && !n.plain(h) {
			continue
		}
		if end = s.add(i, h, 0); end != nil {
			break
		}
	}
	if end == nil {
		end = s.run()
	}
	if end == nil {
		return nil, s.held || s.budget <= 0
	}
	return s.wrap(0, end).step, false
}

func leaf(step *kernel.Step, uses ...int) *result {
	r := &result{step, map[int]bool{}}
	for _, u := range uses {
		r.uses[u] = true
	}
	return r
}

func linearLeaf(why []kernel.Coef) *result {
	r := leaf(&kernel.Step{Rule: kernel.Linear, Coefs: why})
	for _, c := range why {
		r.uses[c.Hyp] = true
	}
	return r
}

func (s *search) wrap(mark int, r *result) *result {
	for i := len(s.steps) - 1; i >= mark; i-- {
		p := s.steps[i]
		used := false
		for id := p.step.Out; id < p.step.Out+p.facts; id++ {
			used = used || r.uses[id]
			delete(r.uses, id)
		}
		if !used {
			continue
		}
		step := *p.step
		step.Next = []*kernel.Step{r.step}
		if p.other != nil {
			step.Next = append(step.Next, p.other.step)
			for id := range p.other.uses {
				r.uses[id] = true
			}
		}
		r.step = &step
		for _, h := range step.Hyps {
			if h >= 0 {
				r.uses[h] = true
			}
		}
	}
	s.steps = s.steps[:mark]
	return r
}

func (s *search) take(step *kernel.Step, gen int) *result {
	var facts []*kernel.Term
	if s.telling = step.Rule == kernel.Compute; s.telling {
		facts = []*kernel.Term{s.fact(step.Terms[0])}
	} else {
		facts = s.apply(step)
	}
	s.budget -= 5
	step.Out = s.next
	s.next += len(facts)
	s.steps = append(s.steps, pending{step, len(facts), nil})
	for i, f := range facts {
		if r := s.add(step.Out+i, f, gen); r != nil {
			return r
		}
	}
	return nil
}

func (s *search) add(id int, f *kernel.Term, gen int) *result {
	told := s.telling
	s.telling = false
	if f.Op == kernel.OpTrue {
		return nil
	}
	key := f.Key()
	if _, dup := s.byKey[key]; dup {
		return nil
	}
	s.scope[id], s.gens[id], s.byKey[key] = f, gen, id
	s.undo = append(s.undo, func() {
		delete(s.scope, id)
		delete(s.gens, id)
		delete(s.byKey, key)
	})
	if f.Op == kernel.OpFalse {
		return leaf(&kernel.Step{Rule: kernel.Contradiction, Hyps: []int{id}}, id)
	}
	if f.Op == kernel.OpNot && f.Args[0].Op == kernel.OpEq && f.Args[0].Args[0].Key() == f.Args[0].Args[1].Key() {
		return leaf(&kernel.Step{Rule: kernel.Contradiction, Hyps: []int{id}}, id)
	}
	if other, ok := s.byKey[s.not(f).Key()]; ok {
		return leaf(&kernel.Step{Rule: kernel.Contradiction, Hyps: []int{id, other}}, id, other)
	}
	if told {
		// A truth in a value written out is one of all values equal to that.
		part := f.Op == kernel.OpField || f.Op == kernel.OpNot && f.Args[0].Op == kernel.OpField
		if !part && (f.Op != kernel.OpEq || f.Args[1].Op == kernel.OpNum && f.Args[0].Op == kernel.OpNum) {
			return nil // it was said of the whole fact, or of a condition
		}
	} else if done, r := s.settle(f, gen); done {
		return r
	}
	if r := s.collect(f, gen); r != nil {
		return r
	}
	if b := s.bound(f); b != nil {
		for _, t := range s.multiplied(b, gen) {
			if s.thorough {
				if r := s.product(t, gen); r != nil {
					return r
				}
			}
		}
		if why := s.arith.assert(id, b); why != nil {
			return linearLeaf(why)
		}
	}
	if r := s.relate(id, f, gen); r != nil {
		return r
	}
	negated := f.Op == kernel.OpNot
	inner := f
	if negated {
		inner = f.Args[0]
	}
	switch {
	case !negated && f.Op == kernel.OpAnd, negated && inner.Op == kernel.OpOr:
		return s.take(&kernel.Step{Rule: kernel.Conj, Hyps: []int{id}}, gen)
	case !negated && f.Op == kernel.OpForall:
		s.alls = append(s.alls, id)
		s.undo = append(s.undo, func() { s.alls = s.alls[:len(s.alls)-1] })
	case negated && inner.Op == kernel.OpForall:
		if n := kernel.PrimeIn(s.env, inner); n != nil && inner.Op == kernel.OpForall {
			if r := s.lucas(n, gen); r != nil {
				return r
			}
		}
		w := kernel.Var(fmt.Sprintf("sk!%d", s.next), inner.Args[0].Sort)
		return s.take(&kernel.Step{Rule: kernel.Skolem, Hyps: []int{id}, Terms: []*kernel.Term{w}}, gen)
	case s.cases(f) != nil:
		for _, c := range s.cases(f) {
			if b := s.bound(c); b != nil {
				s.multiplied(b, gen)
			}
		}
		s.ors = append(s.ors, id)
		s.undo = append(s.undo, func() { s.ors = s.ors[:len(s.ors)-1] })
	}
	return nil
}

// multiplied notes the products that b is about.
func (s *search) multiplied(b *kernel.Bound, gen int) []*kernel.Term {
	var out []*kernel.Term
	for _, x := range b.Parts {
		if x.Atom.Op != kernel.OpMul {
			continue
		}
		if old, ok := s.nonlinear[x.Key]; !ok || gen < old.gen {
			s.nonlinear[x.Key] = known{x.Atom, gen}
		}
		out = append(out, x.Atom)
	}
	return out
}

func (s *search) collect(t *kernel.Term, gen int) *result {
	s.looks++
	atom := t.Sort != kernel.Bool || t.Op == kernel.OpApp || t.Op == kernel.OpAt || t.Op == kernel.OpField
	if atom && s.termSeen[t.Key()] {
		return nil // its parts have been seen too
	}
	if atom && len(t.Free()) == 0 {
		if done, r := s.compute(t, gen); done {
			return r
		}
	}
	if inFull(t) {
		return s.see(t, gen) // all that anyone asks of it can be computed
	}
	for _, a := range t.Args {
		if r := s.collect(a, gen); r != nil {
			return r
		}
	}
	if !atom || !t.Closed() || t.Op == kernel.OpNum || t.Op == kernel.OpAdd || t.Op == kernel.OpMul {
		return nil
	}
	return s.see(t, gen)
}

// inFull says that a list of numbers is given in full and long, as a text is.
func inFull(t *kernel.Term) bool {
	n := 0
	for ; t.Op == kernel.OpPush && t.Args[1].Op == kernel.OpNum; t = t.Args[0] {
		n++
	}
	return t.Op == kernel.OpEmpty && n > longList
}

// see puts a term in play.
func (s *search) see(t *kernel.Term, gen int) *result {
	key := t.Key()
	s.termSeen[key] = true
	s.terms = append(s.terms, known{t, gen})
	s.undo = append(s.undo, func() {
		delete(s.termSeen, key)
		s.terms = s.terms[:len(s.terms)-1]
	})
	return s.sign(t, gen)
}

// product makes sure that products of equal factors are found equal.
func (s *search) product(t *kernel.Term, gen int) *result {
	if s.termSeen[t.Key()] {
		return nil
	}
	if t.Args[0].Op == kernel.OpMul {
		if r := s.product(t.Args[0], gen); r != nil {
			return r
		}
	}
	s.termSeen[t.Key()] = true
	s.undo = append(s.undo, func() { delete(s.termSeen, t.Key()) })
	return s.sign(t, gen)
}

// refuted says whether what is known rules f out. That stays so for all that
// is learned later.
func (s *search) refuted(f *kernel.Term) bool {
	key := f.Key()
	if s.out[key] {
		return true
	}
	if !s.contradicts(f) {
		return false
	}
	s.out[key] = true
	s.undo = append(s.undo, func() { delete(s.out, key) })
	return true
}

func (s *search) contradicts(f *kernel.Term) bool {
	s.looks++
	if f.Op == kernel.OpFalse {
		return true
	}
	if _, ok := s.byKey[s.not(f).Key()]; ok {
		return true
	}
	if b := s.bound(f); b != nil {
		if s.arith.holds(b) || s.arith.meets(b) {
			return false
		}
		mark := s.arith.mark()
		bad := s.arith.assert(-1, b) != nil || s.arith.check() != nil
		if !bad && s.arith.feasible {
			s.arith.remember(mark)
		}
		s.arith.reset(mark)
		return bad
	}
	if f.Op == kernel.OpAnd {
		for _, a := range f.Args {
			if s.refuted(a) {
				return true
			}
		}
	}
	if f.Op == kernel.OpOr {
		for _, a := range f.Args {
			if !s.refuted(a) {
				return false
			}
		}
		return true
	}
	if f.Op == kernel.OpNot && f.Args[0].Op == kernel.OpOr {
		for _, a := range f.Args[0].Args {
			if s.refuted(s.not(a)) {
				return true
			}
		}
	}
	if f.Op == kernel.OpNot && f.Args[0].Op == kernel.OpAnd {
		for _, a := range f.Args[0].Args {
			if !s.refuted(s.not(a)) {
				return false
			}
		}
		return true
	}
	if f.Op == kernel.OpNot && f.Args[0].Op == kernel.OpEq {
		e := f.Args[0]
		if s.eq.find(e.Args[0]) == s.eq.find(e.Args[1]) {
			return true
		}
		if e.Args[0].Sort != kernel.Int {
			return false
		}
		return s.refuted(kernel.Lt(e.Args[0], e.Args[1])) && s.refuted(kernel.Lt(e.Args[1], e.Args[0]))
	}
	return false
}

// satisfied says whether the current model of the arithmetic already makes f
// true, so that nothing is learned by assuming it.
func (s *search) satisfied(f *kernel.Term) bool {
	s.looks++
	if _, ok := s.byKey[f.Key()]; ok || f.Op == kernel.OpTrue {
		return true
	}
	if b := s.bound(f); b != nil {
		return s.arith.holds(b)
	}
	if f.Op == kernel.OpAnd {
		for _, a := range f.Args {
			if !s.satisfied(a) {
				return false
			}
		}
		return true
	}
	for _, c := range s.cases(f) {
		if s.satisfied(c) {
			return true
		}
	}
	return false
}

// spent says that the effort is used up, in the middle of a round.
func (s *search) spent() bool { return s.looks/7 >= s.budget }

func (s *search) run() *result {
	mark := len(s.steps)
	for s.budget > 0 {
		s.arith.left = s.budget * 100
		if why := s.arith.check(); why != nil {
			return s.wrap(mark, linearLeaf(why))
		}
		s.budget -= s.arith.work/160 + s.looks/7
		s.arith.work, s.looks = 0, 0
		best, bestOpen := -1, 0
		for _, id := range s.ors {
			if s.closed[id] {
				continue
			}
			open, met, known := 0, false, false
			for _, d := range s.cases(s.scope[id]) {
				if _, ok := s.byKey[d.Key()]; ok || d.Op == kernel.OpTrue {
					known = true
					break
				}
				if s.satisfied(d) {
					met = true
					open++
				} else if !s.refuted(d) {
					open++
				}
			}
			if known {
				continue
			}
			if open <= 1 {
				best, bestOpen = id, open
				break
			}
			if !met && (best < 0 || open < bestOpen) {
				best, bestOpen = id, open
			}
		}
		if best >= 0 && bestOpen <= 1 {
			return s.wrapOrNil(mark, s.split(best))
		}
		added, end := s.lemmaRound()
		if end != nil {
			return s.wrap(mark, end)
		}
		if added {
			continue
		}
		if added, end := s.agreements(best < 0); end != nil {
			return s.wrap(mark, end)
		} else if added {
			continue
		}
		if best < 0 {
			best = s.unmet()
		}
		if best < 0 {
			if added, end := s.guess(); end != nil {
				return s.wrap(mark, end)
			} else if added {
				continue
			}
			if step := s.fraction(); step != nil {
				if r := s.take(step, 0); r != nil {
					return s.wrap(mark, r)
				}
				continue
			}
			if best = s.signs(); best < 0 {
				if added, end := s.inParts(); end != nil {
					return s.wrap(mark, end)
				} else if added {
					continue
				}
				return nil
			}
		}
		return s.wrapOrNil(mark, s.split(best))
	}
	return nil
}

// unmet finds an alternative that one model of the arithmetic leaves open.
// Asking what is refuted moves the model, so it is not asked here.
func (s *search) unmet() int {
	if s.arith.check() != nil {
		return -1
	}
	for _, id := range s.ors {
		met := s.closed[id]
		for _, c := range s.cases(s.scope[id]) {
			met = met || s.satisfied(c)
		}
		if !met {
			return id
		}
	}
	return -1
}

// signs finds an open alternative that bounds a factor of a product. The
// arithmetic takes products for unknowns, so its model may meet the alternative
// and still not be possible: the bounds of the product follow from each case.
func (s *search) signs() int {
	if len(s.nonlinear) == 0 {
		return -1
	}
	// Terms known to be equal are as good as each other.
	factors := map[int]bool{}
	for _, p := range s.nonlinear {
		factors[s.eq.rootOf(p.t).Key()] = true
		for _, f := range p.t.Factors() {
			factors[s.eq.rootOf(f).Key()] = true
		}
	}
	var about func(f *kernel.Term) bool
	about = func(f *kernel.Term) bool {
		if b := s.bound(f); b != nil {
			return slices.ContainsFunc(b.Parts, func(x kernel.Part) bool { return factors[s.eq.rootOf(x.Atom).Key()] })
		}
		return (f.Op == kernel.OpAnd || f.Op == kernel.OpOr || f.Op == kernel.OpNot) && slices.ContainsFunc(f.Args, about)
	}
	for _, id := range s.ors {
		if s.closed[id] {
			continue
		}
		cases := s.cases(s.scope[id])
		known := func(c *kernel.Term) bool {
			_, ok := s.byKey[c.Key()]
			return ok || c.Op == kernel.OpTrue
		}
		if !slices.ContainsFunc(cases, known) && slices.ContainsFunc(cases, about) {
			return id
		}
	}
	return -1
}

// fraction finds an unknown that the arithmetic model gives no whole value and
// splits its range there.
func (s *search) fraction() *kernel.Step {
	if s.cuts == maxCuts {
		return nil
	}
	for _, id := range sortedKeys(s.scope) {
		b := s.bound(s.scope[id])
		if b == nil {
			continue
		}
		for _, part := range b.Parts {
			k := part.Key
			v, ok := s.arith.atoms[k]
			if !ok || s.arith.val[v].isInt() {
				continue
			}
			x := s.arith.val[v].rat()
			floor := new(big.Int).Div(x.Num(), x.Denom())
			if s.once(fmt.Sprintf("cut:%d:%s", k, floor)) {
				s.cuts++
				return &kernel.Step{Rule: kernel.Decide, Terms: []*kernel.Term{part.Atom, kernel.BigNum(floor)}}
			}
		}
	}
	return nil
}

func (s *search) wrapOrNil(mark int, r *result) *result {
	if r == nil {
		return nil
	}
	return s.wrap(mark, r)
}

func (s *search) split(id int) *result {
	s.budget -= 5
	step := &kernel.Step{Rule: kernel.Split, Hyps: []int{id}}
	cases := s.cases(s.scope[id])
	step.Out = s.next
	s.next += len(cases)
	uses := map[int]bool{id: true}
	gen := s.gens[id]
	for i, c := range cases {
		r := s.branch(func() *result {
			s.closed[id] = true
			s.undo = append(s.undo, func() { delete(s.closed, id) })
			return s.add(step.Out+i, c, gen)
		})
		if r == nil {
			return nil
		}
		if !r.uses[step.Out+i] {
			return r
		}
		delete(r.uses, step.Out+i)
		for u := range r.uses {
			uses[u] = true
		}
		step.Next = append(step.Next, r.step)
	}
	return &result{step, uses}
}

// branch closes a branch of the proof that begins with what begin adds, or
// gives nil. What was known before is known again after it.
func (s *search) branch(begin func() *result) *result {
	mark, arith, steps := len(s.undo), s.arith.mark(), len(s.steps)
	r := begin()
	if r == nil {
		r = s.run()
	}
	if r != nil {
		r = s.wrap(steps, r)
	}
	s.steps = s.steps[:steps]
	for len(s.undo) > mark {
		s.undo[len(s.undo)-1]()
		s.undo = s.undo[:len(s.undo)-1]
	}
	s.arith.reset(arith)
	return r
}
