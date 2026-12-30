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
	// is not known that what they require holds. laws says that those of other modules count.
	helping, eager, laws bool
	// hasty says that no simpler form of a count is worth waiting for.
	hasty  bool
	folded bool
	// written says that only what follows from what is written counts, see Written.
	written bool
	// close says that only what the claim speaks of is known, see writtenAgain.
	close bool
	// spoken has the calls of the claim, if close is on.
	spoken map[int]bool
	// claimedBy has the names of the functions that say something in the claim, if close is on.
	claimedBy map[string]bool
	// words has the functions by which the claim says something, and what it leads to. sayAlike says that
	// something is known by one of these. Then other calls that are known are not taken for what they mean.
	words    map[string]bool
	sayAlike bool
	// byPieces has the sums and lists of which the lemmas of what gives them say all.
	byPieces map[int]bool
	// lists has the calls that give a list in what a call of the claim means.
	lists []*kernel.Term
	// stage is how far the second try has gone, see goesOn.
	stage int
	// mostClose is how many steps the second try may take in all.
	mostClose int
	// native has the terms that the claim and the facts speak of themselves, if written is on.
	native map[int]bool
	// numbers has those of native that are whole numbers.
	numbers []known
	// claimed has what the claim is put together from, if written is on: its parts, the two
	// sides of what is equal, and what calls and conditions there give.
	claimed map[int]bool
	// truths groups the truths that are known to be the same, if written is on: each leads to
	// another one of its group, and the last one to none.
	// denied has the facts that say of two truths that they differ.
	truths  map[int]int
	denied  []*kernel.Term
	waiting waiting
	// facts has what a claim is given with, givens is how many these are, later has those that
	// Written has not looked at yet, in parts, and calls is what names is for Written.
	facts  []*kernel.Term
	givens int
	later  [][]int
	calls  []*kernel.Term
	// inCase says that it is in one of several cases of the claim.
	inCase bool
	tagged bool // whether to ask for the cases of values too, see otherCase
	// most is how many steps Written may take.
	most int
	// stuck is told where nothing new follows, if somebody asks for that.
	stuck func()
	// path has the cases that lead to where the search is, if stuck is told.
	path []*kernel.Term
	// joinedHere has the lists that only the steps of showForm have written.
	joinedHere map[int]bool
	// placing says that the case at hand is one of where an element stands in a list that is put
	// together, and placedOnce that it is within another such case.
	placing, placedOnce bool
	// ranges has what the claim says something of for all, if written is on.
	ranges []ranged
	// byPlace says that the claim compares lists of which some elements are replaced, place by place.
	byPlace bool
	// summed has the defs for a sum or a list that the claim speaks of.
	summed map[string]bool
	// measured has the lists whose length the claim speaks of.
	measured map[int]bool
	// partsOf has the parts of lists that the claim speaks of, once somebody asked.
	partsOf map[int]bool
	// lastIfs counts the ifs in what last rounds add that the claim is shown in cases for.
	lastIfs int
	goal    map[int]bool
	// scaled has the equations that multiples looks at. scalesOf, restOf and nearOf keep what it finds
	// in a fact, in a quotient or rest and what is divided, and in a fact and a quotient.
	scaled   []int
	scalesOf map[int][]nought
	restOf   map[[2]int][]nought
	nearOf   map[[2]int]*kernel.Term
	// orders is what compares says of the defs that somebody asked for.
	orders map[string]bool
	// fewOf is what numbersOf gives, once somebody asked.
	fewOf map[callOf][]*big.Int
	// ofLists says that the claim itself speaks of an element of a list, or of two lists that are equal.
	ofLists bool
	differ  []int
	needed  map[int]bool
	// computed holds the terms whose value is known, and telling says that the
	// next fact is what the kernel computed.
	computed map[int]bool
	telling  bool
	// values has what became of each term that the kernel was asked to compute.
	values map[int]computed
	undo   []func()
	steps  []pending
	next   int
	limit  int
	// splits says that it uses the lemmas that tell all of a list by its parts.
	splits bool
	// sought has the defs that the goal speaks of, if splits is on.
	sought map[string]bool
	// outward says that defs are taken apart from the goal on.
	outward bool
	// around has the values that what the goal measures is a part of.
	around map[int]bool
	// bare says that only what lists are put together from matters.
	bare bool
	// refutes and satisfies are for what refuted and satisfied are asked.
	refutes, satisfies answers
	// matched says that a search for joined lists has found some.
	matched bool
	// asked has the calls that the claim is about.
	asked map[int]bool
	held  bool // whether the limit kept anything back
	out   map[int]bool
	// patient lets the kernel compute for as long as the effort allows.
	patient bool
	// cut says that a value was left out that would be computed with patience.
	cut bool
	// budget is spent by the work done: looks counts what was looked at since
	// it was last charged.
	budget int
	looks  int
	given  map[[3]int]bool
	// reads has the first read of each list at each place, by the list and the
	// place as known writes it.
	reads map[[2]int]*kernel.Term
	// placesRead has the reads of each list that readThrough has been through.
	placesRead map[int][]*kernel.Term
	solved     map[solving]*kernel.Term
	// comparisons has the numbers that a claim compares with the elements of lists.
	comparisons map[int][]comparison
	cuts        int
	// apart counts how often two calls that count were not shown to agree.
	apart map[[2]int]int
}

const (
	maxGeneration = 4
	maxCuts       = 40
	// FactsPerStep is how many facts cost as much as a step before anything is
	// done with them.
	FactsPerStep = 2
)

// Limit is how many steps the search for the proof of one claim may take, in all
// ways to look for it together. It is the same everywhere, so that what is proved in
// one place is in every other. A step takes one or two microseconds.
const Limit = 150000

// Effort is what a search may still spend on a claim, and what it knows to be of no
// use after the tries so far.
type Effort struct {
	Left int
	// long says that it may take more than Limit.
	long bool
	// ofTable says that a law of Map or Set said something of the claim.
	ofTable bool
	// joins says that lists were found that are put together from the same parts.
	joins bool
	// again says that values were found that are put together again, see madeAgain.
	again bool
	// Unfolded counts how often the meaning of each def was taken.
	Unfolded map[string]int
	// ended has the lowest limit of each mode with which it saw all there is
	// to see. More of the same would find nothing new.
	ended map[mode]int
	// done has the ways, without their effort, that came to an end by themselves.
	done []try
	// Memory is what is kept from other claims, or nil.
	Memory *Memory
}

func NewEffort(steps int) *Effort {
	return &Effort{Left: steps, long: steps > Limit, Unfolded: map[string]int{}}
}

// try is one way to search: which facts to take apart, how often what was
// found may be used to find more, and how much effort to spend.
type try struct {
	mode   mode
	limit  int
	effort int
	// near is how many facts it looks at, those nearest to the goal, or 0 for all.
	near int
	// patient lets the kernel compute for as long as the effort allows.
	patient bool
}

// No way fits all claims. The first finds 96 of 100 proofs. For the others, every way was
// tried on each hard claim of the library, the examples, the benchmarks and the tests, and
// this order leaves the fewest of them open within Limit. A way that comes twice gets a
// short turn first, because most of what it finds takes few steps.
var (
	atOnce = []try{{folded, 1, 8000, 0, false}, {plainOnly, 1, 2000, 0, false}}
	soon   = []try{
		{ofParts, 2, 16000, 6, false}, {ofParts, 2, 6000, 0, false}, {usual, 2, 28000, 0, false}, {folded, 1, 26000, 0, false},
		{thorough, 2, 8000, 28, false}, {ofParts, 2, 30000, 0, false},
	}
	rest = []try{
		{folded, 3, 25000, 0, true}, {thorough, 2, 3000, 8, false}, {folded, 1, 1000, 8, false}, {usual, 1, 35000, 0, true},
		{folded, 2, 90000, 0, true}, {usual, 2, 50000, 0, false}, {thorough, 3, 40000, 0, false}, {thorough, 1, 3000, 0, false},
		{thorough, 1, 75000, 8, false}, {thorough, 2, 50000, 12, false}, {thorough, 2, 60000, 0, true}, {sealed, 2, 60000, 0, true},
		{usual, 4, 30000, 0, true},
	}
	// library is for claims that may take many times the limit, which only the library
	// has. Most of them need one long turn, and some a longer one, in which the kernel
	// can compute for longer too.
	library = []try{
		{folded, 1, 25000, 16, false}, {thorough, 2, 25000, 28, false}, {usual, 1, 80000, 0, false}, {plainOnly, 1, 250000, 0, true},
		{folded, 2, 80000, 40, true}, {folded, 2, 80000, 0, true}, {usual, 2, 250000, 0, true}, {thorough, 1, 80000, 0, false},
		{thorough, 3, 250000, 0, true}, {usual, 1, 250000, 0, true}, {usual, 3, 250000, 0, true}, {thorough, 1, 250000, 0, true},
		{thorough, 2, 250000, 0, true}, {thorough, 4, 250000, 0, true}, {usual, 4, 250000, 0, true}, {sealed, 2, 80000, 0, false},
		{folded, 1, 1500000, 0, true}, {plainOnly, 1, 1000000, 0, true}, {usual, 2, 1000000, 0, true}, {folded, 2, 1000000, 0, true}, {thorough, 3, 1000000, 0, true},
		{usual, 1, 1000000, 0, true}, {thorough, 2, 1000000, 0, true},
	}
	glance       = []try{{folded, 1, 1000, 0, false}, {usual, 2, 2000, 0, false}}
	briefly      = []try{{folded, 1, 4000, 0, false}, {usual, 2, 6000, 0, false}}
	fromGoalSoon = []try{{outward, 4, 3000, 1, false}, {outward, 1, 4000, 8, false}, {outward, 3, 6000, 8, false}}
	fromGoal     = []try{{outward, 4, 16000, 1, false}, {outward, 1, 4000, 8, false}, {outward, 3, 16000, 8, false}}
	fromGoalFar  = []try{{outward, 1, 4000, 0, false}, {outward, 3, 16000, 0, false}}
	joined       = []try{{usual, 2, 45000, 0, false}, {folded, 1, 8000, 0, false}}
	joinedBy     = []try{{eagerly, 1, 25000, 0, false}, {withHelpers, 2, 12000, 0, false}}
	first        = []try{{eagerly, 1, 6000, 0, false}, {withHelpers, 2, 12000, 0, false}, {eagerWithLaws, 1, 6000, 12, false}}
	ofTables     = []try{{withLaws, 2, 34000, 0, false}}
	madeAgain    = []try{{folded, 1, 4000, 0, false}}
	helped       = []try{{eagerly, 1, 25000, 0, false}, {eagerly, 2, 25000, 12, false}, {withHelpers, 2, 25000, 0, false}}
)

// AtOnce finds nine of ten proofs in few steps.
func AtOnce(env *kernel.Env, sq kernel.Sequent, e *Effort) *kernel.Step {
	return newNotes(e.Memory.at(env)).schedule(env, sq, atOnce, e)
}

// FromGoal looks at the goal and what stands nearest to it, and takes apart only what that leads
// to. So a small claim is found however much is known around it.
func FromGoal(env *kernel.Env, sq kernel.Sequent, e *Effort) *kernel.Step {
	n := newNotes(e.Memory.at(env))
	n.joins = true
	return n.schedule(env, sq, fromGoal, e)
}

// manyFacts is from where on a step costs so much that a search in vain is what takes the time.
const manyFacts = 100

// FromGoalSoon gives up earlier than FromGoal where much is known. Nearly all that is found
// there takes few steps.
func FromGoalSoon(env *kernel.Env, sq kernel.Sequent, e *Effort) *kernel.Step {
	if len(sq.Hyps) < manyFacts {
		return FromGoal(env, sq, e)
	}
	n := newNotes(e.Memory.at(env))
	n.joins = true
	return n.schedule(env, sq, fromGoalSoon, e)
}

// FromGoalAgain is FromGoal for the claims for which FromGoalSoon gave up earlier.
func FromGoalAgain(env *kernel.Env, sq kernel.Sequent, e *Effort) *kernel.Step {
	if len(sq.Hyps) < manyFacts {
		return nil
	}
	return FromGoal(env, sq, e)
}

// Computed proves a claim without variables by its value, however long that takes to compute
// within what is left. It searches for nothing, and so gives up soon where that does not tell.
func Computed(env *kernel.Env, sq kernel.Sequent, e *Effort) *kernel.Step {
	if len(sq.Goal.Free()) > 0 {
		return nil
	}
	c := computes(env, sq.Goal, min(max(e.Left/mostForValue, 1)*stepsPerEffort, kernel.MaxSteps))
	cost := c.took / stepsPerEffort
	if f := c.fact; f == nil || f.Key() != sq.Goal.Key() {
		e.Left -= cost
		return nil
	}
	own := &Effort{Left: e.Left, Unfolded: e.Unfolded, Memory: e.Memory} // which has not tried this in vain with less
	p := newNotes(e.Memory.at(env)).schedule(env, sq, []try{{folded, 1, 1000 + 2*mostForValue*cost, min(1, len(sq.Hyps)/2), true}}, own)
	e.Left = own.Left
	return p
}

// FromGoalFar is FromGoal with all that is known, where that is not only what stands nearest.
func FromGoalFar(env *kernel.Env, sq kernel.Sequent, e *Effort) *kernel.Step {
	n := newNotes(e.Memory.at(env))
	n.joins = true
	return n.schedule(env, sq, fromGoalFar, e)
}

// Soon searches after AtOnce in the ways that are enough for nearly all claims that hold.
func Soon(env *kernel.Env, sq kernel.Sequent, e *Effort) *kernel.Step {
	return newNotes(e.Memory.at(env)).schedule(env, sq, soon, e)
}

// Joined searches with what follows from how lists are put together, and gives up at once if no
// two of them have the same parts.
func Joined(env *kernel.Env, sq kernel.Sequent, e *Effort) *kernel.Step {
	n, own := newNotes(e.Memory.at(env)), &Effort{Left: e.Left, Unfolded: e.Unfolded, Memory: e.Memory}
	n.joins = true
	p := n.schedule(env, sq, joined, own)
	e.Left, e.joins = own.Left, !n.quit
	return p
}

// HelpedJoined goes on with the helpers if Joined has found such lists.
func HelpedJoined(env *kernel.Env, sq kernel.Sequent, by []*Helper, e *Effort) *kernel.Step {
	if !e.joins {
		return nil
	}
	n, own := with(env, by, e), &Effort{Left: e.Left, Unfolded: e.Unfolded, Memory: e.Memory}
	n.joins = true
	p := n.schedule(env, sq, joinedBy, own)
	e.Left = own.Left
	return p
}

// Briefly gives up long before Soon does.
func Briefly(env *kernel.Env, sq kernel.Sequent, e *Effort) *kernel.Step {
	return newNotes(e.Memory.at(env)).schedule(env, sq, briefly, e)
}

// Rest searches in the ways that are left after Soon.
func Rest(env *kernel.Env, sq kernel.Sequent, e *Effort) *kernel.Step {
	if e.again && !e.long { // what may take long has its numbers from ways without this
		n, own := newNotes(e.Memory.at(env)), &Effort{Left: e.Left, Unfolded: e.Unfolded, Memory: e.Memory}
		n.again = true
		p := n.schedule(env, sq, madeAgain, own)
		if e.Left = own.Left; p != nil {
			return p
		}
	}
	n := newNotes(e.Memory.at(env))
	p := n.schedule(env, sq, rest, e)
	if p == nil && e.long {
		p = n.schedule(env, sq, library, e)
	}
	return p
}

// Glance gives up at once on what is not plain.
func Glance(env *kernel.Env, sq kernel.Sequent, e *Effort) *kernel.Step {
	one := &Effort{Left: e.Left, Memory: e.Memory}
	p := newNotes(e.Memory.at(env)).schedule(env, sq, glance, one)
	e.Left = one.Left
	return p
}

// GlanceFirst is Glance for a claim for which other ways are tried after it, which then know what is
// of no use.
func GlanceFirst(env *kernel.Env, sq kernel.Sequent, e *Effort) *kernel.Step {
	return newNotes(e.Memory.at(env)).schedule(env, sq, glance, e)
}

// Prove searches in all ways that need no helpers.
func Prove(env *kernel.Env, sq kernel.Sequent) *kernel.Step {
	n, e := newNotes(newSaid()), NewEffort(Limit)
	return n.schedule(env, sq, slices.Concat(atOnce, soon, rest), e)
}

// HelpedSoon searches with lemmas that no step names, and gives up at once. It
// finds two of three proofs that Helped finds.
func HelpedSoon(env *kernel.Env, sq kernel.Sequent, by []*Helper, e *Effort) *kernel.Step {
	return with(env, by, e).schedule(env, sq, first, e)
}

// HelpedWithTables goes on with the helpers if a law of Map or Set says something of the
// claim. It tells in one step what else takes many, so this comes before all other ways.
func HelpedWithTables(env *kernel.Env, sq kernel.Sequent, by []*Helper, e *Effort) *kernel.Step {
	if !e.ofTable {
		return nil
	}
	return with(env, by, e).schedule(env, sq, ofTables, e)
}

// Helped does what mostly helps after HelpedSoon.
func Helped(env *kernel.Env, sq kernel.Sequent, by []*Helper, e *Effort) *kernel.Step {
	return with(env, by, e).schedule(env, sq, helped, e)
}

func with(env *kernel.Env, by []*Helper, e *Effort) *notes {
	n := newNotes(e.Memory.at(env))
	n.helpers = by
	return n
}

func (n *notes) schedule(env *kernel.Env, sq kernel.Sequent, tries []try, e *Effort) *kernel.Step {
	n.unfolded = e.Unfolded
	if e.ended == nil {
		e.ended = map[mode]int{}
	}
	if !n.plain(sq.Goal) {
		e.ended[plainOnly] = 0
	}
	for _, t := range tries {
		if e.Left <= 0 {
			return nil
		}
		// Few facts are soon looked at, but what a law of Map or Set tells of them leads to more.
		ofTable := t.mode >= withLaws && t.near > 0 && slices.ContainsFunc(n.helpers, func(h *Helper) bool { return h.Foreign && h.OfTable && h.about(sq.Goal) })
		if t.mode >= withLaws && 2*t.near > len(sq.Hyps) && !ofTable {
			t.near, t.effort = 0, t.effort/6
		}
		if t.mode == outward && 2*t.near > len(sq.Hyps) {
			t.near = 0
		}
		if limit, ok := e.ended[t.mode]; ok && t.limit >= limit || 2*t.near > len(sq.Hyps) && !ofTable ||
			slices.Contains(e.done, try{t.mode, t.limit, 0, t.near, t.patient}) {
			continue
		}
		if t.mode == ofParts && !joinsLists(env, sq.Goal) {
			continue
		}
		if t.mode >= withHelpers && !slices.ContainsFunc(n.helpers, func(h *Helper) bool {
			return h.Foreign == (t.mode >= withLaws) && (!h.Foreign || h.about(sq.Goal))
		}) {
			continue // no helper is of this kind, or no law about what the claim says
		}
		t.effort = min(t.effort, e.Left)
		p, more, cut, used := attempt(env, sq, n, t)
		if t.mode >= withHelpers {
			e.ofTable = e.ofTable || n.ofTable
		}
		e.again = e.again || n.sawAgain
		if e.Left -= used; p != nil || n.quit {
			return p
		}
		if !more && t.near == 0 {
			e.ended[t.mode] = t.limit
		}
		if used < t.effort { // it saw all that it may see, so more effort is of no use
			e.done = append(e.done, try{t.mode, t.limit, 0, t.near, t.patient})
			if !cut { // and patience of none either
				e.done = append(e.done, try{t.mode, t.limit, 0, t.near, true})
			}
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
	// outward takes apart what the goal speaks of, however deep it is in it, and then what that
	// leads to. Of the facts around it takes only what they say.
	outward
	// sealed takes apart no def at all: what defs promise is often enough.
	sealed
	// thorough also finds that products of equal factors are equal and looks
	// for elements of joined lists and of parts of lists, and computes calls that could be unfolded
	// just as well. This matters seldom and takes effort away from other steps.
	thorough
	// ofParts is usual with the lemmas of defs that say something of a whole list, for a goal
	// that says so of lists that are joined.
	ofParts
	// withHelpers is usual with the helpers, and eagerly also uses them where
	// what they require is not known to hold.
	withHelpers
	eagerly
	// withLaws and eagerWithLaws have the laws of other modules as helpers too. These are
	// many, so what the lemmas of the module itself can do is tried first.
	withLaws
	eagerWithLaws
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

func newSearch(env *kernel.Env, n *notes, t try) *search {
	limit, m, effort := t.limit, t.mode, t.effort
	return &search{
		env: env, notes: n, scope: map[int]*kernel.Term{}, gens: map[int]int{}, byKey: map[int]int{},
		termSeen: map[int]bool{}, closed: map[int]bool{}, lemmas: map[string]bool{},
		arith: newSimplex(), eq: newClasses(), out: map[int]bool{}, nonlinear: map[int]known{}, needed: map[int]bool{}, computed: map[int]bool{}, values: map[int]computed{}, patient: t.patient, limit: limit, budget: effort, given: map[[3]int]bool{}, reads: map[[2]int]*kernel.Term{}, placesRead: map[int][]*kernel.Term{}, solved: map[solving]*kernel.Term{}, comparisons: map[int][]comparison{}, apart: map[[2]int]int{}, thorough: m == thorough, splits: m == ofParts, folded: m == folded || m == sealed || m == outward, outward: m == outward,
	}
}

// attempt also says whether a higher limit or more effort could make a
// difference, whether patience could, and how much it spent.
func attempt(env *kernel.Env, sq kernel.Sequent, n *notes, t try) (step *kernel.Step, more, cut bool, used int) {
	m, effort := t.mode, t.effort
	s := newSearch(env, n, t)
	n.quit = false
	if s.outward {
		s.goal = map[int]bool{}
		s.leadsTo(sq.Goal)
		s.partOf(sq.Goal)
	}
	s.helping, s.eager, s.laws = m >= withHelpers, m == eagerly || m == eagerWithLaws, m >= withLaws
	if m == folded {
		s.goal = map[int]bool{sq.Goal.Key(): true}
		for _, a := range sq.Goal.Args {
			s.goal[a.Key()] = true
			if n.lone {
				s.speaksOf(a)
			}
		}
	}
	s.ofLists = has(sq.Goal, func(t *kernel.Term) bool {
		return t.Op == kernel.OpAt || t.Op == kernel.OpEq && t.Args[0].Sort.Elem() != ""
	})
	if s.splits {
		s.sought = map[string]bool{}
		has(sq.Goal, func(t *kernel.Term) bool {
			if t.Op == kernel.OpApp {
				s.sought[t.Name] = true
			}
			return false
		})
	}
	s.asked = map[int]bool{sq.Goal.Key(): true}
	for _, a := range sq.Goal.Args {
		s.asked[a.Key()] = true
	}
	as := sq.Assumptions()
	s.next = len(as)
	order := n.order(env, as, t.near)
	if m >= withLaws && t.near > 0 {
		order = withOrigins(as, order)
	}
	if m == ofParts && t.near > 0 {
		if order = aboutParts(env, as, t.near); order == nil {
			return nil, false, false, 0
		}
	}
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
	// To know a fact costs something too, though it may be of no use.
	used = min(effort, max(1, len(order)/FactsPerStep+effort-s.budget+s.looks/7+s.arith.work/160))
	if end == nil {
		return nil, s.held || s.budget <= 0, s.cut, used
	}
	return s.wrap(0, end).step, false, false, used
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
	if step.Rule == kernel.Unfold && s.unfolded != nil {
		s.unfolded[step.Terms[0].Name]++
	}
	s.budget -= 5
	step.Out = s.next
	s.next += len(facts)
	s.steps = append(s.steps, pending{step, len(facts), nil})
	if s.outward && step.Rule == kernel.Unfold || s.written && step.Rule == kernel.Skolem {
		for _, f := range facts {
			s.leadsTo(f)
			// A value that is there for each other one leads to the next one without end.
			if gen <= 1 {
				s.speaks(f)
			}
		}
	}
	if s.written && step.Rule == kernel.Unfold && s.claimed[step.Terms[0].Key()] {
		s.claims(meaning(step.Terms[0], facts[0]))
	}
	if s.close && step.Rule == kernel.Unfold && s.spoken[step.Terms[0].Key()] {
		s.alsoCuts(meaning(step.Terms[0], facts[0]))
	}
	if s.written && step.Rule == kernel.ListDiffer {
		was := s.byPlace
		s.byPlace = true
		s.undo = append(s.undo, func() { s.byPlace = was })
		s.claims(facts[0])
	}
	if s.written && len(facts) == 1 && (step.Rule == kernel.Unfold || step.Rule == kernel.Known) {
		s.sumsUp(step.Terms[0], facts[0])
	}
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
	if s.outward {
		s.alsoSaid(f)
	}
	if s.written {
		s.joinTruths(f)
	}
	if s.close {
		s.takesFurther(f, gen)
	}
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
	if !s.joins || !twoValues(f) {
		if r := s.collect(f, gen); r != nil {
			return r
		}
	}
	if b := s.bound(f); b != nil {
		for _, t := range s.multiplied(b, gen) {
			if s.thorough || s.written {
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
	if s.written && f.Op == kernel.OpEq && f.Args[0].Sort == kernel.Int && len(s.scalesIn(f)) > 0 {
		s.scaled = append(s.scaled, id)
		s.undo = append(s.undo, func() { s.scaled = s.scaled[:len(s.scaled)-1] })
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
		w := kernel.Var(s.unused("sk"), inner.Args[0].Sort)
		if s.written && s.claimed[inner.Key()] {
			was := s.ranges
			s.ranges = append(was[:len(was):len(was)], ranged{w, inner})
			s.undo = append(s.undo, func() { s.ranges = was })
			s.claimsWithin(s.not(inner.Args[1].Subst(map[string]*kernel.Term{inner.Args[0].Name: w})), map[int]bool{})
		}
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
	_, r := s.collectNew(t, gen, &walk{})
	return r
}

const (
	// mostAgain is how much it counts at most to come by a term again. Few cost as much.
	mostAgain = 1000
	// shortWalk is how many parts are looked at before any are remembered. Most terms have
	// fewer, and to remember these takes longer than to go through some of them again.
	shortWalk = 200
)

// walk is a way through a term. been has what the parts that it has been through count.
type walk struct {
	looks int
	been  map[*kernel.Term]int
}

// collectNew passes by what it has been through. Terms that are seen say so themselves, and
// sums, conditions and what a quantifier speaks of do not. To come by one of these again counts
// as if it were gone through again, so nothing but a deep term changes the course of a search.
// It says how much that is.
func (s *search) collectNew(t *kernel.Term, gen int, w *walk) (again int, end *result) {
	s.looks++
	w.looks++
	atom := t.Sort != kernel.Bool || t.Op == kernel.OpApp || t.Op == kernel.OpAt || t.Op == kernel.OpField
	if atom && s.termSeen[t.Key()] {
		return 1, nil // its parts have been seen too
	}
	if n := w.been[t]; n > 0 {
		s.looks += n - 1
		return n, nil
	}
	if atom && len(t.Free()) == 0 {
		if done, r := s.compute(t, gen); done {
			return 1, r
		}
	}
	if inFull(t) {
		return 1, s.see(t, gen) // all that anyone asks of it can be computed
	}
	parts := t.Args
	if s.joins && t.Op == kernel.OpIte && t.Closed() {
		parts = parts[:1]
	}
	again = 1
	for _, a := range parts {
		n, r := s.collectNew(a, gen, w)
		if r != nil {
			return 1, r
		}
		again += n
	}
	if atom && t.Closed() && t.Op != kernel.OpNum && t.Op != kernel.OpAdd && t.Op != kernel.OpMul {
		return 1, s.see(t, gen)
	}
	again = min(again, mostAgain)
	if len(parts) > 0 && w.looks > shortWalk {
		if w.been == nil {
			w.been = map[*kernel.Term]int{}
		}
		w.been[t] = again
	}
	return again, nil
}

// speaksOf has the calls that a truth is put together from unfolded, however deep they are.
func (s *search) speaksOf(t *kernel.Term) {
	s.goal[t.Key()] = true
	if t.Op == kernel.OpAnd || t.Op == kernel.OpOr || t.Op == kernel.OpNot {
		for _, a := range t.Args {
			s.speaksOf(a)
		}
	}
}

// leadsTo has the calls in t taken apart when they come up.
func (s *search) leadsTo(t *kernel.Term) {
	has(t, func(t *kernel.Term) bool {
		if key := t.Key(); t.Op == kernel.OpApp && !s.goal[key] {
			s.goal[key] = true
			s.undo = append(s.undo, func() { delete(s.goal, key) })
		}
		return false
	})
}

// alsoSaid has a call taken apart as well if a fact says that it holds when one does that the
// goal leads to.
func (s *search) alsoSaid(f *kernel.Term) {
	a, b, ok := bothOrNone(f)
	if !ok || a.Op != kernel.OpApp || b.Op != kernel.OpApp {
		return
	}
	if s.goal[a.Key()] || s.goal[b.Key()] {
		s.leadsTo(a)
		s.leadsTo(b)
	}
}

// bothOrNone gives the two truths that f says are the same.
func bothOrNone(f *kernel.Term) (a, b *kernel.Term, ok bool) {
	if f.Op != kernel.OpOr || len(f.Args) != 2 || f.Args[0].Op != kernel.OpAnd || len(f.Args[0].Args) != 2 {
		return nil, nil, false
	}
	a, b = f.Args[0].Args[0], f.Args[0].Args[1]
	return a, b, kernel.Iff(a, b).Key() == f.Key()
}

// partOf looks for what the goal says the size of. That a part is smaller follows from what is
// said of the values that it is in, so the defs that give this are taken apart as well.
func (s *search) partOf(goal *kernel.Term) {
	s.around = map[int]bool{}
	has(goal, func(t *kernel.Term) bool {
		if t.Op == kernel.OpRank {
			has(t, func(t *kernel.Term) bool {
				if t.Op == kernel.OpField || t.Op == kernel.OpAt {
					s.around[t.Args[0].Key()] = true
				}
				return false
			})
		}
		return false
	})
}

// isAround says that a call is about such a value.
func (s *search) isAround(t *kernel.Term) bool {
	return s.outward && slices.ContainsFunc(t.Args, func(a *kernel.Term) bool {
		return a.Op != kernel.OpVar && s.around[a.Key()]
	})
}

// twoValues says that a fact gives the two values that a term may have. What is said in one
// of them is of no use until it is known that the term has this one.
func twoValues(f *kernel.Term) bool {
	if f.Op != kernel.OpOr || len(f.Args) != 2 || f.Args[0].Op != kernel.OpAnd || len(f.Args[0].Args) != 2 {
		return false
	}
	is := f.Args[0].Args[1]
	return is.Op == kernel.OpEq && is.Args[0].Op == kernel.OpIte && is.Args[0].Args[0].Key() == f.Args[0].Args[0].Key()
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
	if !s.refutes.ask(s, f, s.contradicts) {
		return false
	}
	s.out[key] = true
	s.undo = append(s.undo, func() { delete(s.out, key) })
	return true
}

// mayHold says that the assignment at hand meets a bound. One that is left from a contradiction, or
// from before the last facts, tells nothing, and which it is depends on what was asked before. The
// other searches count their steps, and these would be others.
func (s *search) mayHold(b *kernel.Bound) bool {
	return (s.arith.feasible || !s.written) && s.arith.holds(b)
}

func (s *search) contradicts(f *kernel.Term) bool {
	s.looks++
	if f.Op == kernel.OpFalse {
		return true
	}
	if _, ok := s.byKey[s.not(f).Key()]; ok {
		return true
	}
	if s.written && f.Op == kernel.OpEq && (s.differs(f.Args[0], f.Args[1]) || s.tagged && (s.otherCase(f.Args[0], f.Args[1]) || s.otherCase(f.Args[1], f.Args[0]))) {
		return true
	}
	if b := s.bound(f); b != nil {
		if s.mayHold(b) || s.arith.meets(b) {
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
	if s.written && s.sameTruths(f) {
		return true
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
	return s.satisfies.ask(s, f, s.meets)
}

func (s *search) meets(f *kernel.Term) bool {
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

// answers has what was said of the conditions within one that is asked for, as long as that takes.
// They may share their parts, and then there are far fewer of them than places where they stand.
type answers struct {
	within, asked int
	of            map[int]answer
}

type answer struct {
	is          bool
	looks, work int
}

// ask counts what is asked for again as if it were looked at again, so that nothing but a deep
// condition changes the course of a search.
func (a *answers) ask(s *search, f *kernel.Term, is func(*kernel.Term) bool) bool {
	if of := f; of.Op != kernel.OpAnd && of.Op != kernel.OpOr {
		if of.Op != kernel.OpNot || of.Args[0].Op != kernel.OpAnd && of.Args[0].Op != kernel.OpOr {
			return is(f)
		}
	}
	if a.within == 0 {
		a.asked = 0
		clear(a.of) // more may be known now
	}
	a.asked++
	remembers := a.asked > shortWalk
	if old, ok := a.of[f.Key()]; remembers && ok {
		s.looks, s.arith.work = s.looks+old.looks, s.arith.work+old.work
		return old.is
	}
	looks, work := s.looks, s.arith.work
	a.within++
	out := is(f)
	if a.within--; remembers {
		if a.of == nil {
			a.of = map[int]answer{}
		}
		a.of[f.Key()] = answer{out, min(s.looks-looks, mostAgain), min(s.arith.work-work, mostAgain)}
	}
	return out
}

func (s *search) run() *result {
	mark := len(s.steps)
	for s.budget > 0 && !s.quit {
		s.arith.left = s.budget * 100
		if why := s.arith.check(); why != nil {
			return s.wrap(mark, linearLeaf(why))
		}
		s.budget -= s.arith.work/160 + s.looks/7
		s.arith.work, s.looks = 0, 0
		best, bestOpen, settled := -1, 0, false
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
				best, settled = id, true
				break
			}
			if s.outward && twoValues(s.scope[id]) {
				open = 0 // what a call gives settles more than where an element stands
			}
			if (!met || open == 0) && (best < 0 || open < bestOpen) {
				best, bestOpen = id, open
			}
		}
		if best >= 0 && settled {
			return s.wrapOrNil(mark, s.split(best))
		}
		if s.joins {
			if added, end := s.byParts(); end != nil {
				return s.wrap(mark, end)
			} else if added {
				continue
			}
			if added, end := s.byTag(); end != nil {
				return s.wrap(mark, end)
			} else if added {
				continue
			}
		}
		if added, end := s.madeAgain(); end != nil {
			return s.wrap(mark, end)
		} else if added {
			continue
		}
		if s.splits {
			if added, end := s.byNothing(); end != nil {
				return s.wrap(mark, end)
			} else if added {
				continue
			}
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
		if s.joins {
			if added, end := s.samePlaces(); end != nil {
				return s.wrap(mark, end)
			} else if added {
				continue
			}
			if s.quit = !s.matched && !s.folded; s.quit {
				return nil
			}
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
			if added, end := s.sameRests(); end != nil {
				return s.wrap(mark, end)
			} else if added {
				continue
			}
			if best = s.signs(); best < 0 {
				if added, end := s.sameProducts(); end != nil {
					return s.wrap(mark, end)
				} else if added {
					continue
				}
				if added, end := s.inEqualSlices(); end != nil {
					return s.wrap(mark, end)
				} else if added {
					continue
				}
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
			if was := s.path; s.stuck != nil {
				s.path = append(was[:len(was):len(was)], c)
				s.undo = append(s.undo, func() { s.path = was })
			}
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
// gives nil.
func (s *search) branch(begin func() *result) *result {
	return s.aside(func() *result {
		if r := begin(); r != nil {
			return r
		}
		if s.written {
			return s.decide()
		}
		return s.run()
	})
}

// aside gives what comes of some steps. What was known before them is known again afterwards.
func (s *search) aside(goes func() *result) *result {
	mark, arith, steps := len(s.undo), s.arith.mark(), len(s.steps)
	r := goes()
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
