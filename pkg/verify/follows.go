package verify

import (
	"maps"
	"slices"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/kernel"
	"github.com/saru-lang/saru/pkg/prover"
)

// What holds at the head of a loop is mostly what is claimed after it, said of the part that is
// done: where result == longest(paths, len(paths)) has to be shown, a loop over paths keeps to
// best == longest(paths, i). So the claims that follow a loop, and those within it, are read as
// questions about its head. Those that hold ahead of the loop and that a round keeps are
// invariants like any other, which the kernel is shown, so nothing rests on how they are found.
//
// Most questions have no as an answer, and those cost the most. So they are asked briefly first, only
// for the claims that need a search and in ways that take few steps, and that is enough for nine of
// ten functions. Only for the others is all asked that the claims say, with ten times the patience.

const (
	// followsLimit is how many steps one such question may take.
	followsLimit = 3000
	// patientLimit is how many steps go into questions that take ten times as many.
	patientLimit = 300000
	// listingLimit is how many it may take to find out which cases a claim is about.
	listingLimit = 150000
	// mostListed is how many claims are listed at a time. Where many ways lead on from a loop,
	// each is gone to its end, and those after so many tell little more.
	mostListed = 400
	// briefLimit is how many steps a question may take in a brief search that is only of use if it
	// is plain, and briefCalls how many a claim about what functions give may take beyond the others.
	briefLimit = 1000
	briefCalls = 8000
	// mostFollows is how many questions are asked about a loop.
	mostFollows = 60
	// mostParts is how many parts such a question has at most.
	mostParts = 100
	// mostWritten is how many parts a claim has at most that is taken apart for questions.
	mostWritten = 2000
)

// enough ends a listing run.
type enough struct{}

// claimed runs something and gives the goals of the claims that it states. Neither these nor
// anything else that it leaves behind is there afterwards, but for the steps that it took.
func (g *gen) claimed(run func()) (asked []question) {
	was, found, by := *g, g.loops.found, g.loops.by
	g.out, g.bound, g.ranges = nil, maps.Clone(g.bound), maps.Clone(g.ranges)
	g.loops.depth++
	g.loops.asking++
	func() {
		defer func() {
			if why := recover(); why != nil && why != (enough{}) {
				panic(why)
			}
		}()
		run()
	}()
	g.loops.asking--
	g.loops.depth--
	for _, o := range slices.Concat(g.loops.found[len(found):], g.out) {
		// What a loop around this one keeps to is no claim of the function.
		if l := g.loops; l.asks != nil && o.What != "" && !l.asks[o.Pos] {
			continue
		}
		asked = append(asked, question{o.Sequent.Hyps, o.Sequent.Goal})
	}
	*g, g.loops.found, g.loops.by = was, found, by
	return asked
}

// follows adds to the conditions of a loop what the claims after it and within it ask of its head.
func (r *ranging) follows(changed map[string]bool, head heads, rest func(*state)) []guess {
	g := r.gen
	defer func(n int) { g.count = n }(g.count)
	eachAssigned(r.loop.Then, func(name string) {
		if !slices.Contains(r.names, name) {
			r.names = append(r.names, name)
		}
	})
	asked := r.listed(head, rest)
	for _, n := range slices.Sorted(maps.Keys(r.at)) { // calls change what nothing is assigned to, such as effects
		was, v := r.start.env[n], r.at[n]
		if was != nil && was.Key() != v.Key() && !slices.Contains(r.names, n) {
			r.names = append(r.names, n)
		}
	}
	c := r.candidates(changed)
	c.ofCounters()
	for _, goal := range c.goals(asked) {
		c.of(goal)
	}
	return c.out
}

// listed gives the claims after a loop and those of one round of it.
func (r *ranging) listed(head heads, rest func(*state)) []question {
	g, s := r.gen, r.loop
	var body, after *state
	asked := g.claimed(func() {
		var at *state
		at, body, after = head(nil)
		r.at = at.env
	})
	g.count += 1000 // so that no name in what follows is one of those
	if !s.Expr.Endless() {
		asked = append(asked, g.claimed(func() { rest(after) })...)
	}
	return append(asked, g.claimed(func() {
		g.rounds = append(g.rounds[:len(g.rounds):len(g.rounds)], round{func(*state) {}, rest})
		g.block(s.Then, body, func(*state) {})
	})...)
}

// showsAt says whether a claim about the head of a loop has a proof that is not long, or, if it
// is patient and the claim is about what functions give, one that takes ten times as long.
func (g *gen) showsAt(hyps []*kernel.Term, goal *kernel.Term, patient bool) bool {
	sq := kernel.Sequent{Hyps: hyps, Goal: goal}
	if g.loops.credulous || g.loops.showed(sq) {
		return true
	}
	proof := g.looks(sq, patient)
	if proof != nil {
		g.loops.shows(sq, proof)
	}
	return proof != nil
}

// looks gives that proof, or nil.
func (g *gen) looks(sq kernel.Sequent, patient bool) *kernel.Step {
	e, calls := g.asking(), ofCalls(sq.Goal)
	in := func(env *kernel.Env, limit int, ways ...looking) *kernel.Step {
		for _, how := range ways {
			if p := g.finds(e, limit, func(e *prover.Effort) *kernel.Step { return how(env, sq, e) }); p != nil {
				return p
			}
		}
		return nil
	}
	proof := in(g.env, followsLimit, prover.GlanceFirst)
	switch {
	case proof != nil:
		return proof
	case g.loops.brief() && !patient: // ahead of a loop, what does not hold plainly mostly does not hold
		if calls {
			proof = in(g.env, followsLimit, prover.FromGoalSoon)
		}
		return proof
	case g.loops.brief():
		if proof = in(g.env, followsLimit, brieflyShown...); proof == nil && calls {
			proof = in(g.env, briefCalls, prover.Soon)
		}
		return proof
	}
	if proof = in(g.env, followsLimit, plainlyShown...); proof != nil || !calls {
		return proof
	}
	helped := func(limit int) *kernel.Step {
		h := g.loops.help
		if h == nil {
			return nil
		}
		return in(h.env, limit, func(env *kernel.Env, sq kernel.Sequent, e *prover.Effort) *kernel.Step {
			return prover.HelpedSoon(env, sq, h.by, e)
		})
	}
	if !patient { // ahead of a loop little is to be computed, and most that is asked does not hold
		return helped(followsLimit)
	}
	if g.loops.patient <= 0 {
		return nil
	}
	defer func(left int) { g.loops.patient -= left - g.loops.effort.Left }(g.loops.effort.Left)
	if proof = in(g.env, 10*followsLimit, plainlyShown...); proof == nil {
		proof = helped(10 * followsLimit)
	}
	return proof
}

type looking = func(*kernel.Env, kernel.Sequent, *prover.Effort) *kernel.Step

// plainlyShown has the ways in which such a question is looked at, and brieflyShown those that most
// proofs are found in.
var (
	plainlyShown = []looking{prover.AtOnce, prover.FromGoalSoon, prover.FromGoalFar, prover.Soon}
	brieflyShown = plainlyShown[:3]
)

// shows notes which facts a proof took, and showed says whether what is known has all that an earlier
// one took. Whenever something was found not to hold at the head of a loop, all else is asked again
// with less that is known, and most of it did not need that.
func (l *loops) shows(sq kernel.Sequent, proof *kernel.Step) {
	facts := map[int]bool{}
	note := func(h int) {
		if 0 <= h && h < len(sq.Hyps) { // below 0 is none, and those after them follow in the proof
			facts[sq.Hyps[h].Key()] = true
		}
	}
	var in func(s *kernel.Step)
	in = func(s *kernel.Step) {
		for _, h := range s.Hyps {
			note(h)
		}
		for _, c := range s.Coefs {
			note(c.Hyp)
		}
		for _, next := range s.Next {
			in(next)
		}
	}
	in(proof)
	l.took[sq.Goal.Key()] = append(l.took[sq.Goal.Key()], facts)
}

func (l *loops) showed(sq kernel.Sequent) bool {
	earlier := l.took[sq.Goal.Key()]
	if len(earlier) == 0 {
		return false
	}
	known := map[int]bool{}
	for _, h := range sq.Hyps {
		known[h.Key()] = true
	}
	return slices.ContainsFunc(earlier, func(facts map[int]bool) bool {
		for f := range facts {
			if !known[f] {
				return false
			}
		}
		return true
	})
}

// ofCalls says that a claim is an equation about what functions give, which may take a while.
func ofCalls(f *kernel.Term) bool {
	if f.Op != kernel.OpEq && f.Op != kernel.OpOr && (f.Op != kernel.OpAnd || !slices.ContainsFunc(f.Args, func(a *kernel.Term) bool { return a.Op == kernel.OpApp })) {
		return false
	}
	if f.Op == kernel.OpOr {
		return slices.ContainsFunc(f.Args, ofCalls)
	}
	calls := false
	f.Calls(func(string) { calls = true })
	return calls
}

func (g *gen) showsWithin(sq kernel.Sequent, e *prover.Effort, limit int) bool {
	return slices.ContainsFunc(plainlyShown, func(how looking) bool {
		return g.finds(e, limit, func(e *prover.Effort) *kernel.Step { return how(g.env, sq, e) }) != nil
	})
}

// asking gives an effort for one question, which learns from way to way what is of no use.
func (g *gen) asking() *prover.Effort {
	e := prover.NewEffort(0)
	e.Memory = &g.loops.memory
	return e
}

// finds runs a search with a limit and with what is left for all of them.
func (g *gen) finds(e *prover.Effort, limit int, search func(*prover.Effort) *kernel.Step) *kernel.Step {
	most := min(limit, g.loops.effort.Left)
	if most <= 0 {
		return nil
	}
	e.Left = most
	found := search(e)
	g.loops.effort.Left -= most - max(e.Left, 0)
	return found
}

func hasLoop(b []*core.Stmt) bool {
	return slices.ContainsFunc(b, func(s *core.Stmt) bool {
		return s.Kind == core.While || hasLoop(s.Then) || hasLoop(s.Else) || slices.ContainsFunc(s.Arms, func(a *core.Arm) bool { return hasLoop(a.Body) })
	})
}

// without leaves out the ranges of loops for which the searches that count find no proof. If
// there are any, what it gives has the others and is to be stated again.
func (j *job) without(l *loops, from *way) *loops {
	bad := map[[2]int]bool{}
	var shown []*claim
	if j.opt.Credulous {
		return l
	}
	for k, o := range l.found {
		if bad[l.by[k]] {
			continue
		}
		o.from = from
		settleAll(o.Env, o.all())
		c := j.claim(o, prover.Limit)
		c.ofLoop, shown = true, append(shown, c)
		for _, how := range []search{byRules, atOnce, fromGoal, fromGoalFar, soon, helpedSoon} {
			if err := j.settle(c, how); err != nil || c.proved {
				break
			}
		}
		if !c.proved {
			bad[l.by[k]] = true
		}
	}
	if len(bad) == 0 {
		l.shown = shown
		return l
	}
	out := *l
	out.given, out.list = true, make([][]guess, len(l.list))
	for n, some := range l.list {
		for i, x := range some {
			if !bad[[2]int{n, i}] {
				out.list[n] = append(out.list[n], x)
			}
		}
	}
	return &out
}

// truths gives the parts of a claim that each have to hold.
func truths(f *kernel.Term) (out []*kernel.Term) {
	if f.Op != kernel.OpAnd {
		return []*kernel.Term{f}
	}
	for _, part := range f.Args {
		out = append(out, truths(part)...)
	}
	return out
}
