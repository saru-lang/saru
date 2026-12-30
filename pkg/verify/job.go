package verify

import (
	"cmp"
	"fmt"
	"maps"
	"slices"
	"strings"
	"sync"
	"sync/atomic"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/kernel"
	"github.com/saru-lang/saru/pkg/prover"
)

// work is what all functions share while they are proved.
type work struct {
	opt     Options
	by      *printer
	kept    *library
	helpers *helpers
	rests   rests
	stop    atomic.Bool
}

// job is the claims of one function, which are proved in their order. So what they
// spend, and when it is too much, is the same in every run.
type job struct {
	*work
	fn     string
	pos    core.Pos
	claims []*claim
	spent  int
	loops  *loops
	// followed is what was found of the loops when their claims were asked, or nil before that.
	followed *loops
	// thorough says that they were asked with all that a search may take.
	thorough bool
	// apart is what counts for no limit: the search for what loops keep to, and what was spent in
	// vain on claims that only hold with that.
	apart int
	// memory is what the kernel said of the terms of the claims so far.
	memory prover.Memory
	// told is what was found of the loops of the function.
	told []Kept
	// allowed is what the function may take if the limits are not enough for it, or 0,
	// and over says that it is at that.
	allowed int
	over    bool
	most    int // that it may take now

	proved, reused, untried int
	failures                []*core.Diagnostic
	// faults says that the kernel refused a proof, for the first claim where it did.
	faults []*core.Diagnostic
}

// claim is an obligation and how far its proof is.
type claim struct {
	*Obligation
	name           print
	proved, reused bool
	// ofLoop says that it is about what was found of a loop.
	ofLoop bool
	// refused says that the kernel refused a proof of it.
	refused bool
	// known is the claim with all that is known there, or nil if that is no more.
	known *known
	// allowed is what the search for its proof may take, and effort what is left of
	// that.
	allowed int
	effort  *prover.Effort
	// joined is what the search for lists that are put together may still take. It is counted
	// neither for the claim nor for the function, so what the others find stays as it was.
	joined *prover.Effort
	// noted has the ranges of loops with which the claim was proved before.
	noted *note
	// plain is the claim as it was without the ranges of loops or the smaller cases
	// of a lemma, if it stands with those of under now.
	plain *claim
	under *note
	// wide is the claim with what loops were found to keep to, if it has no proof with that either.
	wide *claim
	// byKnown says that the proof that was kept takes what is in known.
	byKnown bool
	// decided says that it needed no search, see prover.Written.
	decided bool
	// gaveUp says that it was too much for that.
	gaveUp bool
	// took is what the search for the proof took.
	took int
	// tried has the ways in which a proof was looked for.
	tried map[string]bool
}

// known is a claim together with what always holds of the values that are in others. It has a
// name and an allowance of its own, so what is found without that is found as if it were not
// there.
type known struct {
	sequent kernel.Sequent
	name    print
	effort  *prover.Effort
	joined  *prover.Effort
}

// spent is what the search for the proof took so far.
func (c *claim) spent() int {
	n := c.allowed - c.effort.Left
	if c.known != nil {
		n += c.allowed - c.known.effort.Left
	}
	return n
}

// gives sets what the search may take back to what it was, and says how much it had spent.
func (c *claim) gives() int {
	n := c.spent()
	c.effort.Left = c.allowed
	if c.known != nil {
		c.known.effort.Left = c.allowed
	}
	return n
}

// most is what the search may take in all, if each of its two parts may take limit.
func (c *claim) most(limit int) int {
	if c.known != nil {
		return 2 * limit
	}
	return limit
}

// before is what counts of the search for the claim without what holds at the heads of loops.
func (c *claim) before() int {
	return c.plain.spent()
}

// charge counts for c what the search for x, which says the same, took in vain.
func (c *claim) charge(x *claim) {
	c.joined.Left -= forJoined - x.joined.Left
	if c.known != nil && x.known != nil {
		c.known.effort.Left -= x.allowed - x.known.effort.Left
		c.effort.Left -= x.allowed - x.effort.Left
		return
	}
	c.effort.Left -= x.spent()
}

const forJoined = 100000

func (w *work) claim(o *Obligation, allowed int) *claim {
	c := &claim{Obligation: o, name: w.by.of(o, o.Sequent), allowed: allowed, effort: prover.NewEffort(allowed), joined: prover.NewEffort(forJoined)}
	if len(o.lasting) > 0 {
		sq := o.all()
		c.known = &known{sq, w.by.of(o, sq), prover.NewEffort(allowed), prover.NewEffort(forJoined)}
	}
	return c
}

// jobs puts the claims together by function, in the order of their first one.
func (w *work) jobs(todo []*Obligation) (out []*job) {
	by := map[string]*job{}
	for _, o := range todo {
		j := by[o.Fn]
		if j == nil {
			j = &job{work: w, fn: o.Fn, pos: o.Pos, allowed: w.opt.Allowed[o.Fn]}
			if o.from != nil {
				j.pos = o.from.fn.Pos
			}
			by[o.Fn], out = j, append(out, j)
		}
		j.claims = append(j.claims, &claim{Obligation: o})
	}
	return out
}

// claimAllowed is how many steps a claim may take in a function that has an allowance.
const claimAllowed = 60 * prover.Limit

func (j *job) mostForClaim() int {
	if j.allowed == 0 {
		return prover.Limit
	}
	return claimAllowed
}

// each visits numbers below n on as many processors as may be busy at once.
func each(n int, visit func(i int)) {
	var next atomic.Int64
	var wg sync.WaitGroup
	for range min(cap(turns), n) {
		wg.Go(func() {
			for i := int(next.Add(1)) - 1; i < n; i = int(next.Add(1)) - 1 {
				InTurn(func() { visit(i) })
			}
		})
	}
	wg.Wait()
}

// recall looks for the proofs that were kept. Each claim is checked apart, since a
// few functions have most of the claims.
func (w *work) recall(jobs []*job) {
	var all []*claim
	var most []int
	for _, j := range jobs {
		for _, c := range j.claims {
			all, most = append(all, c), append(most, j.mostForClaim())
		}
	}
	each(len(all), func(i int) { *all[i] = *w.claim(all[i].Obligation, most[i]) })
	w.kept.want(all)
	left := map[string]*atomic.Int64{}
	for _, j := range jobs {
		left[j.fn] = &atomic.Int64{}
		left[j.fn].Store(int64(len(j.claims)))
	}
	each(len(all), func(i int) {
		c := all[i]
		if c.noted = w.kept.loadNote(c); c.noted == nil {
			w.reuse(c)
		}
		if left[c.Fn].Add(-1) == 0 {
			w.kept.release(c.Obligation)
		}
	})
}

// reuse looks for a proof that was kept and still holds.
func (w *work) reuse(c *claim) {
	hold := func(name print, in func() *kernel.Env, sq kernel.Sequent) bool {
		proof, spent := w.kept.load(c.Obligation, name)
		if proof == nil || spent > c.most(c.allowed) {
			return false
		}
		if env := in(); env == nil || kernel.Check(env, sq, proof) != nil {
			return false
		}
		c.proved, c.reused, c.decided, c.took = true, true, spent == 0, spent
		w.rests.on(proof)
		c.effort.Left -= spent
		return true
	}
	alone := func() *kernel.Env { return c.Env }
	helped := func() *kernel.Env { // which takes long to make, so only a proof that was kept asks for it
		if h := w.helpers.at(c.from); h != nil {
			return h.env
		}
		return nil
	}
	held := func(name print, sq kernel.Sequent) bool {
		return hold(name, alone, sq) || hold(withHelp(name), helped, sq)
	}
	if !held(c.name, c.Sequent) && c.known != nil {
		c.byKnown = held(c.known.name, c.known.sequent)
	}
}

// all proves what is open.
func (w *work) all(jobs []*job) error {
	var mu sync.Mutex
	var failed error
	done := 0
	each(len(jobs), func(i int) {
		j := jobs[i]
		if w.stop.Load() {
			j.untried = len(j.claims)
			return
		}
		if mu.Lock(); w.opt.Begun != nil {
			w.opt.Begun(done, len(jobs), j.fn)
		}
		mu.Unlock()
		err := j.do()
		j.forget()
		mu.Lock()
		defer mu.Unlock()
		done++
		if err != nil && failed == nil {
			failed = err
		}
		if err != nil || len(j.failures) > 0 && w.opt.First {
			w.stop.Store(true)
		}
		if len(j.failures) > 0 && w.opt.Found != nil {
			w.opt.Found(j.failures)
		}
	})
	return failed
}

// forget keeps of the claims only what the report says of them. Their facts are most of what a check
// holds in memory, and to go through that again and again would take much of its time.
func (j *job) forget() {
	for i, c := range j.claims {
		slim := &claim{Obligation: &Obligation{Fn: c.Fn, Pos: c.Pos, What: c.What}, proved: c.proved, reused: c.reused, refused: c.refused, decided: c.decided, gaveUp: c.gaveUp, took: c.took}
		if c.noted != nil {
			slim.noted = &note{}
		}
		if c.from != nil {
			j.helpers.forget(c.from)
			slim.from = &way{need: c.from.need}
		}
		j.claims[i] = slim
	}
	j.loops, j.memory = nil, prover.Memory{}
}

// do proves the claims of a function, or says which it cannot prove.
func (j *job) do() error {
	if j.claims[0].tooMany {
		return j.end(true)
	}
	if i := slices.IndexFunc(j.claims, func(c *claim) bool { return c.broken != "" }); i >= 0 {
		j.failures = append(j.failures, &core.Diagnostic{Pos: j.pos, Code: Fault, Function: j.fn, Message: "Saru cannot say what has to be proved here, as " + j.claims[i].broken + ". " + reported})
		return nil
	}
	if j.allowed == 0 {
		return j.within(mostTogether)
	}
	first := slices.Clone(j.claims)
	for i, c := range j.claims {
		j.claims[i] = j.fresh(c, c.allowed)
	}
	j.over = true
	if err := j.within(j.allowed); err != nil || len(j.failures) > 0 || !j.short() {
		return err
	}
	// The limits may be enough by now. Only a search that keeps to them can tell.
	long := *j
	for i, c := range first {
		first[i] = j.fresh(c, prover.Limit)
	}
	*j = job{work: j.work, fn: j.fn, pos: j.pos, allowed: j.allowed, claims: first}
	if err := j.within(mostTogether); err != nil || len(j.failures) == 0 {
		return err
	}
	// The limits are not enough, which is no failure, but a fault in finding that out is one.
	long.failures = j.faults
	*j = long
	return nil
}

// need is what the function has to be allowed for its claims to be as they are, or 0 if the limits
// do.
func (j *job) need() int {
	if from := j.claims[0].from; from != nil {
		return from.need
	}
	return 0
}

// short says that the limits may have been enough, going by what was spent.
func (j *job) short() bool {
	if j.need() > 0 || j.spent > mostTogether {
		return false
	}
	return !slices.ContainsFunc(j.claims, func(c *claim) bool {
		most := c.most(prover.Limit)
		if c.reused && !c.byKnown {
			most = prover.Limit
		}
		return c.spent() > most || c.noted != nil && !c.noted.Following && c.noted.Spent > prover.Limit
	})
}

// fresh gives a claim as recall found it, with another limit.
func (j *job) fresh(c *claim, allowed int) *claim {
	out := *c
	out.tried = nil
	out.allowed, out.effort, out.joined = allowed, prover.NewEffort(allowed), prover.NewEffort(forJoined)
	out.effort.Left -= c.spent()
	if c.known != nil {
		out.known = &known{c.known.sequent, c.known.name, prover.NewEffort(allowed), prover.NewEffort(forJoined)}
	}
	return &out
}

// within does what do does with a limit for all claims together.
func (j *job) within(most int) error {
	j.most = most
	if from := j.claims[0].from; from != nil {
		j.spent += from.sought
	}
	for _, c := range j.claims {
		j.spent += c.spent()
	}
	stages := []func() error{
		func() error { return j.decide() },
		func() error { return j.with(byNote) },
		func() error { return j.with(byNoteOfBrief) },
		func() error { return j.with(byNoteOfFollowing) },
		func() error { return j.try(atOnce) },
		func() error { return j.try(computed) },
		func() error { return j.try(fromGoalSoon) },
		func() error { return j.follow(byFollowingBriefly, j.lacksInvariant) },
		func() error { return j.tryFew(soon) },
		func() error {
			if n := j.failed(soon); n < j.few() || n == len(j.open()) {
				return nil
			}
			return j.follow(byFollowingBriefly, hasLoop) // before the others fail too
		},
		func() error { return j.try(soon) },
		func() error { return j.try(fromGoalAgain) },
		func() error { return j.with(bySmaller) },
		func() error { return j.tryFew(helpedSoon) },
		func() error { return j.tryFew(helpedWithTables) },
		func() error { return j.with(byRanges) },
	}
	ways := []search{helpedSoon, helpedWithTables, ofLists, helpedOfLists, knowing(briefly)}
	for _, way := range ways {
		stages = append(stages, func() error { return j.tryFew(way) })
	}
	if !j.opt.Quick {
		stages = append(stages,
			func() error { return j.follow(byFollowing, j.lacksInvariant) },
			func() error { return j.tryAtMost(rest, 1) }, // one that fails tells enough
			func() error { return j.follow(byFollowingBriefly, hasLoop) },
		)
	}
	for _, stage := range stages {
		if j.isDone() {
			break
		}
		if err := stage(); err != nil {
			return err
		}
	}
	if !j.opt.Quick {
		ways = append(ways, rest, helped)
	}
	ways = append(ways, knowing(atOnce), knowing(fromGoal), knowing(soon), knowing(helpedSoon), knowing(ofLists), knowing(helpedOfLists))
	if !j.opt.Quick {
		ways = append(ways, knowing(rest), knowing(helped))
	}
	// Few are tried at a time. As long as these are proved in the end, the next ones have their
	// turn, so what is proved does not depend on what was proved and kept before.
	for more := true; more && !j.isDone(); {
		for _, way := range ways {
			if j.isDone() {
				break
			}
			if err := j.tryFew(way); err != nil {
				return err
			}
		}
		failed, waiting := 0, false
		for _, c := range j.open() {
			if c.tried[ways[len(ways)-1].name()] {
				failed++
			} else {
				waiting = true
			}
		}
		more = waiting && failed < j.few()
	}
	if len(j.open()) > 0 {
		if err := j.follow(byFollowing, hasLoop); err != nil {
			return err
		}
	}
	if j.followed != nil && len(j.open()) > 0 { // so a message says what was found
		j.loops = j.followed
		for i, c := range j.claims {
			for p := c; p != nil && !c.proved; p = p.plain {
				if p.wide != nil {
					j.claims[i] = p.wide
					break
				}
			}
		}
	}
	tooMuch := j.spent > most
	if err := j.closes(); err != nil {
		return err
	}
	err := j.end(tooMuch && (len(j.open()) > 0 || j.spent > most))
	j.failures = append(j.faults[:len(j.faults):len(j.faults)], j.failures...)
	return err
}

// closes tries narrowly for the claims that nothing else has shown, so no other claim takes longer for
// it. It counts for no limit, as decide does, and what was sought in vain for a claim that it shows is
// none of what the function has spent. Where a few fail, the others are left, as in tryFew.
func (j *job) closes() error {
	failed := 0
	for _, c := range j.open() {
		if failed == j.few() {
			break
		}
		how := narrowly
		how.all = c.known != nil
		if err := j.settle(c, how); err != nil {
			return err
		}
		if !c.proved {
			failed++
		}
	}
	return nil
}

// failed counts the open claims for which one way was tried in vain.
func (j *job) failed(how search) (n int) {
	for _, c := range j.open() {
		if c.tried[how.name()] {
			n++
		}
	}
	return n
}

// lacksInvariant says whether an open claim speaks of a variable of which no invariant says anything.
func (j *job) lacksInvariant(b []*core.Stmt) bool {
	names := map[string]bool{}
	unspoken(b, names)
	return len(names) > 0 && slices.ContainsFunc(j.open(), func(c *claim) bool {
		for n := range c.Sequent.Goal.Free() {
			if n, _, _ = strings.Cut(n, "@"); names[n] {
				return true
			}
		}
		return false
	})
}

// follow looks for what the claims ask of the heads of loops, once briefly and once with all that it
// may take, if the function has loops that call for it. Where a loop lacks an invariant, that comes
// ahead of all that takes long, since most claims behind it only hold with one. So it does where a
// few claims have failed, and otherwise when the usual ways are at an end. It has an allowance of its own, and a claim that has no proof with
// it goes on as if it were not there. A try of some lines does without, since there may be many of
// them and each would search again.
func (j *job) follow(what widening, calls func([]*core.Stmt) bool) error {
	done := j.thorough || what == byFollowingBriefly && j.followed != nil
	i := slices.IndexFunc(j.claims, func(c *claim) bool { return c.from != nil })
	if j.opt.Quick || done || i < 0 || !calls(j.claims[i].from.fn.Body) {
		return nil
	}
	j.thorough = what == byFollowing
	return j.with(what)
}

// byRules decides what is a step written out in full. It takes all that is known.
var byRules = search{decides: true}

// decide proves the claims that need no search. They count for no limit, so whoever writes out a
// proof in full need not ask how much else there is in the function.
func (j *job) decide() error {
	for _, c := range j.open() {
		how := byRules
		how.all = c.known != nil
		if err := j.settle(c, how); err != nil {
			return err
		}
	}
	return nil
}

func (j *job) open() (out []*claim) {
	for _, c := range j.claims {
		if !c.proved && !c.refused {
			out = append(out, c)
		}
	}
	return out
}

// within says of a claim that it may hold though no proof was found.
const within = ", within the limit of steps"

// end counts what was proved and says what was not. tooMuch says that the function
// has spent all that it may.
func (j *job) end(tooMuch bool) error {
	var open []*claim
	for _, c := range j.claims {
		if !c.proved {
			open = append(open, c)
			continue
		}
		if j.proved++; c.reused {
			j.reused++
		}
	}
	if tooMuch {
		j.failures = append(j.failures, &core.Diagnostic{
			Pos: j.pos, Code: "too-much", Function: j.fn,
			Message: "the proofs of " + j.fn + " need more than one check can spend" + j.costliest() + "; move a part of it into a function or a lemma of its own",
		})
	}
	runs := map[*core.Diagnostic]string{}  // what the first says of code that is written in a spec
	alone := map[*core.Diagnostic]string{} // what each says without limits and advice
	for _, c := range open {
		if c.tooMany || c.refused {
			continue
		}
		if tooMuch && c.spent() == 0 && c.plain == nil || len(j.failures) == patience {
			j.untried++
			continue
		}
		f := failure(c.Obligation, !j.opt.Quick)
		alone[f] = f.Message
		if c.effort.Left <= 0 || tooMuch {
			f.Message += within
			_, in := prover.Lacks(c.Env, c.all(), c.names...)
			if f.Note = c.leaving(in); f.Note == "" {
				f.Note = c.wentInto()
			}
		}
		if measure, note := c.takesInduction(); note != "" {
			f.Measure, f.Note = measure, note
		}
		if len(runs) == 0 {
			if says := c.runsAsWritten(); says != "" {
				runs[f], f.Note = says, says
			}
		}
		if says := c.beyondMemory(); says != "" {
			f.Note = says
		}
		if j.loops != nil {
			if says := j.loops.missing(c.Obligation); says != "" {
				f.Message += says
			} else if f.Note == "" && j.loops.following && j.loops.speaksOf(c.Pos, c.Sequent.Goal) {
				f.Note = j.loops.nearest(c.Pos)
			}
		}
		if says := c.whichPlace(); says != "" && f.Measure == "" && !j.opt.Quick {
			f.Note = says
		}
		if says := j.foundBefore(c); says != "" {
			f.Note = says
		}
		if f.Note == "" && !j.opt.Quick {
			if f.Note = c.ofAnyBytes(); f.Note == "" {
				f.Note = c.lacks()
			}
			if f.Note == "" && j.loops != nil && j.loops.following {
				f.Note = j.loops.nearest(c.Pos)
			}
		}
		j.failures = append(j.failures, f)
	}
	if len(j.failures) == 0 || j.opt.Wrong == nil {
		return j.kept.close(j.claims[0].Obligation)
	}
	if input := j.opt.Wrong(j.fn); input != "" {
		// It is no matter of steps then.
		if tooMuch && len(j.failures) > 1 {
			j.failures = j.failures[1:]
		}
		for _, f := range j.failures {
			if f.Code != "too-much" {
				f.Counterexample, f.Note = input, runs[f]
				f.Message = strings.Replace(f.Message, within, "", 1)
			}
		}
	} else if says, claim := j.opt.Weak(j.fn); says != "" {
		at := max(0, slices.IndexFunc(j.failures, func(f *core.Diagnostic) bool { return f.Pos.File == claim.File && f.Pos.Line == claim.Line }))
		f := j.failures[at]
		f.Weak = says
		if f.Code != "too-much" {
			f.Message = alone[f] // no advice helps
		}
	}
	return j.kept.close(j.claims[0].Obligation)
}

// beyondMemory says of a call in the goal that what it promises is not known, because the impl
// shows it only for what fits in memory and nothing here says that the arguments do. Code has no
// others, but a proof speaks of all.
func (c *claim) beyondMemory() string {
	as := c.reads()
	seen := map[*kernel.Term]bool{}
	var in func(t *kernel.Term) string
	in = func(t *kernel.Term) string {
		if seen[t] {
			return ""
		}
		seen[t] = true
		if d := c.Env.Defs[t.Name]; t.Op == kernel.OpApp && d != nil && !aboutEach(t) {
			known := func(f *kernel.Term) bool {
				return prover.Glance(c.Env, kernel.Sequent{Hyps: c.Sequent.Hyps, Goal: f}, prover.NewEffort(prover.Limit)) != nil
			}
			if len(d.Within) > 0 && !known(kernel.And(d.Bounds(t)...)) {
				call := bare(as.write(t))
				says := "the impl of " + core.Plain(d.Name) + " shows what " + call + " promises only for what fits in memory, and a proof speaks of all values; "
				var numbers []string
				others := false
				for _, a := range t.Args {
					if a.Sort != kernel.Int {
						others = true
					} else if !known(machineInt(a)) {
						numbers = append(numbers, "-0x8000000000000000 <= "+bare(as.write(a))+" < 0x8000000000000000")
					}
				}
				if len(numbers) > 0 && !others {
					return says + "with require " + strings.Join(numbers, " and ") + " it is known here"
				}
				return says + "what " + core.Plain(d.Name) + " says with return, or with ensure result == ..., is known of all"
			}
		}
		for _, a := range t.Args {
			if says := in(a); says != "" {
				return says
			}
		}
		return ""
	}
	return in(c.Sequent.Goal)
}

// aboutEach says that a term speaks of something that stands for each one of many.
func aboutEach(t *kernel.Term) bool {
	for n := range t.Free() {
		if kernel.IsBound(n) {
			return true
		}
	}
	return false
}

// wentInto names the defs that the search for a proof took the meaning of most often.
func (c *claim) wentInto() string {
	often, names := map[string]int{}, []string{}
	efforts := []*prover.Effort{c.effort, c.joined}
	if c.known != nil {
		efforts = append(efforts, c.known.effort, c.known.joined)
	}
	for _, e := range efforts {
		for name, n := range e.Unfolded {
			leadsOn := false
			if d := c.Env.Defs[name]; d != nil && d.Body != nil {
				d.Body.Calls(func(called string) { leadsOn = leadsOn || c.Env.Defs[called] != nil && c.Env.Defs[called].Body != nil })
			}
			if !leadsOn {
				continue
			}
			if !IsWritten(name) {
				continue
			}
			name = Plain(name)
			if often[name] += n; often[name] == n {
				names = append(names, name)
			}
		}
	}
	names = slices.DeleteFunc(names, func(name string) bool { return often[name] < 20 })
	slices.SortFunc(names, func(a, b string) int { return cmp.Or(often[b]-often[a], cmp.Compare(a, b)) })
	if len(names) == 0 {
		return ""
	}
	if len(names) > 2 {
		names = names[:2]
	}
	return "most of the steps went into what " + strings.Join(names, " and ") + " mean" + map[bool]string{true: "s"}[len(names) == 1] +
		"; a lemma or an assert that says what the claim needs of " + map[bool]string{true: "it", false: "them"}[len(names) == 1] + " makes the search short"
}

// costliest names the claim that took the most.
func (j *job) costliest() string {
	if j.claims[0].tooMany {
		return ", because many ways lead through it or much is known in it"
	}
	took := func(c *claim) int {
		n := c.spent()
		if c.plain != nil {
			n += c.plain.spent()
		}
		return n
	}
	most := slices.MaxFunc(j.claims, func(a, b *claim) int { return cmp.Compare(took(a), took(b)) })
	return fmt.Sprintf(", the most of it to show in line %d that %s", most.Pos.Line, most.What)
}

// try searches for the proofs of the open claims in one way.
func (j *job) try(how search) error { return j.tryAtMost(how, len(j.claims)) }

// tryFew does so until so many failed that nobody looks at more.
func (j *job) tryFew(how search) error { return j.tryAtMost(how, j.few()) }

func (j *job) few() int {
	if j.opt.First {
		return 1
	}
	return patience
}

// isDone says that there is nothing left to do, or nothing more to spend.
func (j *job) isDone() bool { return j.spent > j.most || len(j.open()) == 0 }

func (j *job) tryAtMost(how search, most int) error {
	if j.opt.First {
		most = 1
	}
	for _, c := range j.open() {
		if most == 0 || j.spent > j.most {
			return nil
		}
		if !c.tried[how.name()] {
			if err := j.settle(c, how); err != nil {
				return err
			}
			if c.tried == nil {
				c.tried = map[string]bool{}
			}
			c.tried[how.name()] = true
		}
		if !c.proved {
			most--
		}
	}
	return nil
}

// search is one way to look for a proof: with what the steps say, or also with
// lemmas that no step calls. all says that it takes all that is known.
type search struct {
	called string
	all    bool
	// decides says that it searches for nothing and counts for no limit.
	decides bool
	only    bool // and that it takes only what speaks of the values of the claim
	joins   bool // with an allowance of its own
	alone   func(*kernel.Env, kernel.Sequent, *prover.Effort) *kernel.Step
	with    func(*kernel.Env, kernel.Sequent, []*prover.Helper, *prover.Effort) *kernel.Step
}

var (
	narrowly         = search{called: "narrowly", decides: true, only: true}
	briefly          = search{called: "briefly", alone: prover.Briefly}
	ofLists          = search{called: "ofLists", alone: prover.Joined, joins: true}
	helpedOfLists    = search{called: "helpedOfLists", with: prover.HelpedJoined, joins: true}
	atOnce           = search{called: "atOnce", alone: prover.AtOnce}
	computed         = search{called: "computed", alone: prover.Computed}
	fromGoal         = search{called: "fromGoal", alone: prover.FromGoal, joins: true}
	fromGoalSoon     = search{called: "fromGoalSoon", alone: prover.FromGoalSoon, joins: true}
	fromGoalAgain    = search{called: "fromGoalAgain", alone: prover.FromGoalAgain, joins: true}
	fromGoalFar      = search{called: "fromGoalFar", alone: prover.FromGoalFar, joins: true}
	soon             = search{called: "soon", alone: prover.Soon}
	rest             = search{called: "rest", alone: prover.Rest}
	helpedSoon       = search{called: "helpedSoon", with: prover.HelpedSoon}
	helped           = search{called: "helped", with: prover.Helped}
	helpedWithTables = search{called: "helpedWithTables", with: prover.HelpedWithTables}
)

// name tells the ways apart.
func (how search) name() string {
	if how.all {
		return how.called + " knowing all"
	}
	return how.called
}

func knowing(how search) search {
	how.all = true
	return how
}

func (j *job) settle(c *claim, how search) error {
	env, sq, name, effort, joined := c.Env, c.Sequent, c.name, c.effort, c.joined
	if how.all {
		if c.known == nil {
			return nil
		}
		sq, name, effort, joined = c.known.sequent, c.known.name, c.known.effort, c.known.joined
	}
	if how.joins {
		effort = joined
	}
	before := effort.Left
	effort.Memory = &j.memory
	find := func() *kernel.Step { return nil }
	if how.decides {
		for _, n := range c.names {
			n.Settle()
		}
		find = func() (step *kernel.Step) {
			if how.only {
				return prover.WrittenOfClaim(&j.memory, env, sq, c.names...)
			}
			step, c.gaveUp = prover.WrittenOrNot(&j.memory, env, sq, c.names...)
			return step
		}
	} else if how.alone != nil {
		find = func() *kernel.Step { return how.alone(env, sq, effort) }
	} else if h := j.helpers.at(c.from); h != nil {
		env, name = h.env, withHelp(name)
		find = func() *kernel.Step { return how.with(env, sq, h.by, effort) }
	}
	proof, err := accepted(env, sq, find)
	if !how.joins {
		j.spent += before - effort.Left
	}
	if err != nil {
		c.refused = true
		j.refuse(c.Obligation, err)
	}
	if proof == nil {
		return nil
	}
	c.proved, c.decided = true, how.decides
	if how.only {
		j.spent -= c.gives()
	}
	j.rests.on(proof)
	if !c.decided {
		if err := j.remembers(c, env, sq, proof); err != nil {
			return err
		}
	}
	if c.under != nil {
		if err := j.kept.storeNote(c.plain, &note{c.under.Ranges, c.under.Search, c.before(), c.under.Following, c.under.Brief}); err != nil {
			return err
		}
	}
	spent := c.spent()
	if !c.decided {
		spent = max(spent, 1)
	}
	c.took = spent
	return j.kept.store(c.Obligation, name, proof, spent)
}

// refuse says of the first claim of a function for which the kernel refused a proof what
// happened. The claim stays open, and nothing of the proof is kept.
func (j *job) refuse(o *Obligation, why error) {
	if len(j.faults) == 0 {
		d := failure(o, !j.opt.Quick)
		fault(d, why)
		j.faults = append(j.faults, d)
	}
}

// Fault is the code of what is wrong with Saru itself.
const Fault = "fault"

func fault(d *core.Diagnostic, why error) {
	d.Code = Fault
	d.Message = "Saru made a proof here that its own kernel refuses, as " + why.Error() + ". " + reported
}

const reported = "That is a fault of Saru and not of this code. " +
	"The claim counts as not proved; please report it with these files at https://github.com/saru-lang/saru/issues"

// Spoil changes the proofs that the prover finds, for a test of what is done with wrong ones.
var Spoil func(claim string, proof *kernel.Step) *kernel.Step

// accepted gives the proof that a search finds if the kernel accepts it, and says if it does not.
func accepted(env *kernel.Env, sq kernel.Sequent, search func() *kernel.Step) (proof *kernel.Step, refused error) {
	defer func() {
		switch why := recover().(type) {
		case nil:
		case prover.Invalid:
			proof, refused = nil, why
		default:
			panic(why)
		}
	}()
	if proof = search(); proof == nil {
		return nil, nil
	}
	if Spoil != nil {
		proof = Spoil(sq.Goal.String(), proof)
	}
	if err := kernel.Check(env, sq, proof); err != nil {
		return nil, err
	}
	return proof, nil
}

// widening is what claims are stated again with.
type widening uint8

const (
	byNote             widening = iota // what an earlier check found, where a claim needed it
	byNoteOfBrief                      // the same, if it asked the claims briefly
	byNoteOfFollowing                  // and if it asked them with all that it may take
	bySmaller                          // the smaller cases of lemmas that have a measure and do not use it
	byRanges                           // the ranges of loops
	byFollowingBriefly                 // what open claims ask of the heads of loops, if that is soon found
	byFollowing                        // what the claims ask of the heads of loops
)

// with looks for what the function leaves out, and tries its open claims with it.
func (j *job) with(what widening) error {
	// The claims of a def come before those of what computes it.
	first := slices.IndexFunc(j.claims, func(c *claim) bool { return c.from != nil })
	fromNote := what <= byNoteOfFollowing
	follows := what == byFollowing || what == byFollowingBriefly
	if first < 0 || !fromNote && !follows && j.loops != nil {
		return nil
	}
	from := j.claims[first].from
	alone := from.g.alone(from.fn)
	var noted *note
	var claims []*claim
	for _, c := range j.open() {
		if c.from == nil {
			continue
		}
		switch {
		case fromNote && c.noted != nil && c.noted.kind() == what:
			noted = c.noted
		case follows && !alone && hasLoop(from.fn.Body):
		case what == bySmaller && alone, what == byRanges && !alone && ofOrder(c.Sequent.Goal):
		default:
			continue
		}
		claims = append(claims, c)
	}
	if len(claims) == 0 {
		return nil
	}
	earlier := j.spent
	var h *help
	if what == byFollowing { // to make it takes long
		h = j.helpers.at(from)
	}
	var asks map[core.Pos]bool
	if what == byFollowingBriefly || noted != nil && noted.Brief {
		asks = j.undecided()
	}
	same, l := from.again(noted, claims, follows || noted != nil && noted.Following, asks, j.opt.Credulous, h)
	if noted == nil && !follows {
		j.loops = l
	}
	sought := l.spent
	for tries := 0; follows && tries < 3; tries++ {
		if l = j.without(l, from); l.given {
			same, l = from.again(&note{Ranges: l.list, Following: true}, claims, true, asks, j.opt.Credulous, h)
			l.given = false
			sought += l.spent
			continue
		}
		break
	}
	if follows {
		sought += j.spent - earlier
		for _, c := range l.shown { // which count below
			sought -= c.spent()
		}
		j.followed, j.spent, j.apart = l, earlier, j.apart+sought
	}
	if l.following || j.told == nil {
		j.told = l.kept
	}
	if len(l.found) == 0 {
		for _, c := range claims {
			c.noted = nil
		}
		return nil
	}
	n := &note{Ranges: l.list, Search: sought, Following: l.following, Brief: l.brief()}
	if noted != nil {
		n = noted
	}
	var wider []*claim
	found := l.shown
	for _, o := range l.found[len(found):] {
		o.from = from // so it may rest on the same lemmas
		settleAll(o.Env, o.all())
		c := j.claim(o, max(prover.Limit, j.claims[0].allowed))
		c.ofLoop = true
		found = append(found, c)
	}
	for _, c := range claims {
		o := same[c.nth]
		if o.Pos != c.Pos || o.Sequent.Goal.Key() != c.Sequent.Goal.Key() {
			panic(fmt.Sprintf("the claims of %s came in another order", o.Fn))
		}
		o.from, o.nth = from, c.nth
		settleAll(o.Env, o.all())
		left := c.effort.Left
		if c.noted != nil && !c.noted.Following {
			left -= c.noted.Spent
		}
		if follows {
			left = c.allowed
		}
		x := j.claim(o, left)
		x.plain, x.under = c, n
		if !follows { // which has more to know, and so all ways once more
			x.tried = maps.Clone(c.tried)
		}
		for follows && x.plain.plain != nil { // the note is looked for under the claim as it was stated first
			x.plain = x.plain.plain
		}
		wider = append(wider, x)
	}
	all, before := slices.Concat(found, wider), j.spent
	j.kept.want(all)
	for _, c := range all {
		if !c.proved {
			j.reuse(c)
		}
		j.spent += c.spent()
	}
	held, err := j.widened(what, found, wider)
	if err != nil {
		return err
	}
	if follows {
		j.follows(claims, wider, found, held, before)
		return nil
	}
	if !held {
		// Nothing holds that rests on them. What the claims spent counts all the same,
		// and what the others did not, since a later check does not know of them.
		j.spent = before
		for i, c := range claims {
			if c.noted = nil; noted == nil {
				c.charge(wider[i])
				j.spent += wider[i].spent()
			}
		}
		return nil
	}
	if n.Following {
		j.apart += n.Search
	} else {
		j.spent += n.Search
	}
	for i, c := range claims {
		if c.noted != nil && c.noted.Following {
			j.apart += c.noted.Spent
		} else if c.noted != nil {
			c.effort.Left -= c.noted.Spent
			j.spent += c.noted.Spent
		}
		if x := wider[i]; x.proved || what != bySmaller {
			j.claims[slices.Index(j.claims, c)] = x
		} else {
			c.charge(x)
		}
	}
	j.claims = append(j.claims, found...)
	return nil
}

// undecided gives the places of the claims that were not shown by the rules for written steps. It does
// not go by which are open, since that depends on what was proved and kept before.
func (j *job) undecided() map[core.Pos]bool {
	at := map[core.Pos]bool{}
	for _, c := range j.claims {
		if c.from != nil && !c.ofLoop && (!c.decided || c.plain != nil) {
			at[c.Pos] = true
		}
	}
	return at
}

// follows takes the claims that are proved with what was found of loops, and that with them. The
// others stay as they were. before is what was spent when their proofs began.
func (j *job) follows(claims, wider, found []*claim, held bool, before int) {
	vain, any := 0, false
	for i, c := range claims {
		switch x := wider[i]; {
		case held && x.proved:
			vain += c.spent()
			j.claims[slices.Index(j.claims, c)], any = x, true
		case held:
			c.wide = x
			vain += x.spent()
		}
	}
	if any {
		j.claims = append(j.claims, found...)
	} else {
		vain = j.spent - before
	}
	j.spent, j.apart = j.spent-vain, j.apart+vain
}

// widened proves what was found and then the claims with it. It says no if what was
// found does not hold, or if it is not enough although it was before.
func (j *job) widened(what widening, found, wider []*claim) (held bool, err error) {
	ways := []search{byRules, atOnce, fromGoal, soon, helpedSoon, ofLists, helpedOfLists, knowing(briefly)}
	if what == bySmaller {
		ways = append(ways, rest, helped, knowing(atOnce), knowing(fromGoal), knowing(soon), knowing(helpedSoon), knowing(ofLists), knowing(helpedOfLists), knowing(rest), knowing(helped))
	}
	follows := what == byFollowing || what == byFollowingBriefly
	if follows {
		ways = append([]search{byRules, atOnce, fromGoal, fromGoalFar}, ways[3:]...)
	}
	begun := j.spent
	spent := func() bool { return follows && j.spent-begun > followingProofs }
	prove := func(cs []*claim, most int) error {
		for _, how := range ways {
			failed := 0
			for _, c := range cs {
				if c.proved || c.refused || failed == most && !how.decides || spent() {
					continue
				}
				if err := j.settle(c, how); err != nil {
					return err
				}
				if !c.proved {
					failed++
				}
			}
		}
		return nil
	}
	open := func(c *claim) bool { return !c.proved }
	if err := prove(found, 1); err != nil || slices.ContainsFunc(found, open) {
		return false, err
	}
	if err := prove(wider, patience); err != nil {
		return false, err
	}
	return what > byNoteOfFollowing || !slices.ContainsFunc(wider, open), nil
}
