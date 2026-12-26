package verify

import (
	"fmt"
	"slices"
	"sort"
	"strings"
	"sync"
	"sync/atomic"
	"time"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/kernel"
	"github.com/saru-lang/saru/pkg/prover"
)

func sortedNames(m map[string]bool) []string {
	var out []string
	for n := range m {
		out = append(out, n)
	}
	sort.Strings(out)
	return out
}

type Report struct {
	Proved   int
	Reused   int
	Failures []*core.Diagnostic
	// Empty has the promises that say nothing, because no input or no return
	// ever gets to where they count.
	Empty []*core.Diagnostic
	// Untried counts the claims left after enough others of their function had
	// failed.
	Untried int
	Slowest []Timing
}

type Timing struct {
	Pos  core.Pos      `json:"position"`
	What string        `json:"claim"`
	Took time.Duration `json:"nanoseconds"`
}

type outcome struct {
	proved, reused bool
	untried        bool
	// noted has the ranges of loops with which the claim was proved before.
	noted [][]guess
	// dropped is for a claim about a range that is of no use.
	dropped bool
	took    time.Duration
	err     error
}

type Options struct {
	// Proofs is the directory where proofs are kept for all packages.
	Proofs string
	// Std says that the program is itself a module of the standard library.
	Std bool
	// Only names a function whose claims alone are proved.
	Only string
	// Quick leaves out all but the first attempt.
	Quick bool
	// First stops at the first claim that stays unproved.
	First bool
	// StdProved says that the claims of the standard library were proved before.
	StdProved bool
	// Wrong is asked about the functions whose claims the first attempt leaves
	// open. If one of them is known to be wrong, no more effort goes into them.
	Wrong func(open map[string]bool) bool
}

// patience is how many claims of a function may fail before the others are left
// for later. Whoever works on it can only fix a few at a time, and a claim that
// cannot be proved takes the longest.
const patience = 4

// Named says whether full, such as "map.Map[K, V].find", is what a person means
// by name, such as "find" or "Map.find".
func Named(full, name string) bool {
	var plain strings.Builder
	depth := 0
	for _, c := range full {
		switch {
		case c == '[':
			depth++
		case c == ']':
			depth--
		case depth == 0:
			plain.WriteRune(c)
		}
	}
	return strings.HasSuffix("."+plain.String(), "."+name)
}

// Verify proves every obligation. The kernel checks each proof whatever its
// origin.
func Verify(prog *core.Program, opt Options) (*Report, error) {
	todo, doubts := claims(prog, opt.StdProved)
	if opt.Only != "" {
		todo = slices.DeleteFunc(todo, func(o *Obligation) bool { return !Named(o.Fn, opt.Only) })
		doubts = slices.DeleteFunc(doubts, func(d *doubt) bool { return !Named(d.fn, opt.Only) })
	}
	for _, d := range doubts {
		for _, way := range d.ways {
			settleAll(d.env, way)
		}
	}
	w := &work{
		opt: opt, by: &printer{}, kept: openLibrary(opt.Proofs, opt.Std, time.Now()),
		plain:   map[int]printed{},
		helpers: &helpers{stated: map[*core.Fn]*helper{}, of: map[*way]*help{}},
	}
	w.add(todo)
	allowed := patience
	if opt.First {
		allowed = 1
	}
	left := w.attempt(quick, len(todo), false, nil)
	w.loops = map[*way]*loops{}
	if slices.ContainsFunc(w.done, func(d outcome) bool { return d.noted != nil }) {
		left = w.widen(byNote, allowed)
	}
	if left > 0 {
		left = w.widen(bySmaller, allowed)
	}
	if left > 0 {
		left = w.attempt(helpedSoon, allowed, true, nil)
	}
	if left > 0 && !opt.Quick {
		left = w.attempt(steady, allowed, true, nil)
	}
	if left > 0 {
		left = w.attempt(helped, allowed, true, nil)
	}
	if left > 0 {
		left = w.widen(byRanges, allowed)
	}
	if left > 0 {
		open := map[string]bool{}
		for i, d := range w.done {
			if !d.proved {
				name, _, _ := strings.Cut(w.todo[i].Fn, "[")
				open[name] = true
			}
		}
		// The search for a wrong result takes seconds, so it waits until a
		// claim looks like one.
		if !opt.Wrong(open) && !opt.Quick {
			w.attempt(patient, allowed, true, nil)
		}
	}
	if err := w.kept.save(); err != nil {
		return nil, err
	}
	empty, err := founded(doubts)
	if err != nil {
		return nil, err
	}
	r := &Report{Empty: empty}
	for i, d := range w.done {
		if d.err != nil {
			return nil, d.err
		}
		if d.dropped {
			continue
		}
		o := w.todo[i]
		r.Slowest = append(r.Slowest, Timing{o.Pos, o.What, d.took})
		if d.untried {
			r.Untried++
			continue
		}
		if !d.proved {
			f := failure(o)
			if l := w.loops[o.from]; l != nil {
				f.Message += l.missing(o)
			}
			r.Failures = append(r.Failures, f)
			continue
		}
		r.Proved++
		if d.reused {
			r.Reused++
		}
	}
	sort.Slice(r.Slowest, func(i, j int) bool { return r.Slowest[i].Took > r.Slowest[j].Took })
	r.Slowest = r.Slowest[:min(len(r.Slowest), 5)]
	return r, nil
}

// settleAll prepares a claim and its environment for more than one processor.
func settleAll(env *kernel.Env, sq kernel.Sequent) {
	for _, f := range sq.Assumptions() {
		f.Settle()
	}
	sq.Goal.Settle()
	for _, d := range env.Defs {
		if d.Body != nil {
			d.Body.Settle()
		}
		if d.Promise != nil {
			d.Promise.Settle()
		}
		for _, p := range d.Params {
			p.Settle()
		}
		for _, l := range d.Lemmas {
			l.Claim.Settle()
		}
	}
}

// work is the claims at hand and how far their proofs are.
type work struct {
	opt    Options
	by     *printer
	kept   *library
	todo   []*Obligation
	prints []print
	done   []outcome
	// plain has the claims as they were without the ranges of loops, for those
	// that now stand with them.
	plain map[int]printed
	// loops has the functions whose ranges were looked for, and is nil until all
	// claims were tried once.
	loops   map[*way]*loops
	helpers *helpers
}

type printed struct {
	*Obligation
	print print
}

func (w *work) each(from int, visit func(i int)) {
	var next atomic.Int64
	next.Store(int64(from))
	var wg sync.WaitGroup
	for range cap(turns) {
		wg.Go(func() {
			for i := int(next.Add(1)) - 1; i < len(w.todo); i = int(next.Add(1)) - 1 {
				visit(i)
			}
		})
	}
	wg.Wait()
}

func (w *work) add(more []*Obligation) {
	from := len(w.todo)
	for _, o := range more {
		settleAll(o.Env, o.Sequent)
	}
	w.todo = append(w.todo, more...)
	w.prints = append(w.prints, make([]print, len(more))...)
	w.done = append(w.done, make([]outcome, len(more))...)
	w.each(from, func(i int) { InTurn(func() { w.prints[i] = w.by.of(w.todo[i]) }) })
	w.kept.want(w.todo[from:], w.prints[from:])
}

// attempt gives how many claims are open after it. With both, claims that stand
// with the ranges of loops are tried without them first. If among is there, it
// says which claims are tried.
func (w *work) attempt(how search, patience int, both bool, among func(i int) bool) (open int) {
	todo, done := w.todo, w.done
	failed, left := map[string]*atomic.Int64{}, map[string]*atomic.Int64{}
	for _, o := range todo {
		if left[o.Fn] == nil {
			left[o.Fn] = &atomic.Int64{}
		}
		left[o.Fn].Add(1)
		if failed[o.Fn] == nil {
			failed[o.Fn] = &atomic.Int64{}
		}
		if w.opt.First {
			failed[o.Fn] = failed[todo[0].Fn]
		}
	}
	w.each(0, func(i int) {
		if done[i].proved || done[i].err != nil || done[i].dropped || among != nil && !among(i) {
			left[todo[i].Fn].Add(-1)
			return
		}
		InTurn(func() {
			defer func() {
				if left[todo[i].Fn].Add(-1) > 0 {
					return
				}
				if err := w.kept.close(todo[i]); err != nil && done[i].err == nil {
					done[i].err = err
				}
			}()
			failures := failed[todo[i].Fn]
			if done[i].untried = int(failures.Load()) >= patience; done[i].untried {
				return
			}
			start, before := time.Now(), done[i].took
			if p, ok := w.plain[i]; ok && both {
				done[i] = w.settle(p.Obligation, p.print, how)
			}
			if !done[i].proved && done[i].err == nil {
				done[i] = w.settle(todo[i], w.prints[i], how)
			}
			done[i].took = before + time.Since(start)
			if !done[i].proved {
				failures.Add(1)
			}
		})
	})
	for _, d := range done {
		if !d.proved && !d.dropped {
			open++
		}
	}
	return open
}

// widening is what claims are stated again with.
type widening uint8

const (
	byNote    widening = iota // what an earlier check found, where a claim needed it
	bySmaller                 // the smaller cases of lemmas that have a measure and do not use it
	byRanges                  // the ranges of loops
)

// widen looks for what functions that have open claims leave out, and tries
// these claims with it. It gives how many claims are open then.
func (w *work) widen(with widening, patience int) (left int) {
	noted := with == byNote
	claims, ranges := map[*way][]int{}, map[*way][2]int{}
	var ways []*way
	for i, d := range w.done {
		from := w.todo[i].from
		if d.proved || d.dropped || d.err != nil || from == nil || w.loops[from] != nil {
			continue
		}
		if alone := from.g.alone(from.fn); noted && d.noted == nil || !noted && alone != (with == bySmaller) || !alone && !ofOrder(w.todo[i].Sequent.Goal) {
			continue
		}
		if claims[from] == nil {
			ways = append(ways, from)
		}
		claims[from] = append(claims[from], i)
	}
	for _, from := range ways {
		var same []*Obligation
		InTurn(func() { same, w.loops[from] = from.again(w.done[claims[from][0]].noted) })
		found := w.loops[from].found
		if len(found) == 0 {
			for _, i := range claims[from] {
				w.done[i].noted = nil
			}
			if noted {
				delete(w.loops, from)
			}
			continue
		}
		for _, i := range claims[from] {
			was := w.todo[i]
			o := same[was.nth]
			if o.Pos != was.Pos || o.Sequent.Goal.Key() != was.Sequent.Goal.Key() {
				panic(fmt.Sprintf("the claims of %s came in another order", o.Fn))
			}
			o.from, o.nth = from, was.nth
			w.plain[i] = printed{w.todo[i], w.prints[i]}
			w.todo[i] = o
			settleAll(o.Env, o.Sequent)
			w.prints[i] = w.by.of(o)
			w.kept.want([]*Obligation{o}, []print{w.prints[i]})
		}
		ranges[from] = [2]int{len(w.todo), len(w.todo) + len(found)}
		w.add(found)
	}
	if len(ranges) > 0 && with == bySmaller {
		// A lemma that does not follow from them soon is mostly wrong or needs
		// more steps, so nothing else is tried with them.
		from := len(w.todo)
		for _, at := range ranges {
			from = min(from, at[0])
		}
		among := func(i int) bool { return i >= from || claims[w.todo[i].from] != nil }
		if w.attempt(quick, len(w.todo), false, among) > 0 {
			w.attempt(helped, patience, false, among)
		}
	} else if len(ranges) > 0 {
		if w.attempt(quick, len(w.todo), false, nil) > 0 && !w.opt.Quick {
			w.attempt(steady, patience, false, nil)
		}
	}
	for from, at := range ranges {
		open := func(d outcome) bool { return !d.proved }
		held := !slices.ContainsFunc(w.done[at[0]:at[1]], open)
		if noted && slices.ContainsFunc(claims[from], func(i int) bool { return open(w.done[i]) }) {
			held = false // the function is another one now
		}
		for _, i := range claims[from] {
			if !held || with == bySmaller && open(w.done[i]) {
				// Without the ranges or cases, nothing holds that rests on them.
				w.todo[i], w.prints[i], w.done[i] = w.plain[i].Obligation, w.plain[i].print, outcome{}
				delete(w.plain, i)
			} else if w.done[i].proved && !noted {
				w.done[i].err = w.kept.storeRanges(w.plain[i].Obligation, w.plain[i].print, w.loops[from].list)
			}
		}
		if noted {
			delete(w.loops, from) // other claims may need ranges that the note lacks
		}
		if !held {
			for i := at[0]; i < at[1]; i++ {
				w.done[i].dropped = true
			}
		}
	}
	for _, d := range w.done {
		if !d.proved && !d.dropped {
			left++
		}
	}
	return left
}

// search is one way to look for a proof: with what the steps say, or also with
// lemmas that no step calls.
type search struct {
	alone func(*kernel.Env, kernel.Sequent) *kernel.Step
	with  func(*kernel.Env, kernel.Sequent, []*prover.Helper) *kernel.Step
}

var (
	quick      = search{alone: prover.Quick}
	steady     = search{alone: prover.Steady}
	patient    = search{alone: prover.Prove}
	helpedSoon = search{with: prover.HelpedSoon}
	helped     = search{with: prover.Helped}
)

func (w *work) settle(o *Obligation, name print, how search) outcome {
	if w.loops == nil && o.from != nil {
		if noted := w.kept.loadRanges(o, name); noted != nil {
			return outcome{noted: noted}
		}
	}
	if proof := w.kept.load(o, name); proof != nil && kernel.Check(o.Env, o.Sequent, proof) == nil {
		return outcome{proved: true, reused: true}
	}
	env := o.Env
	if proof := w.kept.load(o, withHelp(name)); proof != nil {
		if h := w.helpers.at(o.from); h != nil && kernel.Check(h.env, o.Sequent, proof) == nil {
			return outcome{proved: true, reused: true}
		}
	}
	var proof *kernel.Step
	if how.alone != nil {
		proof = how.alone(env, o.Sequent)
	} else if h := w.helpers.at(o.from); h != nil {
		env, name = h.env, withHelp(name)
		proof = how.with(env, o.Sequent, h.by)
	}
	if proof == nil {
		return outcome{}
	}
	if err := kernel.Check(env, o.Sequent, proof); err != nil {
		return outcome{err: fmt.Errorf("the kernel rejected a proof of %q at %s: %w", o.What, o.Pos, err)}
	}
	return outcome{proved: true, err: w.kept.store(o, name, proof)}
}

func failure(o *Obligation) *core.Diagnostic {
	d := &core.Diagnostic{
		Pos: o.Pos, Code: "unproved", Function: o.Fn, Goal: show(o.Env, o.Sequent.Goal),
		Message: "cannot prove that " + o.What,
	}
	for _, h := range o.Sequent.Hyps {
		d.Facts = append(d.Facts, show(o.Env, h))
	}
	return d
}
