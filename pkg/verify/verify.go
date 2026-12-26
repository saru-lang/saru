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
	took           time.Duration
	err            error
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
	settleAll := func(env *kernel.Env, sq kernel.Sequent) {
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
	for _, o := range todo {
		settleAll(o.Env, o.Sequent)
	}
	for _, d := range doubts {
		for _, way := range d.ways {
			settleAll(d.env, way)
		}
	}
	each := func(visit func(i int)) {
		var next atomic.Int64
		var wg sync.WaitGroup
		for range cap(turns) {
			wg.Go(func() {
				for i := int(next.Add(1)) - 1; i < len(todo); i = int(next.Add(1)) - 1 {
					visit(i)
				}
			})
		}
		wg.Wait()
	}
	prints, by := make([]print, len(todo)), &printer{}
	each(func(i int) { InTurn(func() { prints[i] = by.of(todo[i]) }) })
	kept := openLibrary(opt.Proofs, opt.Std, time.Now())
	kept.want(todo, prints)
	done := make([]outcome, len(todo))
	attempt := func(prove prove, patience int) (open int) {
		failed, left := map[string]*atomic.Int64{}, map[string]*atomic.Int64{}
		for _, o := range todo {
			if left[o.Fn] == nil {
				left[o.Fn] = &atomic.Int64{}
			}
			left[o.Fn].Add(1)
			if failed[o.Fn] == nil {
				failed[o.Fn] = &atomic.Int64{}
			}
			if opt.First {
				failed[o.Fn] = failed[todo[0].Fn]
			}
		}
		each(func(i int) {
			if done[i].proved || done[i].err != nil {
				left[todo[i].Fn].Add(-1)
				return
			}
			InTurn(func() {
				defer func() {
					if left[todo[i].Fn].Add(-1) > 0 {
						return
					}
					if err := kept.close(todo[i]); err != nil && done[i].err == nil {
						done[i].err = err
					}
				}()
				failures := failed[todo[i].Fn]
				if done[i].untried = int(failures.Load()) >= patience; done[i].untried {
					return
				}
				start, before := time.Now(), done[i].took
				done[i] = settle(todo[i], prints[i], kept, prove)
				done[i].took = before + time.Since(start)
				if !done[i].proved {
					failures.Add(1)
				}
			})
		})
		for _, d := range done {
			if !d.proved {
				open++
			}
		}
		return open
	}
	allowed := patience
	if opt.First {
		allowed = 1
	}
	some := len(todo)
	if opt.First && opt.Quick {
		some = 1 // a trial needs to know no more
	}
	left := attempt(prover.Quick, some)
	if left > 0 && !opt.Quick {
		left = attempt(prover.Steady, allowed)
	}
	if left > 0 {
		open := map[string]bool{}
		for i, d := range done {
			if !d.proved {
				name, _, _ := strings.Cut(todo[i].Fn, "[")
				open[name] = true
			}
		}
		// The search for a wrong result takes seconds, so it waits until a
		// claim looks like one.
		if !opt.Wrong(open) && !opt.Quick {
			attempt(prover.Prove, allowed)
		}
	}
	if err := kept.save(); err != nil {
		return nil, err
	}
	empty, err := founded(doubts)
	if err != nil {
		return nil, err
	}
	r := &Report{Empty: empty}
	for i, d := range done {
		if d.err != nil {
			return nil, d.err
		}
		r.Slowest = append(r.Slowest, Timing{todo[i].Pos, todo[i].What, d.took})
		if d.untried {
			r.Untried++
			continue
		}
		if !d.proved {
			r.Failures = append(r.Failures, failure(todo[i]))
			continue
		}
		r.Proved++
		if d.reused {
			r.Reused++
		}
	}
	if AllTimes != nil {
		AllTimes(r.Slowest)
	}
	sort.Slice(r.Slowest, func(i, j int) bool { return r.Slowest[i].Took > r.Slowest[j].Took })
	r.Slowest = r.Slowest[:min(len(r.Slowest), 5)]
	return r, nil
}

// AllTimes sees how long each claim took, in the order of the claims.
var AllTimes func([]Timing)

type prove func(*kernel.Env, kernel.Sequent) *kernel.Step

func settle(o *Obligation, name print, kept *library, prove prove) outcome {
	if Describe != nil {
		if proof := kept.load(o, name); proof != nil {
			describe(o, proof)
			return outcome{proved: true, reused: true}
		}
	}
	if proof := kept.load(o, name); proof != nil && kernel.Check(o.Env, o.Sequent, proof) == nil {
		return outcome{proved: true, reused: true}
	}
	proof := prove(o.Env, o.Sequent)
	if proof == nil {
		return outcome{}
	}
	if err := kernel.Check(o.Env, o.Sequent, proof); err != nil {
		return outcome{err: fmt.Errorf("the kernel rejected a proof of %q at %s: %w", o.What, o.Pos, err)}
	}
	return outcome{proved: true, err: kept.store(o, name, proof)}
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
