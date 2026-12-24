package verify

import (
	"fmt"
	"os"
	"path/filepath"
	"runtime"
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
	// Cache is where proofs are kept. Shared is the same for claims of the
	// standard library, which many packages have in common.
	Cache, Shared string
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
	todo := Obligations(prog, opt.StdProved)
	if opt.Only != "" {
		todo = slices.DeleteFunc(todo, func(o *Obligation) bool { return !Named(o.Fn, opt.Only) })
	}
	for _, o := range todo {
		for _, f := range o.Sequent.Assumptions() {
			f.Settle()
		}
		o.Sequent.Goal.Settle()
		for _, d := range o.Env.Defs {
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
	for _, at := range []string{opt.Cache, opt.Shared} {
		if at != "" {
			if err := os.MkdirAll(at, 0o755); err != nil {
				return nil, err
			}
		}
	}
	shelves, prints := map[string]*shelf{}, &printer{}
	shelve := func(o *Obligation) string {
		name := shelfOf(o.Pos.File)
		if opt.Shared != "" && strings.HasPrefix(o.Pos.File, "std/") {
			return filepath.Join(opt.Shared, name)
		}
		return filepath.Join(opt.Cache, name)
	}
	for _, o := range todo {
		if at := shelve(o); shelves[at] == nil {
			shelves[at] = openShelf(at)
		}
	}
	done := make([]outcome, len(todo))
	attempt := func(prove prove, patience int) (open int) {
		failed := map[string]*atomic.Int64{}
		for _, o := range todo {
			if failed[o.Fn] == nil {
				failed[o.Fn] = &atomic.Int64{}
			}
			if opt.First {
				failed[o.Fn] = failed[todo[0].Fn]
			}
		}
		var next atomic.Int64
		var wg sync.WaitGroup
		for range max(1, runtime.NumCPU()/2) {
			wg.Go(func() {
				for i := next.Add(1) - 1; int(i) < len(todo); i = next.Add(1) - 1 {
					if done[i].proved || done[i].err != nil {
						continue
					}
					failures := failed[todo[i].Fn]
					if done[i].untried = int(failures.Load()) >= patience; done[i].untried {
						continue
					}
					start, before := time.Now(), done[i].took
					done[i] = settle(todo[i], prints.of(todo[i]), shelves[shelve(todo[i])], prove)
					done[i].took = before + time.Since(start)
					if !done[i].proved {
						failures.Add(1)
					}
				}
			})
		}
		wg.Wait()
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
	left := attempt(prover.Quick, len(todo))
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
	for _, s := range shelves {
		if err := s.save(); err != nil {
			return nil, err
		}
	}
	r := &Report{}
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
	sort.Slice(r.Slowest, func(i, j int) bool { return r.Slowest[i].Took > r.Slowest[j].Took })
	r.Slowest = r.Slowest[:min(len(r.Slowest), 5)]
	return r, nil
}

type prove func(*kernel.Env, kernel.Sequent) *kernel.Step

func settle(o *Obligation, name print, kept *shelf, prove prove) outcome {
	if proof := kept.load(name); proof != nil && kernel.Check(o.Env, o.Sequent, proof) == nil {
		return outcome{proved: true, reused: true}
	}
	proof := prove(o.Env, o.Sequent)
	if proof == nil {
		return outcome{}
	}
	if err := kernel.Check(o.Env, o.Sequent, proof); err != nil {
		return outcome{err: fmt.Errorf("the kernel rejected a proof of %q at %s: %w", o.What, o.Pos, err)}
	}
	return outcome{proved: true, err: kept.store(name, proof)}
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
