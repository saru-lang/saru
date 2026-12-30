package verify

import (
	"slices"
	"sort"
	"strings"
	"time"

	"github.com/saru-lang/saru/pkg"
	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/kernel"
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
	// Searched has the claims whose proof was only found by searching. A step that is written
	// out in full is not among them, and a change elsewhere can end what a search finds.
	Searched []Claim
	// GaveUp is how many claims were too much for the rules for written steps.
	GaveUp int
	// Untried counts the claims left after enough others of their function had
	// failed.
	Untried int
	// Over has the functions that needed more than FunctionLimit, or a claim of
	// theirs more than its limit, and how much they took.
	Over map[string]int
	// Recalled has the functions of which some proof was kept. What was spent in vain
	// before it was found is not known, so Over may lack them.
	Recalled map[string]bool
	// Trusted has the functions and lemmas of the package that the proofs rest on and of
	// which nothing was proved, because Options.Only named another one.
	Trusted []string
	// Steps is what the search for all proofs took, also of those that were kept.
	Steps int
	// Costliest has the functions that took the most of it.
	Costliest []Cost
	// Took has all functions.
	Took []Cost
	// Loops has what was found of loops for claims that need it.
	Loops []Kept
}

// Claim is something that was to be proved.
type Claim struct {
	Pos      core.Pos `json:"position"`
	Function string   `json:"function"`
	What     string   `json:"what"`
	// Steps is what the search for its proof took.
	Steps int `json:"steps,omitempty"`
}

// Cost is how many steps the proofs of a function took.
type Cost struct {
	Pos      core.Pos `json:"position"`
	Function string   `json:"function"`
	Steps    int      `json:"steps"`
}

type Options struct {
	// Proofs is the directory where proofs are kept for all packages.
	Proofs string
	// Home is the directory of the program, or "" if nobody says.
	Home string
	// Std says that the program is itself a module of the standard library.
	Std bool
	// Only names a function whose claims alone are proved.
	Only string
	// First stops at the first function with a claim that stays unproved.
	First bool
	// Allowed has what some functions may take together, also for one claim, where
	// that is more than the limits. Nobody but the library has such functions.
	Allowed map[string]int
	// Among says which functions to look at by their place, or is nil for all.
	Among func(core.Pos) bool
	// Quick leaves out the ways to search that few claims need, and what is known where
	// one failed.
	Quick bool
	// Tries learns which proofs are used, or is nil. If this is one of the tries, it is Apart:
	// it uses no others, and what it finds is only for the next ones.
	Tries *Tries
	Apart bool
	// StdProved says that the claims of the standard library were proved before.
	StdProved bool
	// Credulous takes every question about the head of a loop for true, for a test of what is
	// done with claims that do not hold.
	Credulous bool
	// Alone names the claims to look at by their function, their place and what they say, or is nil
	// for all, for a test that has a false one. What the others say is taken for known behind them
	// as ever.
	Alone func(fn string, at core.Pos, what string) bool
	// Wrong gives an input that shows that a function is wrong, or "". It is asked
	// about functions with claims that stay open.
	Wrong func(fn string) string
	// Weak says of a function for which Wrong gives nothing why no proof can show a claim
	// of it, or "", and gives the place of that claim.
	Weak func(fn string) (says string, claim core.Pos)
	// Found is told of the failures of each function as soon as they are known. It
	// is not called twice at once.
	Found func(failures []*core.Diagnostic)
	// Begun is told how many functions are done, of how many, and which one is next.
	Begun func(done, all int, fn string)
}

const (
	// patience is how many claims of a function may fail before the others are left
	// for later. Whoever works on it can only fix a few at a time, and a claim that
	// cannot be proved takes the longest.
	patience = 4

	// FunctionLimit is what is shared by the claims of a function may take: what is sought for the
	// ranges of loops, and the ways through it. It is about a second on an ordinary processor.
	FunctionLimit = 700000

	// mostTogether is what the claims of a function may take in all. Each has a limit of its own, and
	// this is far more than a function takes that somebody writes. It is there so that a check ends.
	mostTogether = 5 * FunctionLimit
)

// Named says whether full, such as "map.Map[K, V].find", is what a person means
// by name, such as "find" or "Map.find".
func Named(full, name string) bool { return strings.HasSuffix("."+Plain(full), "."+name) }

// Plain leaves out the types that a function is for.
func Plain(full string) string {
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
	return plain.String()
}

// Verify proves every obligation. The kernel checks each proof whatever its
// origin.
func Verify(prog *core.Program, opt Options) (*Report, error) {
	todo, doubts := claims(prog, opt.StdProved, opt.Allowed, opt.Among)
	if opt.Only != "" {
		todo = slices.DeleteFunc(todo, func(o *Obligation) bool { return !o.alone && !Named(o.Fn, opt.Only) })
		doubts = slices.DeleteFunc(doubts, func(d *doubt) bool { return !Named(d.fn, opt.Only) })
	}
	if opt.Alone != nil {
		doubts = nil
		todo = slices.DeleteFunc(todo, func(o *Obligation) bool { return !opt.Alone(o.Fn, o.Pos, o.What) })
	}
	if opt.Among != nil {
		doubts = nil
		todo = slices.DeleteFunc(todo, func(o *Obligation) bool {
			if o.alone {
				return false
			}
			if o.from != nil {
				return !opt.Among(o.from.fn.Pos)
			}
			return !opt.Among(o.Pos)
		})
	}
	envs := map[*kernel.Env]bool{} // most claims have the same
	for _, d := range doubts {
		for _, way := range d.ways {
			settleFacts(way)
		}
		envs[d.env] = true
	}
	for _, o := range todo {
		settleFacts(o.all())
		envs[o.Env] = true
	}
	for env := range envs {
		settleEnv(env)
	}
	w := &work{
		opt: opt, by: &printer{search: pkg.Search()}, kept: openLibrary(opt, time.Now()),
		helpers: &helpers{stated: map[*core.Fn]*helper{}, of: map[*way]*help{}},
	}
	jobs := w.jobs(todo)
	w.recall(jobs)
	if err := w.all(jobs); err != nil {
		return nil, err
	}
	r := &Report{Empty: founded(doubts), Over: map[string]int{}, Recalled: map[string]bool{}}
	for _, j := range jobs {
		r.Proved, r.Reused, r.Untried, r.Steps = r.Proved+j.proved, r.Reused+j.reused, r.Untried+j.untried, r.Steps+j.spent+j.apart
		r.Failures = append(r.Failures, j.failures...)
		r.Loops = append(r.Loops, j.told...)
		if j.over && len(j.failures) == 0 {
			r.Over[j.fn] = max(j.spent, j.need())
		}
		for _, c := range j.claims {
			if c.gaveUp {
				r.GaveUp++
			}
			if c.proved && !c.decided && (opt.Std || !core.Foreign(c.Pos.File)) {
				r.Searched = append(r.Searched, Claim{c.Pos, j.fn, c.What, c.took})
			}
		}
		if slices.ContainsFunc(j.claims, func(c *claim) bool { return c.reused || c.noted != nil }) {
			r.Recalled[j.fn] = true
		}
		r.Costliest = append(r.Costliest, Cost{j.pos, j.fn, j.spent + j.apart})
	}
	if opt.Only != "" {
		r.Trusted = w.trusted(prog, jobs)
	}
	r.Took = slices.Clone(r.Costliest)
	sort.SliceStable(r.Costliest, func(i, k int) bool { return r.Costliest[i].Steps > r.Costliest[k].Steps })
	r.Costliest = r.Costliest[:min(len(r.Costliest), 5)]
	return r, nil
}

// settleAll prepares a claim and its environment for more than one processor.
func settleAll(env *kernel.Env, sq kernel.Sequent) {
	settleFacts(sq)
	settleEnv(env)
}

func settleFacts(sq kernel.Sequent) {
	for _, f := range sq.Hyps {
		f.Settle()
	}
	sq.Goal.Settle()
}

func settleEnv(env *kernel.Env) {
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

// failure says what was not proved, and with facts what is known there.
func failure(o *Obligation, facts bool) *core.Diagnostic {
	as := o.reads()
	d := &core.Diagnostic{
		Pos: o.Pos, Code: "unproved", Function: o.Fn, Goal: bare(as.write(o.Sequent.Goal)), Raw: show(o.Env, o.Sequent.Goal),
		Message: "cannot prove that " + o.What,
	}
	d.Said, d.Calls = o.said()
	if !facts {
		return d
	}
	for _, h := range o.Sequent.Hyps {
		as.inside = false
		if fact := bare(as.write(h)); !as.inside && !slices.Contains(d.Facts, fact) {
			d.Facts = append(d.Facts, fact)
		}
	}
	return d
}
