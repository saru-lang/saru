package verify

import (
	"bytes"
	"cmp"
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"regexp"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/kernel"
)

// A search goes by all that is known at a claim, so a line that is added for something else can end
// it. For whoever wrote a claim whose proof was only found by searching, what that proof went by
// is kept beside it, by the words of the claim alone. When the claim fails one day, the message
// says what to write. It proves nothing, and whether a claim passes never depends on it.

// foundHead begins such a note, which stands on the shelf of the function like a proof.
const foundHead = "found "

// mostNamed is how many steps the message names, and longestStep how long one may be.
const mostNamed, longestStep = 6, 120

// asFound names the note for a claim. It goes by the text, as another line may give the variables of
// the claim other numbers, and by the directory of the program: all programs of a person share the
// shelf of a function by its name, and what was found in another one was not found here.
func (j *job) asFound(o *Obligation) print {
	return sha256.Sum256([]byte(foundHead + j.opt.Home + "\n" + o.What + "\n" + numbered.ReplaceAllString(o.says(), "")))
}

var numbered = regexp.MustCompile(`@\d+`)

func (o *Obligation) says() string { return bare(o.reads().write(o.Sequent.Goal)) }

// remembers keeps what the proof of a claim went by, if nobody wrote its steps.
func (j *job) remembers(c *claim, env *kernel.Env, sq kernel.Sequent, proof *kernel.Step) error {
	if j.opt.Std || j.opt.Quick || core.Foreign(c.Pos.File) || !IsWritten(c.Fn) {
		return nil
	}
	steps := c.wentBy(env, sq, proof)
	if len(steps) == 0 {
		return nil
	}
	text, err := json.Marshal(steps)
	if err != nil {
		return err
	}
	return j.kept.keep(c.Obligation, j.asFound(c.Obligation), append([]byte(foundHead), text...))
}

// foundBefore says what a search went by that once found a proof of a claim, or gives "". Where a
// claim that reads the same is proved now, it may have been that one.
func (j *job) foundBefore(c *claim) string {
	if j.opt.Std || j.opt.Quick || core.Foreign(c.Pos.File) {
		return ""
	}
	name := j.asFound(c.Obligation)
	if slices.ContainsFunc(j.claims, func(o *claim) bool { return o.proved && j.asFound(o.Obligation) == name }) {
		return ""
	}
	k := readShelf(j.kept.shelf(c.Obligation).file, map[print]bool{name: true})[name]
	if k == nil {
		return ""
	}
	text, ok := bytes.CutPrefix(k.proof, []byte(foundHead))
	var steps []string
	if !ok || json.Unmarshal(text, &steps) != nil || len(steps) == 0 {
		return ""
	}
	return "a search found a proof of this before, and what is known here has changed since; write what that proof went by: " + strings.Join(steps, "; ")
}

var aName = regexp.MustCompile(`^[A-Za-z_][\w.]*$`)

// IsWritten says that the program has a function by this name, and not the compiler alone.
func IsWritten(fn string) bool { return aName.MatchString(Plain(fn)) && !strings.Contains(fn, "'") }

// wentBy gives the steps of a proof that the claim does not name itself: the cases that it went
// through, the lemmas that it called, and the calls that it took for what they mean.
func (c *claim) wentBy(env *kernel.Env, sq kernel.Sequent, proof *kernel.Step) []string {
	as, facts, native := c.reads(), &madeBy{env: env, given: sq.Assumptions(), of: map[*kernel.Step][]*kernel.Term{}}, map[int]bool{}
	var see func(t *kernel.Term)
	see = func(t *kernel.Term) {
		if !native[t.Key()] {
			native[t.Key()] = true
			for _, a := range t.Args {
				see(a)
			}
		}
	}
	see(sq.Goal)
	type step struct {
		text       string
		order, nth int
	}
	var out []step
	forAny := map[string]string{}
	add := func(order int, format string, ts ...*kernel.Term) {
		texts := make([]any, len(ts))
		for i, t := range ts {
			text := bare(as.write(t))
			for _, sk := range anyOne.FindAllString(text, -1) {
				if forAny[sk] == "" {
					forAny[sk] = []string{"k", "m", "k2", "m2"}[min(len(forAny), 3)]
				}
				text = strings.ReplaceAll(text, sk, forAny[sk])
			}
			if strings.ContainsAny(text, "'!#") || len(text) > longestStep {
				return // nobody can write that
			}
			texts[i] = text
		}
		text := fmt.Sprintf(format, texts...)
		if !slices.ContainsFunc(out, func(s step) bool { return s.text == text }) {
			out = append(out, step{text: text, order: order, nth: len(out)})
		}
	}
	atom := func(t *kernel.Term) bool {
		return t.Op != kernel.OpOr && t.Op != kernel.OpAnd && !(t.Op == kernel.OpNot && (t.Args[0].Op == kernel.OpAnd || t.Args[0].Op == kernel.OpOr))
	}
	var walk func(s *kernel.Step)
	walk = func(s *kernel.Step) {
		if s == nil {
			return
		}
		switch {
		case s.Rule == kernel.Split && len(s.Next) == 2:
			facts.path = append(facts.path, s)
			first := facts.fact(s.Out)
			facts.path = facts.path[:len(facts.path)-1]
			if first == nil {
				break
			}
			if first.Op == kernel.OpAnd && len(first.Args) > 0 && atom(first.Args[0]) {
				add(0, "if %s: ... else: ...", positive(first.Args[0]))
			} else if atom(first) {
				add(0, "if %s: ... else: ...", positive(first))
			}
		case s.Rule == kernel.ListDiffer:
			// The place where two lists would differ stands for any one.
			if f := facts.fact(s.Hyps[0]); f != nil && f.Op == kernel.OpNot && f.Args[0].Op == kernel.OpEq {
				of := len(out)
				add(-1, "assert all(%[1]s[k] == %[2]s[k] for k in range(len(%[1]s))): ...", f.Args[0].Args...)
				if len(out) == of && !slices.ContainsFunc(out, func(s step) bool { return s.text == byElement }) {
					out = append(out, step{text: byElement, order: -1, nth: of})
				}
			}
		case s.Rule == kernel.Known && len(s.Terms) >= 2:
			if name := Plain(s.Terms[0].Name); aName.MatchString(name) && len(s.Terms[0].Args) == 0 {
				args := make([]string, len(s.Terms)-2)
				for i := range args {
					args[i] = "%s"
				}
				add(1, name+"("+strings.Join(args, ", ")+")", s.Terms[2:]...)
			}
		case s.Rule == kernel.Unfold && !native[s.Terms[0].Key()] && IsWritten(s.Terms[0].Name):
			add(2, "an assert of what %s is", s.Terms[0])
		}
		facts.path = append(facts.path, s)
		for _, next := range s.Next {
			walk(next)
		}
		facts.path = facts.path[:len(facts.path)-1]
	}
	walk(proof)
	slices.SortStableFunc(out, func(a, b step) int { return cmp.Or(a.order-b.order, a.nth-b.nth) })
	texts := []string{}
	for _, s := range out[:min(len(out), mostNamed)] {
		texts = append(texts, s.text)
	}
	if len(forAny) > 0 && len(texts) > 0 && out[0].order >= 0 {
		texts = append([]string{"assert all(... for k in range(...)): ... for any one k"}, texts...)
	}
	return texts
}

// madeBy finds the facts of a proof by their numbers. It asks for what a step gives only where
// somebody needs it, as some steps stand for long computations.
type madeBy struct {
	env   *kernel.Env
	given []*kernel.Term
	path  []*kernel.Step // that lead to the step at hand
	of    map[*kernel.Step][]*kernel.Term
}

func (m *madeBy) fact(id int) *kernel.Term {
	if id < 0 {
		return nil // a step that goes by nothing
	}
	if id < len(m.given) {
		return m.given[id]
	}
	for _, s := range slices.Backward(m.path) {
		if s.Out > id {
			continue
		}
		facts, known := m.of[s]
		if !known {
			scope := map[int]*kernel.Term{}
			for _, h := range s.Hyps {
				scope[h] = m.fact(h)
			}
			branches, _ := kernel.Apply(m.env, scope, s)
			facts = slices.Concat(branches...)
			m.of[s] = facts
		}
		if id -= s.Out; id < len(facts) {
			return facts[id]
		}
		break
	}
	return nil
}

const byElement = "assert all(a[k] == b[k] for k in range(len(a))): ... for the two lists a and b"

// anyOne finds the names that a proof gives to what stands for any one.
var anyOne = regexp.MustCompile(`\bsk!\d+`)

func positive(t *kernel.Term) *kernel.Term {
	if t.Op == kernel.OpNot {
		return t.Args[0]
	}
	return t
}
