package verify

import (
	"cmp"
	"fmt"
	"maps"
	"regexp"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/kernel"
)

// Kept is a loop with what Saru found of it, beside the invariants that it has in the file.
type Kept struct {
	Pos      core.Pos `json:"position"`
	Function string   `json:"function"`
	// Holds is what is true each time ahead of the condition.
	Holds []string `json:"holds"`
	// changes has the variables that get another value in it.
	changes []string
}

// ofHidden is the variable of a loop that has no name for its place.
var ofHidden = regexp.MustCompile(`\.at\d+(@\d+)?`)

// tells keeps for messages what was found of a loop. Where many ways lead to it, that is what
// holds on all of them.
func (r *ranging) tells(some []guess) {
	at := maps.Clone(r.start.env)
	heads := map[string]string{} // what the loop changes, as the head has it
	change := func(name string) {
		if v := at[name]; v != nil {
			at[name] = kernel.Var(name+"@head", v.Sort)
			heads[name+"@head"] = name
		}
	}
	eachAssigned(r.loop.Then, change)
	for _, n := range r.names {
		change(n)
	}
	var holds []string
	for _, x := range some {
		f := r.says(x, at)
		if howLong(f, mostWritten) > mostWritten {
			continue
		}
		if says := r.inWords(tidy(f), heads); says != "" && !slices.Contains(holds, says) {
			holds = append(holds, says)
		}
	}
	l := r.gen.loops
	for i, k := range l.kept {
		if k.Pos == r.loop.Pos {
			l.kept[i].Holds = slices.DeleteFunc(k.Holds, func(says string) bool { return !slices.Contains(holds, says) })
			return
		}
	}
	l.kept = append(l.kept, Kept{r.loop.Pos, r.gen.name, holds, slices.Sorted(maps.Values(heads))})
}

// tidy writes sums with each part once, in the order in which the parts first stand in it.
func tidy(t *kernel.Term) *kernel.Term {
	if t.Op != kernel.OpAdd && t.Op != kernel.OpMul {
		args := make([]*kernel.Term, len(t.Args))
		changed := false
		for i, a := range t.Args {
			args[i] = tidy(a)
			changed = changed || args[i] != a
		}
		if !changed {
			return t
		}
		return remade(t, args)
	}
	p := t.Poly()
	place := map[int]int{}
	var walk func(t *kernel.Term)
	walk = func(t *kernel.Term) {
		if _, ok := place[t.Key()]; !ok {
			place[t.Key()] = len(place)
		}
		if t.Op == kernel.OpAdd || t.Op == kernel.OpMul {
			for _, a := range t.Args {
				walk(a)
			}
		}
	}
	walk(t)
	parts := slices.Clone(p.Parts)
	slices.SortFunc(parts, func(a, b kernel.Part) int { return cmp.Compare(place[a.Key], place[b.Key]) })
	var out *kernel.Term
	put := func(x *kernel.Term) {
		if out == nil {
			out = x
		} else {
			out = kernel.Add(out, x)
		}
	}
	for _, x := range parts {
		atom := x.Atom
		if atom.Op == kernel.OpMul { // of two that are no numbers
			atom = kernel.Mul(tidy(atom.Args[0]), tidy(atom.Args[1]))
		} else {
			atom = tidy(atom)
		}
		if !x.By.IsInt64() || x.By.Int64() != 1 {
			atom = kernel.Mul(kernel.BigNum(x.By), atom)
		}
		put(atom)
	}
	if out == nil || p.Const.Sign() != 0 {
		put(kernel.BigNum(p.Const))
	}
	return out
}

// inWords writes a claim with the names of the program. What a variable was ahead of the loop is
// told apart from what it is at the head, and where two values would still read alike it gives "".
func (r *ranging) inWords(f *kernel.Term, heads map[string]string) string {
	changes := map[string]bool{}
	for _, n := range heads {
		changes[n] = true
	}
	names := map[string]*kernel.Term{}
	taken := map[string]bool{}
	sorts := map[string]kernel.Sort{}
	var in func(t *kernel.Term)
	in = func(t *kernel.Term) {
		if t.Op == kernel.OpVar {
			sorts[t.Name] = t.Sort
		}
		for _, a := range t.Args {
			in(a)
		}
	}
	in(f)
	for n := range f.Free() {
		word := heads[n]
		if word == "" {
			if word = ofRound.ReplaceAllString(n, "$1"); changes[word] {
				if e := r.entry[word]; e != nil && e.Op == kernel.OpVar && e.Name == n {
					word = "old(" + word + ")"
				} else {
					word = "(" + word + " ahead of the loop)"
				}
			}
		}
		if ofHidden.MatchString(word) {
			if word = "round"; heads[n] == "" {
				word = "(outer round)"
			}
		}
		if taken[word] {
			return ""
		}
		taken[word], names[n] = true, kernel.Var(word, sorts[n])
	}
	words := func(t *kernel.Term) string {
		as := &writer{Env: r.env, names: map[string]string{}, used: taken}
		return ofRound.ReplaceAllString(bare(as.write(t)), "$1")
	}
	if f = f.Subst(names); f.Op == kernel.OpEq && words(f.Args[0]) == words(f.Args[1]) { // long values are cut
		return ""
	}
	return words(f)
}

// told is how many loops a message speaks of, and of how many claims about each.
const (
	toldLoops  = 2
	toldClaims = 4
)

// speaksOf says whether a claim is about something that one of these loops changes. What is said
// of the loops helps with no other one, whose reason is elsewhere.
func (l *loops) speaksOf(at core.Pos, goal *kernel.Term) bool {
	for n := range goal.Free() {
		n = ofRound.ReplaceAllString(n, "$1")
		if slices.ContainsFunc(l.ahead(at), func(k Kept) bool { return slices.Contains(k.changes, n) }) {
			return true
		}
	}
	return false
}

// ahead gives the loops that lead to a place, the nearest one first.
func (l *loops) ahead(at core.Pos) (out []Kept) {
	for _, k := range l.kept {
		if k.Pos.File == at.File && k.Pos.Line <= at.Line {
			out = append(out, k)
		}
	}
	slices.SortStableFunc(out, func(a, b Kept) int { return cmp.Compare(b.Pos.Line, a.Pos.Line) })
	return out
}

// nearest says what was found of the loops that lead to a claim, for one that has no proof.
func (l *loops) nearest(at core.Pos) string {
	before := l.ahead(at)
	var says []string
	for _, k := range before[:min(toldLoops, len(before))] {
		switch n := len(k.Holds); {
		case n == 0:
			says = append(says, fmt.Sprintf("nothing was found that holds in each round of the loop in line %d", k.Pos.Line))
		case n > toldClaims:
			says = append(says, fmt.Sprintf("of the loop in line %d it was found that %s, and %d more, which `check --json` lists", k.Pos.Line, strings.Join(k.Holds[:toldClaims], ", "), n-toldClaims))
		default:
			says = append(says, fmt.Sprintf("of the loop in line %d it was found that %s", k.Pos.Line, strings.Join(k.Holds, ", ")))
		}
	}
	if len(says) == 0 {
		return ""
	}
	return strings.Join(says, "; ") + "; this claim does not follow from that, so an invariant has to say what of it is true of the part that is done"
}
