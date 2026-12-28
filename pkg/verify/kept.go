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
}

// ofHidden is the variable of a loop that has no name for its place.
var ofHidden = regexp.MustCompile(`\.at\d+(@\d+)?`)

// tells keeps for messages what was found of a loop. Where many ways lead to it, that is what
// holds on all of them.
func (r *ranging) tells(some []guess) {
	at := r.at
	if at == nil {
		at = maps.Clone(r.start.env)
		eachAssigned(r.loop.Then, func(name string) {
			if v := at[name]; v != nil {
				at[name] = kernel.Var(name, v.Sort)
			}
		})
	}
	var holds []string
	for _, x := range some {
		says := ofRound.ReplaceAllString(ofHidden.ReplaceAllString(show(r.env, tidy(r.says(x, at))), "round"), "$1")
		if !slices.Contains(holds, says) {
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
	l.kept = append(l.kept, Kept{r.loop.Pos, r.gen.name, holds})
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

// told is how many loops a message speaks of, and of how many claims about each.
const (
	toldLoops  = 2
	toldClaims = 4
)

// nearest says what was found of the loops that lead to a claim, for one that has no proof.
func (l *loops) nearest(at core.Pos) string {
	var before []Kept
	for _, k := range l.kept {
		if k.Pos.File == at.File && k.Pos.Line <= at.Line {
			before = append(before, k)
		}
	}
	slices.SortStableFunc(before, func(a, b Kept) int { return cmp.Compare(b.Pos.Line, a.Pos.Line) })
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
