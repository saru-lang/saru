package verify

import (
	"maps"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/kernel"
	"github.com/saru-lang/saru/pkg/prover"
)

// ofAnyBytes says of a claim that fails in a proof only because a list of bytes may hold any numbers
// there, which one of code does not, what to require.
func (c *claim) ofAnyBytes() string {
	if c.from == nil || !c.from.fn.Proof {
		return ""
	}
	g, f := c.from.g.apart(c.from.env), *c.from.fn
	f.Locals = map[string]core.Param{}
	in := env{}
	for _, p := range f.Params {
		in[p.Name] = kernel.Var(p.Name, g.sortOf(p.Type))
		p.Type = ofCode(p.Type)
		f.Locals[p.Name] = p
	}
	g.fn = &f
	sq := c.all()
	more := g.narrow(&state{env: in}, sq.Goal)
	if len(more) == 0 || prover.Glance(c.Env, kernel.Sequent{Hyps: append(slices.Clip(sq.Hyps), more...), Goal: sq.Goal}, prover.NewEffort(prover.Limit)) == nil {
		return ""
	}
	goal := bare(c.reads().write(sq.Goal))
	if strings.ContainsAny(goal, "!'~…#@") {
		goal = "that"
	}
	return "a proof speaks of all values, also of bytes beyond 0 to 255, which code never has; require " + goal + " here, and code that calls this shows it by itself"
}

// ofCode gives the type that code has where a proof has lists of numbers for bytes.
func ofCode(t *core.Type) *core.Type {
	if t == nil || t.Elem == nil {
		return t
	}
	own := *t
	if own.Elem = ofCode(t.Elem); t.Shown() == "bytes" {
		own.Elem = &core.Type{Kind: core.U8}
	}
	return &own
}

// lacks says what kind of step may be missing, where that can be told from where the rules for
// written steps stop.
func (c *claim) lacks() string {
	l, in := prover.Lacks(c.Env, c.all(), c.names...)
	if says := c.leaving(in); says != "" {
		return says
	}
	if l.Kind == prover.NothingKnown {
		return ""
	}
	of := bare(c.reads().write(l.Of))
	if strings.ContainsAny(of, "!'~…") || strings.Contains(of, " /") {
		return "" // what nobody has written
	}
	switch l.Kind {
	case prover.Computing:
		if op, is := strings.CutPrefix(l.By, "float "); is {
			return of + " cannot be computed, since no proof knows what the " + op + " of two f64 gives; they can be compared, and f64(n) and f64.trunc are known"
		}
		by := core.Plain(l.By)
		return of + " cannot be computed, since " + by + " has only a promise; assert what it gives, and before that what each call of " + by + " in it gives"
	case prover.Multiplying:
		return "nothing is known by itself of " + of + ", a product of two unknowns; call a lemma about it, or one of the laws int.productIsNotNegative, int.productGrows and int.productIsWithin"
	case prover.Opening:
		return "the meaning of a call is taken once, and it leads to " + of + ", which stays as it is; assert what that is equal to, or call a lemma about it"
	case prover.Choosing:
		says := "it is known that " + of + ", but not which; prove the claim for each case"
		if first := bare(c.reads().write(l.Of.Args[0])); len(l.Of.Args) == 2 && len(of) <= 80 {
			return says + ", with `if " + first + ":` and `else:`"
		}
		return says + ", with if, elif and else"
	}
	return ""
}

// fewCases is how many of the conditions that lead to a case a note names.
const fewCases = 3

// leaving names the case that is left by the conditions of the ifs that lead there, as far as the
// user can write them.
func (c *claim) leaving(path []*kernel.Term) string {
	var in []string
	for _, f := range path {
		if f.Op != kernel.OpAnd || len(f.Args) != 2 || f.Args[1].Op != kernel.OpEq || f.Args[1].Args[0].Op != kernel.OpIte {
			continue
		}
		if f = f.Args[0]; f.Op == kernel.OpAnd || f.Op == kernel.OpOr || f.Op == kernel.OpNot && f.Args[0].Op != kernel.OpForall && f.Args[0].Op != kernel.OpApp {
			continue
		}
		if says := bare(c.reads().write(f)); len(says) <= 80 && !strings.ContainsAny(says, "!'~…#@\"") && !strings.Contains(says, " /") && !slices.Contains(in, says) {
			in = append(in, says)
		}
	}
	if len(in) == 0 {
		return ""
	}
	in = in[max(0, len(in)-fewCases):]
	last := len(in) - 1
	where := strings.Join(in[:last], ", ")
	if last > 0 {
		where += " and "
	}
	return "nothing shows it where " + where + in[last] + "; assert what the claim needs there, or that this case cannot be"
}

// replaced gives the places at which a claim reads lists of which elements are replaced, each with
// the places of these.
func replaced(goal *kernel.Term) (out []reading) {
	been := map[*kernel.Term]bool{}
	var in func(t *kernel.Term)
	in = func(t *kernel.Term) {
		if been[t] {
			return
		}
		been[t] = true
		if t.Op == kernel.OpAt && t.Args[0].Op == kernel.OpSet && t.Args[1].Closed() {
			r := reading{at: t.Args[1]}
			for l := t.Args[0]; l.Op == kernel.OpSet; l = l.Args[0] {
				r.changed = append(r.changed, l.Args[1])
			}
			slices.Reverse(r.changed)
			out = append(out, r)
		}
		for _, a := range t.Args {
			in(a)
		}
	}
	in(goal)
	return out
}

// reading is the place of an element that is read, and the places of those that were replaced.
type reading struct {
	at      *kernel.Term
	changed []*kernel.Term
}

// mostReplaced is how many replaced elements a note names.
const mostReplaced = 3

// whichPlace says of a claim that reads a list with replaced elements at a place that may be one of
// these, or none, that it has to be told which. No invariant could say that.
func (c *claim) whichPlace() string {
	sq := c.all()
	shows := func(goal *kernel.Term, hyps ...*kernel.Term) bool {
		return prover.Glance(c.Env, kernel.Sequent{Hyps: hyps, Goal: goal}, prover.NewEffort(prover.Limit)) != nil
	}
	as := c.reads()
	as.words = map[int]string{}
	for _, name := range slices.Backward(slices.Sorted(maps.Keys(c.here))) {
		if t := c.here[name]; simple.MatchString(name) && t.Op == kernel.OpVar {
			as.words[t.Key()] = name
		}
	}
	for _, r := range replaced(sq.Goal) {
		var others []*kernel.Term
		var places []string
		for _, i := range r.changed {
			is := kernel.Eq(r.at, i)
			if shows(is, sq.Hyps...) {
				others = nil
				break
			}
			if text := bare(as.write(i)); !shows(kernel.Not(is), sq.Hyps...) && !slices.Contains(places, text) {
				others, places = append(others, kernel.Not(is)), append(places, text)
			}
		}
		at := bare(as.write(r.at))
		if len(others) == 0 || len(places) > mostReplaced || strings.ContainsAny(at+strings.Join(places, ""), "!'~…#@") {
			continue
		}
		cases := "`if " + at + " == " + places[0] + ":`"
		for _, p := range places[1:] {
			cases += ", `elif " + at + " == " + p + ":`"
		}
		cases += " and `else:`"
		if !shows(sq.Goal, others...) && !shows(sq.Goal, append(slices.Clip(sq.Hyps), others...)...) {
			return "elements of the list were replaced, and nothing here says whether " + at + " is " + strings.Join(places, " or ") + "; prove the claim for each case, with " + cases
		}
		none := at + " is not " + places[0]
		if last := len(places) - 1; last > 0 {
			none = at + " is neither " + strings.Join(places[:last], ", ") + " nor " + places[last]
		}
		return "this holds where " + none + ", and nothing here says that; assert it, or prove the claim for each case, with " + cases
	}
	return ""
}
