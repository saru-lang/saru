package verify

import (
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
	l := prover.Lacks(c.Env, c.all(), c.names...)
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
