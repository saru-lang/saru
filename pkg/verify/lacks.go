package verify

import (
	"strings"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/prover"
)

// lacks says what kind of step may be missing, where that can be told from where the rules for
// written steps stop.
func (c *claim) lacks() string {
	l := prover.Lacks(c.Env, c.all())
	if l.Kind == prover.NothingKnown {
		return ""
	}
	of := bare(c.reads().write(l.Of))
	if strings.ContainsAny(of, "!'~…") || strings.Contains(of, " /") {
		return "" // what nobody has written
	}
	switch l.Kind {
	case prover.Computing:
		by := core.Plain(l.By)
		return of + " cannot be computed, since " + by + " has only a promise; assert what it gives, and before that what each call of " + by + " in it gives"
	case prover.Multiplying:
		return "nothing is known by itself of " + of + ", a product of two unknowns; call a law or a lemma that says what the proof needs of it"
	case prover.Opening:
		return "the meaning of a call is taken once, and it leads to " + of + ", which stays as it is; assert what that is equal to, or call a lemma about it"
	case prover.Choosing:
		return "it is known that " + of + ", but not which; prove the claim for each case, with if and else"
	}
	return ""
}
