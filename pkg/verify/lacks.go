package verify

import (
	"strings"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/prover"
)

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
