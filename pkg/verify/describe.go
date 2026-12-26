package verify

import (
	"path/filepath"
	"slices"

	"github.com/saru-lang/saru/pkg/kernel"
)

// Described is what a trial learns of a claim and its proof.
type Described struct {
	Fn, File, What string
	Line           int
	Top, Lhs, Rhs  string
	Ops, Apps      []string
	Rules          map[string]int
	Unfolds        []string
	Frame          bool
	Hyps, Used     int
	IntEq          bool
}

var Describe func(Described)

var opNames = []string{"Var", "Num", "Add", "Mul", "Div", "Mod", "Ite", "Len", "At", "Set", "App", "True", "False", "Le", "Eq", "Not", "And", "Or", "Forall", "Con", "Field", "Tag", "Empty", "Push", "Concat", "Slice", "Rank"}
var ruleNames = []string{"Linear", "Contradiction", "Conj", "Split", "Inst", "Skolem", "Unfold", "IteCases", "LenNonNegative", "ListRead", "ListLen", "DivMod", "Congruence", "Chain", "ConFacts", "TagRange", "DataDiffer", "ListDiffer", "RankNonNegative", "RankPart", "Product", "Decide", "Promised", "Known", "Regroup", "Sliced", "Adjoin", "Compute", "SliceEnds", "PushesMatch", "Lucas"}

func describe(o *Obligation, step *kernel.Step) {
	d := Described{Fn: o.Fn, File: filepath.Base(o.Pos.File), Line: o.Pos.Line, What: o.What, Rules: map[string]int{}, Hyps: len(o.Sequent.Hyps)}
	g := o.Sequent.Goal
	d.Top = opNames[g.Op]
	if g.Op == kernel.OpEq {
		d.Lhs, d.Rhs, d.IntEq = opNames[g.Args[0].Op], opNames[g.Args[1].Op], g.Args[0].Sort == kernel.Int
		a, b := g.Args[0], g.Args[1]
		d.Frame = a.Op == b.Op && a.Name == b.Name && (a.Op == kernel.OpApp || a.Op == kernel.OpAt || a.Op == kernel.OpField)
	}
	seen := map[*kernel.Term]bool{}
	var walk func(t *kernel.Term)
	walk = func(t *kernel.Term) {
		if seen[t] {
			return
		}
		seen[t] = true
		n := opNames[t.Op]
		if t.Op == kernel.OpMul && t.Args[0].Op != kernel.OpNum && t.Args[1].Op != kernel.OpNum {
			n = "Nonlinear"
		}
		if !slices.Contains(d.Ops, n) {
			d.Ops = append(d.Ops, n)
		}
		if t.Op == kernel.OpApp && !slices.Contains(d.Apps, t.Name) {
			d.Apps = append(d.Apps, t.Name)
		}
		for _, a := range t.Args {
			walk(a)
		}
	}
	walk(g)
	used := map[int]bool{}
	var steps func(s *kernel.Step)
	steps = func(s *kernel.Step) {
		d.Rules[ruleNames[s.Rule]]++
		for _, h := range s.Hyps {
			used[h] = true
		}
		for _, c := range s.Coefs {
			used[c.Hyp] = true
		}
		if s.Rule == kernel.Unfold && s.Terms[0].Op == kernel.OpApp && !slices.Contains(d.Unfolds, s.Terms[0].Name) {
			d.Unfolds = append(d.Unfolds, s.Terms[0].Name)
		}
		for _, n := range s.Next {
			steps(n)
		}
	}
	steps(step)
	for h := range used {
		if h >= 0 && h < d.Hyps {
			d.Used++
		}
	}
	Describe(d)
}
