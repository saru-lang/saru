package verify

import (
	"maps"
	"path"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/kernel"
	"github.com/saru-lang/saru/pkg/prover"
)

// Order has a number for each function, so that lemmas are used only for what
// comes after them. Proofs that lean on each other would show nothing.
var Order map[string]int

// OrderOf puts what a function calls ahead of it.
func OrderOf(prog *core.Program) map[string]int {
	out := map[string]int{}
	seen := map[string]bool{}
	var visit func(f *core.Fn)
	visit = func(f *core.Fn) {
		if f == nil || seen[f.Name] {
			return
		}
		seen[f.Name] = true
		for _, n := range f.Calls {
			visit(prog.Fn(n))
		}
		out[f.Name] = len(out)
	}
	// Lemmas first, so that code can use all of them.
	for _, proof := range []bool{true, false} {
		for _, f := range prog.Fns {
			if f.Proof == proof {
				visit(f)
			}
		}
	}
	return out
}

func fileOf(p core.Pos) string { return path.Dir(p.File) }

// helped gives an environment in which a search may use the lemmas that come
// before f, and what f itself says of smaller cases.
func (g *gen) helped(f *core.Fn) *kernel.Env {
	auto := &kernel.Def{Name: prover.AutoName, Sort: kernel.Int}
	add := func(k *kernel.Lemma, says []*kernel.Term) {
		ps := prover.PatternsOf(k, says)
		if ps == nil {
			return
		}
		prover.Patterns.Store(k, ps)
		auto.Lemmas = append(auto.Lemmas, k)
	}
	form := func(l *core.Fn, mark string) (k *kernel.Lemma, in env, requires, ensures []*kernel.Term) {
		k, in = &kernel.Lemma{Whole: true}, env{}
		for _, p := range l.Params {
			in[p.Name] = kernel.Var(p.Name+mark, sortOf(p.Type))
			k.Params = append(k.Params, in[p.Name])
		}
		for _, c := range g.requires(l, in) {
			requires = append(requires, c.f)
		}
		for _, c := range g.ensures(l, in, in, nil, true) {
			ensures = append(ensures, c.f)
		}
		k.Claim = kernel.And(ensures...)
		if len(requires) > 0 {
			k.Claim = kernel.Implies(kernel.And(requires...), k.Claim)
		}
		return
	}
	if prover.Trial("induction") && f.Proof && len(f.Decreases) > 0 {
		k, in, _, says := form(f, "~")
		k.Claim = kernel.Implies(smaller(g.meanings(f.Decreases, in), g.meanings(f.Decreases, g.entry)), k.Claim)
		add(k, says)
	}
	if at, ok := Order[f.Name]; ok && prover.Trial("lemmas") {
		if g.known == nil {
			g.known = map[string]*kernel.Lemma{}
		}
		for _, l := range g.prog.Fns {
			n, ok := Order[l.Name]
			if !ok || n >= at || !l.Proof || l.Missing || l == f || strings.HasPrefix(l.Name, "[") {
				continue
			}
			if !prover.Trial("all") && fileOf(l.Pos) != fileOf(f.Pos) {
				continue
			}
			k := g.known[l.Name]
			if k == nil {
				var says []*kernel.Term
				k, _, _, says = form(l, "")
				g.known[l.Name] = k
				prover.Patterns.Store(k, prover.PatternsOf(k, says))
			}
			if ps, _ := prover.Patterns.Load(k); len(ps.([][]*kernel.Term)) > 0 {
				auto.Lemmas = append(auto.Lemmas, k)
			}
		}
	}
	if len(auto.Lemmas) == 0 {
		return g.env
	}
	out := &kernel.Env{Defs: maps.Clone(g.env.Defs), Data: g.env.Data, Opaque: g.env.Opaque, Computed: g.env.Computed}
	out.Defs[prover.AutoName] = auto
	return out
}
