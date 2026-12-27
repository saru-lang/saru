package verify

import (
	"fmt"
	"path"
	"slices"
	"sync"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/kernel"
	"github.com/saru-lang/saru/pkg/prover"
)

// doubt is a way in which a promise can be proved and say nothing: no input or
// no return ever gets to where it counts. That is so if what is known in each of
// the ways contradicts itself.
type doubt struct {
	fn, code, message string
	pos               core.Pos
	ways              []kernel.Sequent
	env               *kernel.Env
}

func (g *gen) doubt(pos core.Pos, code, message string, ways ...*state) {
	d := &doubt{fn: g.name, code: code, message: message, pos: pos, env: g.env}
	for _, st := range ways {
		d.ways = append(d.ways, kernel.Sequent{Hyps: st.hyps, Goal: kernel.False()})
	}
	g.doubts = append(g.doubts, d)
}

// promised gives the first of some clauses that stands in spec.sa, where people
// rely on it.
func promised(es []*core.Expr) *core.Expr {
	i := slices.IndexFunc(es, func(e *core.Expr) bool { return path.Base(e.Pos.File) == "spec.sa" })
	if i < 0 {
		return nil
	}
	return es[i]
}

// promisedRequire gives a require of f that people rely on. A lemma may require
// what cannot be, to show just that.
func promisedRequire(f *core.Fn) *core.Expr {
	if f.Implements != nil {
		return promised(f.Implements.Requires)
	}
	return promised(f.Requires)
}

// Promised says that spec.sa promises something of f.
func Promised(f *core.Fn) bool {
	return !f.Proof && (f.Implements != nil || promised(f.Ensures) != nil)
}

// NeverReturns says that f promises false of its return, and so to have none.
func NeverReturns(f *core.Fn) bool {
	es := f.Ensures
	if f.Implements != nil {
		es = append(es[:len(es):len(es)], f.Implements.Checks...)
	}
	return slices.ContainsFunc(es, func(e *core.Expr) bool { return e.Kind == core.Truth && e.Name == "False" })
}

// founded gives the doubts that a proof confirms. Little effort goes into each,
// because nearly none is.
func founded(doubts []*doubt) ([]*core.Diagnostic, error) {
	found, failed := make([]*core.Diagnostic, len(doubts)), make([]error, len(doubts))
	var wg sync.WaitGroup
	for i, d := range doubts {
		wg.Go(func() {
			InTurn(func() {
				for _, way := range d.ways {
					effort := prover.NewEffort(prover.Limit)
					proof := prover.AtOnce(d.env, way, effort)
					if proof == nil {
						proof = prover.Soon(d.env, way, effort)
					}
					if proof == nil {
						return
					}
					if err := kernel.Check(d.env, way, proof); err != nil {
						failed[i] = fmt.Errorf("the kernel rejected a proof that %s: %w", d.message, err)
						return
					}
				}
				found[i] = &core.Diagnostic{Pos: d.pos, Code: d.code, Function: d.fn, Message: d.message}
			})
		})
	}
	wg.Wait()
	for _, err := range failed {
		if err != nil {
			return nil, err
		}
	}
	return slices.DeleteFunc(found, func(d *core.Diagnostic) bool { return d == nil }), nil
}
