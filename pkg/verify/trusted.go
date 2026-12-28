package verify

import (
	"maps"
	"slices"
	"strings"
	"sync"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/kernel"
)

// rests has what the proofs of a check rest on, by the names of defs and lemmas.
type rests struct {
	lock  sync.Mutex
	names map[string]bool
}

func (r *rests) on(proof *kernel.Step) {
	r.lock.Lock()
	defer r.lock.Unlock()
	if r.names == nil {
		r.names = map[string]bool{}
	}
	r.add(proof)
}

func (r *rests) add(s *kernel.Step) {
	if s.Rule == kernel.Known || s.Rule == kernel.Promised || s.Rule == kernel.Unfold {
		r.names[strings.TrimPrefix(s.Terms[0].Name, "lemma ")] = true
	}
	for _, next := range s.Next {
		r.add(next)
	}
}

// trusted names what of the package has claims of its own and was only taken at its word: what
// the functions at hand call, and what their proofs rest on.
func (w *work) trusted(prog *core.Program, jobs []*job) []string {
	seen, out := map[string]bool{}, map[string]bool{}
	proved := map[string]bool{}
	for _, j := range jobs {
		proved[Plain(j.fn)] = true
		if f := prog.Fn(j.fn); f != nil {
			for _, n := range f.Calls {
				seen[n] = true
			}
		}
	}
	maps.Copy(seen, w.rests.names)
	take := func(name string, pos core.Pos, claims bool) {
		if n := Plain(name); claims && !core.Foreign(pos.File) && pos.Made == 0 && !proved[n] {
			out[n] = true
		}
	}
	for n := range seen {
		if f := prog.Fn(n); f != nil {
			take(n, f.Pos, !f.Mistaken && (f.Proof || len(f.Ensures) > 0 || f.Implements != nil))
		} else if d := prog.Def(n); d != nil {
			take(n, d.Pos, len(d.Checks) > 0 || len(d.Decreases) > 0)
		}
	}
	return slices.Sorted(maps.Keys(out))
}
