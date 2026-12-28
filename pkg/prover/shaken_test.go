package prover

import (
	"fmt"
	"math/rand"
	"path/filepath"
	"slices"
	"testing"

	"github.com/saru-lang/saru/pkg/kernel"
)

// otherNames gives terms with other names for all that is not a quantifier's.
func otherNames(r *rand.Rand) func(t *kernel.Term) *kernel.Term {
	done, names := map[*kernel.Term]*kernel.Term{}, map[string]string{}
	var again func(t *kernel.Term) *kernel.Term
	again = func(t *kernel.Term) *kernel.Term {
		if x, ok := done[t]; ok {
			return x
		}
		x := &kernel.Term{Op: t.Op, Sort: t.Sort, Name: t.Name, Num: t.Num, Variant: t.Variant, Index: t.Index}
		if t.Op == kernel.OpVar && !kernel.IsBound(t.Name) {
			if names[t.Name] == "" {
				names[t.Name] = fmt.Sprintf("%c%d", 'a'+r.Intn(26), r.Int())
			}
			x.Name = names[t.Name]
		}
		for _, a := range t.Args {
			x.Args = append(x.Args, again(a))
		}
		done[t] = x
		return x
	}
	return again
}

// Neither the names nor the order of what is known, nor what has nothing to do with a claim,
// decide whether it is shown.
func TestWrittenIsNoMatterOfOrder(t *testing.T) {
	files, _ := filepath.Glob("testdata/written/*.claim")
	from := map[string][]*kernel.Term{} // what the others know of numbers and lists of them
	var most []string
	for _, f := range files {
		_, sq, _ := readClaim(t, f)
		for _, h := range sq.Hyps {
			if plainFact(h) && len(from[f]) < 20 {
				from[f] = append(from[f], h)
			}
		}
		most = append(most, f)
	}
	slices.SortStableFunc(most, func(a, b string) int { return len(from[b]) - len(from[a]) })
	for _, f := range files {
		t.Run(filepath.Base(f), func(t *testing.T) {
			t.Parallel()
			env, sq, _ := readClaim(t, f)
			want := withoutLimit(env, sq) != nil
			other := from[most[0]]
			if f == most[0] {
				other = from[most[1]]
			}
			if len(other) < 10 {
				t.Fatal("too few facts to add:", len(other))
			}
			for seed := range 6 {
				r := rand.New(rand.NewSource(int64(seed)))
				now := kernel.Sequent{Hyps: slices.Clone(sq.Hyps), Goal: sq.Goal}
				said := "in another order"
				if seed%3 == 1 {
					said = "with other names"
					name := otherNames(r)
					for i, h := range now.Hyps {
						now.Hyps[i] = name(h)
					}
					now.Goal = name(now.Goal)
				}
				if seed%3 == 2 {
					said = "with more facts"
					name := otherNames(r) // which are others than those of the claim
					for _, h := range other {
						now.Hyps = append(now.Hyps, name(h))
					}
				}
				r.Shuffle(len(now.Hyps), func(i, j int) { now.Hyps[i], now.Hyps[j] = now.Hyps[j], now.Hyps[i] })
				if got := withoutLimit(env, now) != nil; got != want {
					t.Errorf("%s (%d) it is shown: %v", said, seed, got)
				}
			}
		})
	}
}

// plainFact says that a fact speaks of numbers and lists of them only, which every claim knows.
func plainFact(f *kernel.Term) bool {
	s := f.Sort
	for s.Elem() != "" {
		s = s.Elem()
	}
	return (s == kernel.Int || s == kernel.Bool) && f.Op != kernel.OpApp && !slices.ContainsFunc(f.Args, func(a *kernel.Term) bool { return !plainFact(a) })
}
