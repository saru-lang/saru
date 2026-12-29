package prover

import (
	"fmt"
	"math/rand"
	"slices"
	"testing"

	. "github.com/saru-lang/saru/pkg/kernel"
)

// Branches of a search share the lists behind their classes. So each class has to have the
// members and users of all that were joined for as long as a branch lasts, whatever branches
// within it joined, and what it had before when the branch is left.
func TestBranchesLeaveClassesAsTheyWere(t *testing.T) {
	const terms = 9
	thing := Sort("Thing")
	env := &Env{Defs: map[string]*Def{}, Data: map[Sort]*Data{}, Opaque: map[Sort]bool{thing: true}}
	for seed := range 40 {
		r := rand.New(rand.NewSource(int64(seed)))
		s := newSearch(env, newNotes(newSaid()), try{folded, 1, 1 << 30, 0, false})
		add := func(f *Term) *result {
			s.next++
			return s.add(s.next-1, f, 0)
		}
		var things []*Term
		uses := map[int][]int{}
		for i := range terms {
			x := Var(fmt.Sprint("x", i), thing)
			things = append(things, x)
			for k := range r.Intn(4) {
				use := App(fmt.Sprintf("use%d of %d", k, i), Int, x)
				uses[i] = append(uses[i], use.Key())
				if r := add(Le(use, Num(int64(k)))); r != nil {
					t.Fatal("the facts are said to be wrong")
				}
			}
		}
		class := make([]int, terms) // by a list of their own
		for i := range class {
			class[i] = i
		}
		check := func(when string) {
			t.Helper()
			for i, x := range things {
				var members, users, wantMembers, wantUsers []int
				for _, m := range s.eq.group(s.eq.rootOf(x)) {
					members = append(members, m.Key())
				}
				for _, u := range s.eq.users[s.eq.find(x)] {
					users = append(users, u.t.Key())
				}
				for j, c := range class {
					if c == class[i] {
						wantMembers, wantUsers = append(wantMembers, things[j].Key()), append(wantUsers, uses[j]...)
					}
				}
				for _, l := range [][]int{members, users, wantMembers, wantUsers} {
					slices.Sort(l)
				}
				if !slices.Equal(members, wantMembers) || !slices.Equal(slices.Compact(users), wantUsers) {
					t.Fatalf("seed %d, %s: x%d is with %v, used in %v, and not %v, %v", seed, when, i, members, users, wantMembers, wantUsers)
				}
			}
		}
		var within func(deep int)
		within = func(deep int) {
			for range 1 + r.Intn(3) {
				was, a, b := slices.Clone(class), r.Intn(terms), r.Intn(terms)
				s.branch(func() *result {
					if a != b {
						if r := add(Eq(things[a], things[b])); r != nil {
							t.Fatal("two things are said to differ")
						}
					}
					for i := range class {
						if was[i] == was[b] {
							class[i] = was[a]
						}
					}
					check("after a join")
					if deep > 1 {
						within(deep - 1)
						check("after the branches within")
					}
					return &result{uses: map[int]bool{}} // the search has nothing to do here
				})
				class = was
				check("after the branch")
			}
		}
		check("at first")
		within(5)
	}
}
