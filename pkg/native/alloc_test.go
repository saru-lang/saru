package native

import (
	"math/rand"
	"slices"
	"testing"
)

// What is taken grows by one life after the other, and is what all of them take together.
func TestSpansJoin(t *testing.T) {
	r := rand.New(rand.NewSource(1))
	for range 2000 {
		takes := func(in []span) (out [90]bool) {
			for _, s := range in {
				for i := s.from; i < s.to; i++ {
					out[i] = true
				}
			}
			return out
		}
		var lists [3][]span
		for i := range lists {
			for at := r.Intn(9); at < 70; at += 1 + r.Intn(20) {
				s := span{at, at + 1 + r.Intn(9)}
				lists[i], at = append(lists[i], s), s.to
			}
		}
		a, b, c := lists[0], lists[1], lists[2]
		before := slices.Clone(a)
		merged := merge(merge(a, b), c)
		if !slices.Equal(a, before) {
			t.Fatalf("merge has changed %v to %v", before, a)
		}
		if grown := with(with(with(nil, a), b), c); !slices.Equal(grown, merged) {
			t.Fatalf("%v, %v and %v give %v, and one after the other %v", a, b, c, merged, grown)
		}
		in, all := takes(merged), [3][90]bool{takes(a), takes(b), takes(c)}
		shares := false
		for i := range in {
			if in[i] != (all[0][i] || all[1][i] || all[2][i]) {
				t.Fatalf("%v, %v and %v give %v", a, b, c, merged)
			}
			shares = shares || all[0][i] && all[1][i]
		}
		if overlap(a, b) != shares || overlap(b, a) != shares {
			t.Fatalf("overlap of %v and %v is not %t", a, b, shares)
		}
	}
}
