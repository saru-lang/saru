package main

import "testing"

// Each item is in one part, or a release could make something slower unseen.
func TestParts(t *testing.T) {
	met := map[int]int{}
	for _, part := range []string{"0/3", "1/3", "2/3"} {
		some, err := choose(benches, nil, part)
		if err != nil {
			t.Fatal(err)
		}
		if len(some) < len(benches)/3 {
			t.Errorf("part %s has %d of %d", part, len(some), len(benches))
		}
		for _, b := range some {
			met[b.which]++
		}
	}
	for _, b := range benches {
		if met[b.which] != 1 {
			t.Errorf("%s, %s is in %d parts", b.module, b.what, met[b.which])
		}
	}
	if some, err := choose(benches, []string{"crypto/sha3"}, "1/2"); err != nil || len(some) != 1 || some[0].what != "1 MB" {
		t.Errorf("the second half of crypto/sha3 is %v, %v", some, err)
	}
	for _, part := range []string{"3/3", "-1/3", "1", "x"} {
		if _, err := choose(benches, nil, part); err == nil {
			t.Errorf("%s is a part", part)
		}
	}
}
