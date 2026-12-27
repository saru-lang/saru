package main

import (
	"strings"
	"testing"
)

const some = `std::a 1000000 List[T].f
std::a 2000000 g
std::b 3000000 f
`

func TestListOnlyShrinks(t *testing.T) {
	took := map[string]int{"g": 800000}
	l, err := readList(some)
	if err != nil {
		t.Fatal(err)
	}
	if of := l.of("std::a"); len(of) != 2 || of["List[T].f"] != 1000000 {
		t.Errorf("std::a may take %v", of)
	}
	kept := map[string]bool{"List[T].f": true, "g": true}
	if out := l.compare("std::a", took, kept, true); len(out) != 0 || l.changed {
		t.Errorf("proofs were kept, so nobody knows, and this is said: %q", out)
	}
	if out := l.compare("std::a", took, nil, false); len(out) != 2 || l.changed {
		t.Errorf("one entry is not needed and one too high, and this is said: %q", out)
	}
	if out := l.compare("std::a", took, nil, true); len(out) != 0 || l.String() != "std::a 900000 g\nstd::b 3000000 f\n" {
		t.Errorf("the list is now %q and %q is said", l, out)
	}
	if out := l.compare("std::a", took, nil, false); len(out) != 0 {
		t.Errorf("the entry is right now, and this is said: %q", out)
	}
}

func TestListIsInOrder(t *testing.T) {
	l, err := readList(overText)
	if err != nil {
		t.Fatal(err)
	}
	if l.String() != overText {
		t.Error("the entries are not in order")
	}
	for _, e := range l.entries {
		if !strings.HasPrefix(e.module, "std::") {
			t.Errorf("%s is no module of the library", e.module)
		}
	}
}
