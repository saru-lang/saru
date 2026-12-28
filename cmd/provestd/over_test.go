package main

import (
	"os"
	"slices"
	"testing"

	"github.com/saru-lang/saru/std"
)

func TestListOnlyShrinks(t *testing.T) {
	took := map[string]int{"g": 800000}
	l := &list{entries: []std.Allowance{{Module: "std::a", Fn: "List[T].f", Most: 1000000}, {Module: "std::a", Fn: "g", Most: 2000000}, {Module: "std::b", Fn: "f", Most: 3000000}}}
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
	entries, err := std.Allowances()
	if err != nil {
		t.Fatal(err)
	}
	text, err := os.ReadFile("../../std/" + std.OverFile)
	if err != nil {
		t.Fatal(err)
	}
	if l := (&list{entries: entries}); l.String() != string(text) {
		t.Error("the entries are not in order")
	}
	modules := std.Modules()
	for _, e := range entries {
		if !slices.Contains(modules, e.Module) {
			t.Errorf("%s is no module of the library", e.Module)
		}
	}
}
