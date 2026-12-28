package frontend

import (
	"maps"
	"slices"
	"strings"
	"testing"

	"github.com/saru-lang/saru/std"
)

// std/builtin names each method that the compiler knows of a type of its own, but clone,
// which every value has.
func TestCompiledTypesNameTheirMethods(t *testing.T) {
	t.Parallel()
	has := map[string]bool{}
	for word, path := range compiled {
		m := &module{path: path}
		m.read(std.Module(path))
		if !slices.ContainsFunc(m.logic, func(d *typeDecl) bool { return d.Name == word }) {
			t.Errorf("%s does not declare %s", path, word)
		}
		for _, f := range m.contracts {
			_, name, _ := strings.Cut(f.Name, ".")
			has[name] = true
		}
		for _, s := range m.specs {
			t.Errorf("%s says something of %s, which nobody reads", path, s.Name)
		}
	}
	want := map[string]bool{creates: true, waits: true, results: true}
	maps.Copy(want, talks)
	maps.Copy(want, atomically)
	delete(want, twins)
	if !maps.Equal(has, want) {
		t.Errorf("std/builtin names %v, and the compiler has %v", slices.Sorted(maps.Keys(has)), slices.Sorted(maps.Keys(want)))
	}
}
