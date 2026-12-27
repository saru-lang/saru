package frontend

import (
	"strings"
	"testing"

	"github.com/saru-lang/saru/std"
)

// Each module that programs can use is listed, also those behind types of the
// language, whose names mean something else everywhere else.
func TestExportsOfLibrary(t *testing.T) {
	t.Parallel()
	var modules []string
	for _, m := range std.Modules() {
		if std.Public(m) {
			modules = append(modules, strings.ReplaceAll(m, "::", "/"))
		}
	}
	root := &Package{Files: map[string]string{}, Shown: true}
	prog, d := Load(root.using(modules...), std.Module)
	if d != nil {
		t.Fatal(d)
	}
	types := map[string]string{}
	for _, m := range modules {
		es, d := exportsIn(prog, root, m, std.Module)
		if d != nil || len(es) == 0 {
			t.Errorf("%s has %d names: %v", m, len(es), d)
		}
		for _, e := range es {
			types[m+" "+e.Name] = e.Text
		}
	}
	for of, method := range map[string]string{
		"std/builtin/map Map":       "pub impl getOr(self, key: K, missing: V) -> view V from self, missing:",
		"std/builtin/set Set":       "pub impl add(mut self, x: T) -> bool:",
		"std/builtin/string string": "pub impl from(move b: bytes) -> Option[string]:",
		"std/builtin/string char":   "pub impl countBytes(self) -> n: int:",
	} {
		if !strings.Contains(types[of], "\n    "+method+"\n") {
			t.Errorf("%s has no line %q:\n%s", of, method, types[of])
		}
	}
}

func TestPublicModules(t *testing.T) {
	t.Parallel()
	for name, want := range map[string]bool{"std::uuid": true, "std::net::http": true, "std::internal::h2": false, "std::internal::syscall": false} {
		if std.Public(name) != want {
			t.Errorf("Public(%q) is %v", name, !want)
		}
	}
}
