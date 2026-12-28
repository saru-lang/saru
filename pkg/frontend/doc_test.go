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
		"std/builtin/map Map":        "pub impl getOr(self, key: K, missing: V) -> view V from self, missing:",
		"std/builtin/set Set":        "pub impl add(mut self, x: T) -> bool:",
		"std/builtin/string string":  "pub impl from(move text: bytes) -> Option[string]:",
		"std/builtin/string char":    "pub impl countBytes(self) -> n: int:",
		"std/collections/sorted Map": "# It is there only where K can be copied.\n    pub impl keys[K: Clone](self) -> List[K]:",
	} {
		if !strings.Contains(types[of], "\n    "+method+"\n") {
			t.Errorf("%s has no line %q:\n%s", of, method, types[of])
		}
	}
}

// What a caller cannot see in a signature is said, and nothing where it says it all.
func TestWhereViewsLook(t *testing.T) {
	t.Parallel()
	const spec = `fn either(a: string, b: string) -> string:
    return a

fn longer(a: string, b: string) -> string:
    ensure result == a or result == b

fn word(a: string) -> string:
    return "word"

fn every(names: List[string]) -> List[string]:
    return names

fn same(names: List[string]) -> List[string]:
    return names

fn first(names: List[string], other: string) -> string:
    ensure result == (names[0] if len(names) > 0 else other)

fn count(a: string) -> int:
    ensure result >= 0
`
	const code = `pub impl either(a: string, b: string) -> view string from a, b:
    return a

pub impl longer(a: string, b: string) -> view string from a, b:
    return a if a.countBytes() > b.countBytes() else b

pub impl word(a: string) -> view string:
    return "word"

pub impl every(names: List[view string]) -> List[view string]:
    return names.clone()

pub impl same(names: List[view string]) -> view List[view string]:
    return names

pub impl first(names: List[view string], other: string) -> view string from names, other:
    return names[0] if len(names) > 0 else other

pub impl count(a: string) -> int:
    return a.countBytes()
`
	es, d := Exports(&Package{Path: "m", Files: map[string]string{"spec.sa": spec, "m.sa": code}}, "", std.Module)
	if d != nil {
		t.Fatal(d)
	}
	want := map[string]string{
		"either": "into a",
		"word":   "at what lasts",
		"every":  "where those in names look",
		"first":  "into other, or where those in names look",
	}
	for _, e := range es {
		_, says, _ := strings.Cut(e.Text, "# A view in the result looks only ")
		says, _, _ = strings.Cut(says, ".\n")
		if says != want[e.Name] {
			t.Errorf("%s says %q and not %q:\n%s", e.Name, says, want[e.Name], e.Text)
		}
		delete(want, e.Name)
	}
	if len(want) > 0 {
		t.Errorf("not shown: %v", want)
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

// A method that asks more of a parameter of its type says for which types it is there.
func TestWhereMethodsAreThere(t *testing.T) {
	t.Parallel()
	of := &part{head: []string{"pub type Pool[T, K: Ordered](items: List[T], keys: List[K]):"}}
	for head, want := range map[string]string{
		"fn len(self) -> int:":                                         "",
		"fn each[T: Clone](self) -> List[T]:":                          "# It is there only where T can be copied.",
		"fn least[T: Ordered + Clone, K: Clone](self, other: T) -> T:": "# It is there only where T implements Ordered and can be copied and K can be copied.",
		"fn same[U: Clone](self, other: U) -> U:":                      "",
	} {
		if got := asksMore(of, &part{head: []string{"    " + head}}); got != want {
			t.Errorf("%s: %q, not %q", head, got, want)
		}
	}
}
