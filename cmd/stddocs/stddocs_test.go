package main

import (
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/toolchain"
)

var library = func() func(t *testing.T) []*Module {
	all, err := modules()
	return func(t *testing.T) []*Module {
		if err != nil {
			t.Fatal(err)
		}
		return all
	}
}()

func find(t *testing.T, module string) *Module {
	for _, m := range library(t) {
		if m.Name == module {
			return m
		}
	}
	t.Fatalf("there is no module %s", module)
	return nil
}

func TestOnlyWhatProgramsCanUse(t *testing.T) {
	t.Parallel()
	for name, want := range map[string]bool{"std::strings": true, "std::net::http": true, "std::internal::h2": false, "std::syscall": false} {
		if public(name) != want {
			t.Errorf("public(%q) is %v", name, !want)
		}
	}
}

// Each item says the line on which its name stands, and has a place of its own.
func TestPlaces(t *testing.T) {
	t.Parallel()
	for _, m := range library(t) {
		b, err := os.ReadFile(filepath.Join("../..", m.File))
		if err != nil {
			t.Fatal(err)
		}
		lines := strings.Split(string(b), "\n")
		ids := map[string]bool{}
		each(m.Items, func(i *Item) {
			if ids[i.ID] {
				t.Errorf("%s has two places %s", m.Name, i.ID)
			}
			ids[i.ID] = true
			// A field of an impl has the line of its type.
			if at := lines[i.Line-1]; !strings.Contains(at, i.Name) && !strings.Contains(at, i.Of) {
				t.Errorf("%s:%d has no %s: %s", m.File, i.Line, i.Name, at)
			}
		})
	}
}

// saru doc finds with the types of a program what this command finds by its form.
func TestSameAsDoc(t *testing.T) {
	t.Parallel()
	for _, name := range []string{"errors", "time", "strings", "io"} {
		r, err := toolchain.Doc("std::"+name, "")
		if err != nil || len(r.Diagnostics) > 0 {
			t.Fatal(err, r)
		}
		var want, got []string
		for _, e := range r.Exports {
			want = append(want, e.Name)
			if e.Kind == "fn" || e.Kind == "law" {
				want[len(want)-1] += " in proofs"
			}
		}
		for _, i := range find(t, name).Items {
			got = append(got, i.Name)
			if i.Proof {
				got[len(got)-1] += " in proofs"
			}
		}
		if !slices.Equal(got, want) {
			t.Errorf("%s has\n%v\nand saru doc says\n%v", name, got, want)
		}
	}
}

func TestReading(t *testing.T) {
	t.Parallel()
	_, top, err := read("std/a/spec.sa", `# What it is for.

use std::errors

# Finds one.
fn find(
    xs: List[int],  # in any order
    of: int,
) -> at: Result[int, errors.Problem]:
    require len(xs) > 0
    ensure at is Ok
    return Ok(0)
`, map[string]string{})
	if err != nil {
		t.Fatal(err)
	}
	d := top[1]
	r := &reader{Module: &Module{}, ids: map[string]int{}}
	i := r.function(d, nil, true)
	for _, c := range []struct{ name, got, want string }{
		{"the module", d.in.top(), "What it is for."},
		{"the comment", i.Doc, "Finds one."},
		{"the declaration", plain(i.Sig), "fn find(xs: List[int], of: int) -> at: Result[int, errors.Problem]"},
		{"the result", plain(i.Gives), "Result[int, errors.Problem]"},
		{"the promises", plain(i.Promises), "require len(xs) > 0\nensure at is Ok"},
		{"the answer", plain(i.Body), "return Ok(0)"},
	} {
		if c.got != c.want {
			t.Errorf("%s: want %q, got %q", c.name, c.want, c.got)
		}
	}
}

// A name leads to its declaration, also where another file has the use line for it.
func TestLinks(t *testing.T) {
	t.Parallel()
	to := map[string]string{}
	each(find(t, "net::http").Items, func(i *Item) {
		for _, p := range i.Gives {
			if p.To != "" {
				to[plain(i.Gives)] = p.To
			}
		}
	})
	if got := to["List[url.Field]"]; got != "net/url#Field" {
		t.Errorf("url.Field leads to %q", got)
	}
}

func TestFirstWord(t *testing.T) {
	t.Parallel()
	for name, want := range map[string]string{"formatRfc3339": "format", "len": "len", "isEmpty": "is", "HttpServer": "http", "HTTPServer": "http", "P256": "p256", "sha256": "sha256"} {
		if got := firstWord(name); got != want {
			t.Errorf("the first word of %s is %q, and want %q", name, got, want)
		}
	}
}
