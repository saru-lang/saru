package style

import (
	"fmt"
	"maps"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/std"
)

const allowed = "testdata/library.txt"

// The library has at most as many hints as testdata/library.txt says, by module and rule.
// The numbers only go down: with fewer hints this fails too, until STYLE=less has written
// the new ones.
func TestLibrary(t *testing.T) {
	t.Parallel()
	hints := map[string][]Hint{}
	for _, name := range std.Modules() {
		module := strings.ReplaceAll(name, "::", "/")
		files := map[string]string{}
		for file, text := range std.Module(module) {
			files[filepath.Base(file)] = text
		}
		for _, h := range Module(files) {
			at := name + " " + string(h.Rule)
			hints[at] = append(hints[at], h)
		}
	}
	text, err := os.ReadFile(allowed)
	if err != nil {
		t.Fatal(err)
	}
	most := map[string]int{}
	for line := range strings.Lines(string(text)) {
		var name, rule string
		var n int
		if _, err := fmt.Sscan(line, &name, &rule, &n); err != nil {
			t.Fatalf("%s: %q: %v", allowed, line, err)
		}
		most[name+" "+rule] = n
	}
	var fewer, now []string
	for _, at := range slices.Sorted(maps.Keys(hints)) {
		n := len(hints[at])
		if n > most[at] {
			var all strings.Builder
			for _, h := range hints[at] {
				fmt.Fprintf(&all, "\n%s:%d: %s", h.Pos.File, h.Pos.Line, h.Text)
			}
			t.Errorf("%s: %d hints, and %d are allowed. One of these is new:%s", at, n, most[at], &all)
		}
		now = append(now, fmt.Sprintf("%s %d\n", at, n))
	}
	for _, at := range slices.Sorted(maps.Keys(most)) {
		if len(hints[at]) < most[at] {
			fewer = append(fewer, fmt.Sprintf("%s %d, not %d", at, len(hints[at]), most[at]))
		}
	}
	switch {
	case t.Failed() || len(fewer) == 0:
	case os.Getenv("STYLE") == "less":
		if err := os.WriteFile(allowed, []byte(strings.Join(now, "")), 0o644); err != nil {
			t.Fatal(err)
		}
	default:
		t.Errorf("there are fewer hints now, so run STYLE=less go test ./pkg/style, which lowers %s:\n%s", allowed, strings.Join(fewer, "\n"))
	}
}

// gap begins the one kind of comment that the library has, and only in spec.sa.
const gap = "# What cannot be promised yet"

// head is in a comment at the start of a file with a license, or that a program writes.
var head = regexp.MustCompile(`Copyright|writes this file|go run \./cmd/`)

// What a comment would say, a promise or a name says in the library. Only what no
// promise can say yet stands in a comment, in spec.sa above what it is about.
func TestLibraryHasNoOtherComments(t *testing.T) {
	t.Parallel()
	for _, name := range std.Modules() {
		for file, text := range std.Module(strings.ReplaceAll(name, "::", "/")) {
			o, d := frontend.Sketch(file, text)
			if d != nil {
				t.Fatal(d)
			}
			for i := 0; i < len(o.Comments); {
				first := i
				var block strings.Builder
				for ; i < len(o.Comments) && o.Comments[i].Pos.Line == o.Comments[first].Pos.Line+i-first; i++ {
					block.WriteString(o.Comments[i].Text + "\n")
				}
				at := o.Comments[first].Pos
				if at.Line == 1 && head.MatchString(block.String()) {
					continue
				}
				if filepath.Base(file) != "spec.sa" || !strings.HasPrefix(block.String(), gap) {
					t.Errorf("%s:%d: a promise or a name says this, or a comment in spec.sa that begins with %q", file, at.Line, gap)
				}
			}
		}
	}
}
