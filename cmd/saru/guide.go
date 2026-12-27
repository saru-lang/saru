package main

import (
	"errors"
	"fmt"
	"io"
	"slices"
	"strings"

	"github.com/saru-lang/saru/guide"
	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/std"
)

// showGuide prints a page of the guide, which is the first one without a name.
func showGuide(w io.Writer, names []string, asJSON bool) error {
	if asJSON {
		return errors.New("the guide is text, so doc guide takes no --json")
	}
	name := guide.First
	if len(names) > 0 {
		name = names[0]
	}
	text, ok := guide.Page(name)
	if !ok {
		return fmt.Errorf("the guide has no page %s, but these: %s", name, strings.Join(guide.Pages()[1:], ", "))
	}
	_, err := io.WriteString(w, text)
	return err
}

// listed is a module of the library, or a type of the language, with what it is for.
type listed struct {
	// Name is what saru doc takes after std::, or the type.
	Name    string `json:"name"`
	Purpose string `json:"purpose"`
	builtIn bool
}

// library lists what programs can use of the standard library. What a type of the language
// can do may be in several modules, of which the first says it for all.
func library() (out []listed) {
	seen := map[string]bool{}
	for _, m := range slices.Sorted(slices.Values(std.Modules())) {
		if !std.Public(m) {
			continue
		}
		l := listed{Name: m, Purpose: std.Purpose(m), builtIn: strings.HasPrefix(m, "std::builtin::")}
		if of := frontend.TypeAt(strings.ReplaceAll(m, "::", "/")); of != "" {
			l.Name = of
		}
		if !seen[l.Name] {
			seen[l.Name] = true
			out = append(out, l)
		}
	}
	return out
}

func showLibrary(w io.Writer) error {
	var out strings.Builder
	show := func(title string, builtIn bool) {
		out.WriteString(title + "\n\n")
		for _, l := range library() {
			if l.builtIn == builtIn {
				fmt.Fprintf(&out, "%-30s %s\n", l.Name, l.Purpose)
			}
		}
	}
	show("The standard library. saru doc NAME shows what each of these offers.\n\nWithout a use line:", true)
	show("\nWith a use line, such as use std::fs:", false)
	_, err := io.WriteString(w, out.String())
	return err
}
