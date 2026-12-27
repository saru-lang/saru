package toolchain

import (
	"path"
	"regexp"
	"slices"
	"strconv"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/std"
)

// textName is what a text of the program is called where proofs speak of it.
var textName = regexp.MustCompile(`string\.(text'[0-9a-f]{64})('?@\d+)?(\.bytes)?(\(\))?`)

// asked is a goal that says one thing by the name of a function of a module.
var asked = regexp.MustCompile(`^(\w+(?:\.\w+)+)\(.*\)$`)

// explain writes the texts of the program into what could not be proved. Where a
// function of the library says what is missing, it adds what stands above that one.
func explain(prog *core.Program, failures []*core.Diagnostic) {
	texts := map[string]string{}
	for _, d := range prog.Defs {
		if at := strings.LastIndex(d.Name, "text'"); at >= 0 && d.Body != nil {
			if s := literal(d.Body); s != nil {
				texts[d.Name[at:]] = strconv.Quote(*s)
			}
		}
	}
	plain := func(s string) string {
		return textName.ReplaceAllStringFunc(s, func(name string) string {
			if text, ok := texts[textName.FindStringSubmatch(name)[1]]; ok {
				return text
			}
			return name
		})
	}
	for _, f := range failures {
		f.Goal, f.Raw = plain(f.Goal), plain(f.Raw)
		for i := range f.Facts {
			f.Facts[i] = plain(f.Facts[i])
		}
		// That a text of the program is what it is tells nobody anything.
		f.Facts = slices.DeleteFunc(f.Facts, func(s string) bool {
			a, b, ok := strings.Cut(s, " == ")
			return ok && a == b && strings.HasPrefix(a, `"`)
		})
		if m := asked.FindStringSubmatch(f.Goal); m != nil {
			for _, d := range prog.Defs {
				if core.Plain(d.Name) == m[1] && strings.HasPrefix(d.Pos.File, "std/") {
					f.Note = above(d.Pos)
					break
				}
			}
		}
	}
}

func literal(e *core.Expr) *string {
	if e.Kind == core.Text {
		return &e.Name
	}
	for _, a := range e.Args {
		if s := literal(a); s != nil {
			return s
		}
	}
	return nil
}

// above gives the comment above a place in the library as one line.
func above(at core.Pos) string {
	lines := strings.Split(std.Module(path.Dir(at.File))[at.File], "\n")
	var out []string
	for i := at.Line - 2; i >= 0 && i < len(lines) && strings.HasPrefix(lines[i], "# "); i-- {
		out = append([]string{strings.TrimPrefix(lines[i], "# ")}, out...)
	}
	return strings.Join(out, " ")
}
