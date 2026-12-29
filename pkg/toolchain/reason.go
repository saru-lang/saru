package toolchain

import (
	"fmt"
	"path"
	"regexp"
	"slices"
	"strconv"
	"strings"

	"github.com/saru-lang/saru/pkg/advice"
	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/std"
)

// textName is what a text of the program is called where proofs speak of it.
var textName = regexp.MustCompile(`string\.(text'[0-9a-f]{64})('?@\d+)?(\.bytes)?(\(\))?`)

// asked is a goal that says one thing by the name of a function of a module.
var asked = regexp.MustCompile(`^(\w+(?:\.\w+)+)\(.*\)$`)

// explain writes the texts of the program into what could not be proved. Where a
// function of the library says what is missing, it adds the laws that show what that one takes.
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
					f.Note = lawsAbout(d.Pos, m[1])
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

// example is a law of the library for no values in particular, and so one with examples.
var example = regexp.MustCompile(`(?m)^pub law (\w+)\(\):\n((?:    .*\n)+)`)

// lawsAbout names the laws beside a function of the library whose examples speak of it.
func lawsAbout(at core.Pos, function string) string {
	module := path.Dir(at.File)
	call := regexp.MustCompile(`\b` + function[strings.LastIndex(function, ".")+1:] + `\(`)
	var laws []string
	for _, l := range example.FindAllStringSubmatch(std.Module(module)[at.File], -1) {
		if call.MatchString(l[2]) {
			laws = append(laws, l[1])
		}
	}
	if len(laws) == 0 {
		return ""
	}
	name := strings.ReplaceAll(module, "/", "::")
	return fmt.Sprintf("saru doc %s shows what %s takes by %s", name, function, strings.Join(laws, " and "))
}

// lawBeside says for an ensure that a function with a body does not show by itself what to write in
// its place, since only the proof of a law can have steps.
func lawBeside(root *frontend.Package, failures []*core.Diagnostic) {
	for _, d := range failures {
		if d.Counterexample != "" || d.Weak != "" || !strings.Contains(d.Message, "a check of def ") {
			continue
		}
		law, function := advice.LawFor(root.Files, d.Pos)
		if law == "" {
			continue
		}
		head, _, _ := strings.Cut(law, "\n")
		head = strings.TrimSuffix(strings.TrimPrefix(head, "pub "), " for "+function+":")
		d.Note = "nothing beside a body can have steps. Take this ensure out of " + function + ", write the law\n    " +
			strings.ReplaceAll(law, "\n", "\n    ") +
			"\n  and show it in a file beside spec.sa, by\n    proof " + strings.TrimPrefix(head, "law ") + ":"
	}
}
