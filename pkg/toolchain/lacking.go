package toolchain

import (
	"fmt"
	"slices"
	"strings"
	"sync"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/interp"
	"github.com/saru-lang/saru/pkg/verify"
)

// lacking has what the specs of the functions lack for which that was asked.
type lacking struct {
	root *frontend.Package
	prog *core.Program
	mu   sync.Mutex
	by   map[string]*interp.Lack
}

func (l *lacking) of(f *core.Fn) *interp.Lack {
	l.mu.Lock()
	found, known := l.by[f.Name]
	l.mu.Unlock()
	if known {
		return found
	}
	found = interp.Lacking(l.prog, f)
	l.mu.Lock()
	defer l.mu.Unlock()
	l.by[f.Name] = found
	return found
}

// say writes into the failures of a function what its spec lacks. That stands at the first claim
// that fails by it, which comes first then, and the others that do point to it. It says whether
// there was something to write.
func (l *lacking) say(failures []*core.Diagnostic) bool {
	if len(failures) == 0 {
		return false
	}
	f := l.prog.Fn(failures[0].Function)
	if f == nil {
		return false
	}
	lack := l.of(f)
	if lack == nil {
		return false
	}
	by := func(d *core.Diagnostic) bool {
		return d.Code == "unproved" && (lack.Places[d.Pos] || lack.Code[d.Pos])
	}
	at := slices.IndexFunc(failures, by)
	if at < 0 { // another claim fails by it
		at = slices.IndexFunc(failures, func(d *core.Diagnostic) bool { return d.Code == "unproved" || d.Code == "too-much" })
	}
	if at < 0 {
		return false
	}
	d := failures[at]
	d.Lacks, d.Note, d.Counterexample = l.text(lack), runBy(failures, lack.Lost), ""
	if s := lack.Spec; lack.Require != "" {
		d.Require = &core.Edit{File: s.Pos.File, Line: s.Pos.Line, Text: "require " + lack.Require}
	}
	for _, other := range failures {
		if other != d && by(other) {
			other.Counterexample = ""
			other.Note = fmt.Sprintf("this too goes wrong by what %s lacks, as said of %s", named(lack.Spec), d.Pos)
		}
	}
	copy(failures[1:at+1], failures[:at])
	failures[0] = d
	return true
}

// runBy takes from the failures what they say of why code runs a spec as it is written. That it
// may be computed another way is left out where there is none.
func runBy(failures []*core.Diagnostic, lost bool) (note string) {
	for _, d := range failures {
		if strings.HasPrefix(d.Note, "code runs ") {
			note, d.Note = d.Note, ""
		}
	}
	if lost {
		note, _, _ = strings.Cut(note, "; an impl of it")
	}
	return note
}

func named(s *core.Spec) string { return verify.Plain(core.PlainName(s.Name)) }

func (l *lacking) text(k *interp.Lack) string {
	// The function begins at the line that is not within another one.
	line, lines := k.Spec.Pos.Line, strings.Split(sourceOf(l.root, k.Spec.Pos.File), "\n")
	for line > 1 && line <= len(lines) && strings.HasPrefix(lines[line-1], "    ") && !strings.HasPrefix(strings.TrimSpace(lines[line-1]), "fn ") {
		line--
	}
	var out strings.Builder
	fmt.Fprintf(&out, "%s at %s:%d allows %s, and then %s, at %s. ", named(k.Spec), k.Spec.Pos.File, line, k.For, k.Why, k.At)
	if k.Lost {
		out.WriteString("No code can make up for that")
	} else {
		out.WriteString("Code that takes these steps cannot make up for that")
	}
	switch {
	case k.Require != "":
		fmt.Fprintf(&out, ". `require %s` would do", k.Require)
		if k.Type != "" {
			fmt.Fprintf(&out, ", or the same as an invariant of %s", k.Type)
		}
	case len(k.Of) > 0:
		fmt.Fprintf(&out, ". It takes a require that limits %s", strings.Join(k.Of, " and "))
	default:
		out.WriteString(". It takes a require that rules this out")
	}
	out.WriteString(". That is for the person who owns the spec to decide")
	return out.String()
}
