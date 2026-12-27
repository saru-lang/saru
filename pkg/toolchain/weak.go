package toolchain

import (
	"fmt"
	"regexp"
	"strconv"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/interp"
)

// tooWeak says why no proof can show what f claims, because of what another function leaves
// open, and gives the claim. It says whose task the repair is.
func tooWeak(root *frontend.Package, prog *core.Program, f *core.Fn) (says string, claim core.Pos) {
	w := interp.Weak(prog, f)
	if w == nil {
		return "", core.Pos{}
	}
	then, claim := inWords(root, w.Then)
	says = fmt.Sprintf("%s by what %s promises, and then %s. ", w.Gives, w.Of.Name, then)
	s := w.Of.Implements
	switch law := f.Implements != nil && f.Implements.Law; {
	case s == nil:
		says += fmt.Sprintf("No proof can show this before the ensure lines of %s at %s:%d say more", w.Of.Name, w.Of.Pos.File, w.Of.Pos.Line)
	case law:
		says += fmt.Sprintf("No proof can show this before %s:%d says more of %s. That is for whoever writes the spec, since no impl and no proof can make up for it", s.Pos.File, s.Pos.Line, s.Name)
	default:
		says += fmt.Sprintf("No proof can show this of the code as it is: write it so that this answer is right too, or have whoever writes the spec say more of %s at %s:%d", s.Name, s.Pos.File, s.Pos.Line)
	}
	return says, claim
}

var placed = regexp.MustCompile(`(the check )?at (\S+):(\d+):(\d+)( fails)?$`)

// inWords adds to what went wrong in a run the line that says it, and gives its place.
func inWords(root *frontend.Package, why string) (string, core.Pos) {
	m := placed.FindStringSubmatch(why)
	if m == nil {
		return why, core.Pos{}
	}
	line, _ := strconv.Atoi(m[3])
	col, _ := strconv.Atoi(m[4])
	lines := strings.Split(root.Files[m[2]], "\n")
	if m[1] != "" && line > 0 && line <= len(lines) {
		_, says, _ := strings.Cut(strings.TrimSpace(lines[line-1]), " ")
		why = strings.TrimSuffix(why, " fails") + " fails, which is " + says
	}
	return why, core.Pos{File: m[2], Line: line, Col: col}
}
