package advice

import (
	"regexp"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

var marks = regexp.MustCompile(`^(pub )?(opaque )?(fn|law|type) `)

// Stub gives the beginning of what a promise asks for: the impl of a function, or the proof
// of a law, in the block of its type if it has one.
func Stub(files map[string]string, at core.Pos) string {
	s := &source{at.File, strings.Split(files[at.File], "\n")}
	in := s.around(at.Line - 1)
	if len(in) == 0 {
		return ""
	}
	p := in[len(in)-1]
	m := marks.FindStringSubmatch(p.head)
	if m == nil || m[3] == "type" {
		return ""
	}
	lines := slices.Clone(s.lines[p.from:p.body])
	word := "impl"
	if m[3] == "law" {
		word = "proof"
	}
	lead := lines[0][:p.indent]
	lines[0] = lead + m[1] + word + " " + strings.TrimPrefix(strings.TrimSpace(lines[0]), strings.TrimSpace(m[0])+" ")
	if last := len(lines) - 1; !strings.HasSuffix(lines[last], ":") {
		lines[last] += ":"
	}
	if len(in) == 1 {
		return strings.Join(lines, "\n")
	}
	of := regexp.MustCompile(`^(pub )?(?:opaque )?type (\w+(?:\[[^\]]*\])?)`).FindStringSubmatch(in[0].head)
	if of == nil {
		return ""
	}
	if !aliased.MatchString(in[0].head) {
		of[1] = "" // whoever uses a type that is stored as it is declared needs no word of its impl
	}
	return of[1] + "impl " + of[2] + ":\n" + strings.Join(lines, "\n")
}
