package advice

import (
	"regexp"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

var about = regexp.MustCompile(`\) for [\w.]+:?$`)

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
	mark := m[1]
	if word == "proof" {
		mark = "" // others use the law
	}
	lines[0] = lead + mark + word + " " + strings.TrimPrefix(strings.TrimSpace(lines[0]), strings.TrimSpace(m[0])+" ")
	if m[3] == "law" { // which a law says of what it is about
		lines[len(lines)-1] = about.ReplaceAllString(lines[len(lines)-1], ")")
	}
	lines = strings.Split(withoutValues(strings.Join(lines, "\n")), "\n")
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

// withoutValues leaves out what a promise says of parameters that a call does not give, since the
// impl takes that from there.
func withoutValues(head string) string {
	from := strings.IndexByte(head, '(')
	if from < 0 {
		return head
	}
	depth, value, quoted := 0, -1, byte(0)
	for i := from; i < len(head); i++ {
		switch c := head[i]; {
		case quoted != 0:
			if c == '\\' {
				i++
			} else if c == quoted {
				quoted = 0
			}
		case c == '"' || c == '\'':
			quoted = c
		case c == '=' && depth == 1 && value < 0:
			value = i
		case depth == 1 && (c == ',' || c == ')' || c == '\n') && value >= 0:
			head = strings.TrimRight(head[:value], " ") + head[i:]
			i, value = len(strings.TrimRight(head[:value], " "))-1, -1
		case strings.IndexByte("([{", c) >= 0:
			depth++
		case strings.IndexByte(")]}", c) >= 0:
			if depth--; depth == 0 {
				return head
			}
		}
	}
	return head
}
