package advice

import (
	"regexp"
	"strings"
)

var (
	usesTest = regexp.MustCompile(`(?m)^use std::test$`)
	indexed  = regexp.MustCompile(`\b(\w+(?:\.\w+)*)\[(\w+)\]`)
	opened   = regexp.MustCompile(`\b(\w+(?:\.\w+)*)\.(?:value|why)\b`)
)

// checks gives what a test may look at ahead of a statement, so that this is known in it.
func (a *adviser) checks(s *source, in []piece, t trouble) (out []idea) {
	if t.by != nil || !usesTest.MatchString(strings.Join(s.lines, "\n")) {
		return nil
	}
	at := in[len(in)-1]
	add := func(says string) {
		pad := strings.Repeat(" ", at.indent)
		out = append(out, idea{places: ahead(s.name, at.from, pad+"test.check("+says+")"), of: s.name + ":" + at.head})
	}
	for _, m := range indexed.FindAllStringSubmatch(at.head, -1) {
		add(m[2] + " < len(" + m[1] + ")")
	}
	for _, m := range opened.FindAllStringSubmatch(at.head, -1) {
		add(m[1] + " is Ok")
		add(m[1] + " is Some")
	}
	return out
}
