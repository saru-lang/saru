package advice

import (
	"regexp"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

var (
	bodied  = regexp.MustCompile(`^((?:pub )?)(?:opaque )?fn (\w+)((?:\[[^\]]*\])?)(\(.*\)) -> .*:$`)
	outcome = regexp.MustCompile(`\bresult\b`)
)

// LawFor gives the law that says what the ensure at a line says of a function with a body, for
// whom it takes steps to show, and the name of the function. It gives "" for a method.
func LawFor(files map[string]string, at core.Pos) (law, function string) {
	s := &source{at.File, strings.Split(files[at.File], "\n")}
	in := s.around(at.Line - 1)
	if len(in) != 2 || !strings.HasPrefix(in[1].head, "ensure ") {
		return "", ""
	}
	m := bodied.FindStringSubmatch(in[0].head)
	if m == nil {
		return "", ""
	}
	open := strings.TrimSuffix(strings.TrimPrefix(withoutValues("fn"+m[4]), "fn("), ")")
	var given []string
	for _, p := range split(open, ",") {
		name, _, _ := strings.Cut(strings.TrimSpace(p), ":")
		if words := strings.Fields(name); len(words) > 0 {
			given = append(given, words[len(words)-1])
		}
	}
	params := regexp.MustCompile(`\b(?:move|mut|view) (\w+:)`).ReplaceAllString(open, "$1")
	lines := []string{m[1] + "law " + m[2] + "Holds" + m[3] + "(" + params + ") for " + m[2] + ":"}
	for _, x := range s.within(in[0]) {
		if strings.HasPrefix(x.head, "require ") {
			lines = append(lines, "    "+x.head)
		}
	}
	call := m[2] + "(" + strings.Join(given, ", ") + ")"
	lines = append(lines, "    "+outcome.ReplaceAllLiteralString(in[1].head, call))
	return strings.Join(lines, "\n"), m[2]
}
