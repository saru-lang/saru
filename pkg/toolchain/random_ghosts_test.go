package toolchain

import (
	"fmt"
	"math/rand"
	"regexp"
	"strings"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/std"
)

// What only proofs know stands between « and » in a program, so that the same program is
// there without it.
var (
	haunted = strings.NewReplacer("«", "", "»", "")
	ghosts  = regexp.MustCompile("«[^»]*»")
	several = regexp.MustCompile(`(?:= |\| |type |^fn )(\w+)\(`)
)

// withGhosts gives the types and functions of a program one field or parameter more, that
// exists only in proofs, at any place, and something for it wherever a value is made, taken
// apart, or a function called. A type for which the language does not allow that stays.
func withGhosts(r *rand.Rand, code string) string {
	spec := randomSpec
	if strings.HasPrefix(code, searchedStart) {
		spec = searchedSpec
	}
	seen := map[string]bool{"f": true}
	for line := range strings.Lines(code) {
		if !strings.HasPrefix(line, "type ") && !strings.HasPrefix(line, "fn ") {
			continue
		}
		for _, m := range several.FindAllStringSubmatch(line, -1) {
			if name := m[1]; !seen[name] {
				seen[name] = true
				more := withGhost(code, name, r.Intn(5), pickOf(r, "int", "List[int]", "f64"))
				if _, d := frontend.Load(&frontend.Package{Files: map[string]string{"a.sa": haunted.Replace(more), "spec.sa": spec}, Shown: true}, std.Module); d == nil {
					code = more
				}
			}
		}
	}
	return code
}

// withGhost does so for one name, behind so many others or the last one.
func withGhost(code, name string, at int, kind string) string {
	call := regexp.MustCompile(`(^|[^\w.])` + name + `\(`)
	some := map[string]string{"int": "7", "List[int]": "[7, 8]", "f64": "1.5", "bytes": `"gone"`}[kind]
	var out strings.Builder
	for line := range strings.Lines(code) {
		from := 0
		for {
			m := call.FindStringIndex(line[from:])
			if m == nil {
				break
			}
			open := from + m[1]
			what := some
			if strings.HasPrefix(line, "type ") || strings.HasPrefix(line, "fn ") && open == len("fn "+name+"(") {
				what = fmt.Sprintf("ghost unseen%d: %s", strings.Count(line[open:], "ghost unseen"), kind)
			} else if strings.HasPrefix(strings.TrimSpace(line), "case ") && open < strings.LastIndex(line, ":") {
				what = "_"
			}
			// The places behind the bracket and behind each comma that belongs to it.
			places, depth, end := []int{open}, 0, open
			for quote := byte(0); end < len(line); end++ {
				c := line[end]
				if quote != 0 {
					if c == '\\' {
						end++
					} else if c == quote {
						quote = 0
					}
					continue
				}
				if c == '"' || c == '\'' {
					quote = c
				} else if strings.IndexByte("([{", c) >= 0 {
					depth++
				} else if strings.IndexByte(")]}", c) >= 0 {
					if depth--; depth < 0 {
						break
					}
				} else if c == ',' && depth == 0 {
					places = append(places, end+2)
				}
			}
			switch {
			case strings.TrimSpace(ghosts.ReplaceAllString(line[open:end], "")) == "":
				line = line[:open] + "«" + what + "»" + line[open:]
			case at < len(places):
				line = line[:places[at]] + "«" + what + ", »" + line[places[at]:]
			default:
				line = line[:end] + "«, " + what + "»" + line[end:]
			}
			from = open
		}
		out.WriteString(line)
	}
	return out.String()
}
