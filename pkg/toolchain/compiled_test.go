package toolchain

import (
	"fmt"
	"regexp"
	"strings"
	"testing"

	"github.com/saru-lang/saru/std"
)

var (
	compiledType   = regexp.MustCompile(`^pub type ((\w+)\[T\])`)
	compiledMethod = regexp.MustCompile(`^    fn (?:[A-Z]\w*\.)?(\w+)\((.*?)\)( -> .*)?:$`)
	parameterOf    = regexp.MustCompile(`(\w+):`)
)

// The methods that only the compiler has the code of do what std/builtin says of them: a
// function with the head and the promises of each, as saru doc shows them, is proved when
// all that it does is to call it.
func TestMethodsOfTheCompiler(t *testing.T) {
	t.Parallel()
	calls := 0
	for _, word := range []string{"Shared", "Atomic", "Channel", "Coroutine"} {
		r, err := Doc(word, "")
		if err != nil || len(r.Diagnostics) > 0 {
			t.Fatal(err, r)
		}
		code := strings.Builder{}
		for _, line := range strings.Split(std.Module("std/builtin/" + strings.ToLower(word))["std/builtin/"+strings.ToLower(word)+"/spec.sa"], "\n") {
			if strings.HasPrefix(line, "use ") {
				code.WriteString(line + "\n")
			}
		}
		for _, e := range r.Exports {
			owner, name, call := "", "", ""
			end := func() {
				if call != "" {
					code.WriteString("    " + call + "\n")
				}
				call = ""
			}
			for _, line := range strings.Split(e.Text, "\n") {
				if m := compiledType.FindStringSubmatch(line); m != nil {
					owner, name = m[1], m[2]
				} else if m := compiledMethod.FindStringSubmatch(line); m != nil {
					end()
					params, of := m[2], owner
					if strings.Contains(params, "self") {
						params, of = strings.Replace(params, "self", "it: "+owner, 1), "it"
					}
					var args []string
					for _, p := range parameterOf.FindAllStringSubmatch(params, -1) {
						if p[1] != "it" {
							args = append(args, p[1])
						}
					}
					call = fmt.Sprintf("%s.%s(%s)", of, m[1], strings.Join(args, ", "))
					if m[3] != "" {
						call = "return " + call
					}
					fmt.Fprintf(&code, "\nfn %s%s[T](%s)%s:\n", strings.ToLower(name), strings.ToUpper(m[1][:1])+m[1][1:], params, m[3])
					calls++
				} else if call != "" && strings.HasPrefix(line, "        ") {
					code.WriteString(line[4:] + "\n")
				}
			}
			end()
		}
		if r := check(t, map[string]string{"a.sa": code.String()}); len(r.Diagnostics) > 0 || r.Proved == 0 {
			t.Errorf("%s: %v\n%s", word, r.Diagnostics, code.String())
		}
	}
	if calls != 13 {
		t.Errorf("%d methods were called", calls)
	}
}
