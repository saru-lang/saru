package std

import (
	"slices"
	"strings"
	"testing"
)

// What bytes have besides what a List has must not take a name of it, and nothing may take
// one that every list or a Map in promises has. The compiler refuses it too, once both are
// there.
func TestNamesAtHomeMeanOneThing(t *testing.T) {
	t.Parallel()
	taken := map[string]bool{"push": true, "append": true, "pop": true, "clear": true, "reserve": true, "swap": true, "clone": true}
	all := Renames()
	for _, r := range all {
		if name, ok := strings.CutPrefix(r.New, "List."); ok && r.Is() == "method" {
			if taken[name] = true; name == "get" || name == "has" || name == "put" || name == "remove" {
				t.Errorf("List.%s is a method of a Map in promises as well", name)
			}
		}
	}
	for _, r := range all {
		if name, ok := strings.CutPrefix(r.New, "bytes."); ok && r.Is() == "method" && taken[name] {
			t.Errorf("bytes.%s is a method of List as well", name)
		}
	}
}

// The last word of its path is what programs write for a module, so no two have the same. What
// stands below std/builtin goes by the name of a type.
func TestModulesHaveTheirOwnWord(t *testing.T) {
	t.Parallel()
	taken := map[string]string{}
	for _, m := range Modules() {
		path := strings.Split(m, "::")
		if !Public(m) || slices.Contains(path, "builtin") {
			continue
		}
		word := path[len(path)-1]
		if taken[word] != "" {
			t.Errorf("%s and %s are both called %s", taken[word], m, word)
		}
		taken[word] = m
	}
}
