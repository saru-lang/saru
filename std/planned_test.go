package std

import (
	"regexp"
	"strings"
	"testing"
)

var (
	declared = regexp.MustCompile(`^(?:pub )?(?:opaque )?(fn|type|law|const|interface) (\w+(?:\.\w+)?)`)
	method   = regexp.MustCompile(`^    (?:opaque )?fn (\w+)`)
	offered  = regexp.MustCompile(`(?m)^pub impl (\w+)`)
	inType   = regexp.MustCompile(`^type (Map|Set|char)\b|^pub type (string)\b`)
)

// Each public name of a module that is still to go into std/builtin is in the plan once.
func TestPlannedNamesAreAllThere(t *testing.T) {
	t.Parallel()
	listed, there := map[string]int{}, map[string]bool{}
	for _, r := range Planned() {
		if listed[r.Module+" "+r.Old]++; there[r.Module] {
			continue
		}
		there[r.Module] = true
		path := strings.ReplaceAll(r.Module, "::", "/")
		files, runs := Module(path), map[string]bool{}
		for name, text := range files {
			if !strings.HasSuffix(name, "/spec.sa") {
				for _, f := range offered.FindAllStringSubmatch(text, -1) {
					runs[f[1]] = true
				}
			}
		}
		of := ""
		for line := range strings.Lines(files[path+"/spec.sa"]) {
			if d := declared.FindStringSubmatch(line); d != nil {
				if of = ""; inType.MatchString(line) {
					of = d[2] + "."
				}
				if strings.HasPrefix(line, "pub ") || runs[d[2]] {
					there[r.Module+" "+d[2]] = true
				}
			} else if f := method.FindStringSubmatch(line); f != nil && of != "" {
				there[r.Module+" "+of+f[1]] = true
			}
		}
	}
	for key := range there {
		if strings.Contains(key, " ") && listed[key] != 1 {
			t.Errorf("the plan of renamed.txt has %s %d times", key, listed[key])
		}
	}
	for key := range listed {
		if !there[key] {
			t.Errorf("the plan of renamed.txt has %s, which nobody can use", key)
		}
	}
}

// What bytes have besides what a List has must not take a name of it, and nothing may take
// one that every list or a Map in promises has. The compiler refuses it too, once both are
// there.
func TestNamesAtHomeMeanOneThing(t *testing.T) {
	t.Parallel()
	taken := map[string]bool{"push": true, "append": true, "pop": true, "clear": true, "reserve": true, "swap": true, "clone": true}
	all := append(Planned(), Renames()...)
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
