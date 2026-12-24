package toolchain

import (
	"os"
	"regexp"
	"testing"
)

// The programs in skills/attest are proved as they stand there.
func TestLanguageExamples(t *testing.T) {
	var text []byte
	for _, name := range []string{"SKILL.md", "references/types.md"} {
		b, err := os.ReadFile("../../skills/attest/" + name)
		if err != nil {
			t.Fatal(err)
		}
		text = append(text, b...)
	}
	starts := regexp.MustCompile("(?s)```python\n(.*?)```")
	find := func(first string) string {
		for _, m := range starts.FindAllStringSubmatch(string(text), -1) {
			if regexp.MustCompile(`^` + regexp.QuoteMeta(first)).MatchString(m[1]) {
				return m[1]
			}
		}
		t.Fatalf("no example starts with %q", first)
		return ""
	}
	for _, files := range []map[string]string{
		{"spec.pavo": find("const limit"), "a.pavo": find("impl sumAll")},
		{"spec.pavo": find("use std.cmp"), "a.pavo": "use std.cmp\n" + find("struct Version")},
		{"spec.pavo": find("interface Ordered")},
		{"a.pavo": find("fn shorter")},
		{"spec.pavo": find("type Queue"), "a.pavo": find("struct Queue")},
	} {
		for _, d := range check(t, files).Diagnostics {
			t.Error(d)
		}
	}
}
