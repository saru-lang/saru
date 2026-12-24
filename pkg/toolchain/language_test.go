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
		{"spec.pavo": find("interface Discount"), "a.pavo": find("fn offer(") + "fn lent(lent: Minus) -> int:\n    d: Discount = lent.clone()\n    return d.apply(60)\n"},
		{"spec.pavo": find("use std.slices"), "a.pavo": "impl countIf[T](xs: List[T], wanted: fn(T) -> bool) -> int:\n    mut n = 0\n    for i in range(len(xs)):\n        invariant n == countIf(xs[:i], wanted) and 0 <= n <= i\n        n += 1 if wanted(xs[i]) else 0\n    return n\n"},
		{"a.pavo": find("fn shorter")},
		{"spec.pavo": find("type Queue"), "a.pavo": find("struct Queue")},
	} {
		for _, d := range check(t, files).Diagnostics {
			t.Error(d)
		}
	}
}
