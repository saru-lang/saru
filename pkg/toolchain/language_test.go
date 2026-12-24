package toolchain

import (
	"os"
	"regexp"
	"strings"
	"testing"
)

// The programs in skills/saru are proved as they stand there.
func TestLanguageExamples(t *testing.T) {
	var text []byte
	for _, name := range []string{"SKILL.md", "references/types.md", "references/tasks.md"} {
		b, err := os.ReadFile("../../skills/saru/" + name)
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
		{"spec.sa": find("const limit"), "a.sa": find("impl sumAll")},
		{"spec.sa": find("use std.cmp"), "a.sa": "use std.cmp\n" + find("struct Version")},
		{"spec.sa": find("interface Ordered")},
		{"spec.sa": find("interface Discount"), "a.sa": find("fn offer(") + "fn lent(lent: Minus) -> int:\n    d: Discount = lent.clone()\n    return d.apply(60)\n"},
		{"spec.sa": find("use std.slices"), "a.sa": "impl countIf[T](xs: List[T], wanted: fn(T) -> bool) -> int:\n    mut n = 0\n    for i in range(len(xs)):\n        invariant n == countIf(xs[:i], wanted) and 0 <= n <= i\n        n += 1 if wanted(xs[i]) else 0\n    return n\n"},
		{"a.sa": find("fn shorter")},
		{"spec.sa": find("type Problem")},
		{"spec.sa": find("type Queue"), "a.sa": find("struct Queue")},
		{
			"spec.sa": "fn pool(n: int) -> int:\n    ensure true\n",
			"a.sa": "use std.errors\n" + find("type Job") + `
fn feed(out: Sender[Job], n: int) -> Result[Nothing, errors.Problem]:
    for i in range(n):
        try out.send(Job(i, i % 101))
    return Ok
fn count(inbox: Receiver[int]) -> int:
    mut last = 0
    for x in inbox:
        last = x
    return last
`,
		},
		{"a.sa": "use std.errors\n" + strings.ReplaceAll(find("  type Ask"), "\n  ", "\n")[2:]},
	} {
		for _, d := range check(t, files).Diagnostics {
			t.Error(d)
		}
	}
}
