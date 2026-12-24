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

// TestCasesOfAProof has the cases that a proof within code tells apart: they
// speak of whole numbers without bound and of functions that never run, so the
// program could not even be built if they were part of it.
func TestCasesOfAProof(t *testing.T) {
	const spec = `
const big = 0xffffffffffffffffffffffff

fn far(k: int) -> bool:
    return k > big

fn twice(k: int) -> int:
    require 0 <= k < 1000
    ensure result == 2 * k

fn answer() -> int:
    ensure result == 42

fn wrong(k: int) -> int:
    ensure result == 1
`
	const code = `
impl twice(k: int) -> int:
    proof:
        if far(k):
            assert k > 1000
        elif k < big * big:
            assert 2 * k == k + k
        match Some(k):
            case Some(n):
                assert n == k
            case None:
                pass
    return k + k

impl answer() -> int:
    return twice(21)
`
	const one = `
impl wrong(k: int) -> int:
    return 1
`
	if d := check(t, map[string]string{"spec.sa": spec, "a.sa": code + one}).Diagnostics; len(d) != 0 {
		t.Fatalf("%s: %s", d[0].Message, d[0].Goal)
	}
	program(t, code+one, spec, "answer")
	for body, want := range map[string]string{
		"    proof:\n        return 1\n    return 2\n":                                              "cannot return",
		"    proof:\n        if k > 3:\n            return 1\n    return 2\n":                          "cannot return",
		"    proof:\n        while k > 3:\n            decreases k\n            pass\n    return 1\n": "a proof holds only",
		"    proof:\n        if k > 3:\n            assert k > 4\n    return 1\n":                      "assertion",
		"    proof:\n        if k > 3:\n            assert k > 2\n    return 2\n":                      "",
	} {
		d := check(t, map[string]string{"spec.sa": spec, "a.sa": code + "\nimpl wrong(k: int) -> int:\n" + body}).Diagnostics
		if len(d) == 0 || !strings.Contains(d[0].Message, want) {
			t.Errorf("%s: %+v", body, d)
		}
	}
}
