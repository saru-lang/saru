package main

import (
	"os"
	"path/filepath"
	"testing"
)

const sample = `# invariant is no word here
type Pair(a: int):
    invariant self.a > 0

lemma grows(n: int):
    require n >= 0
    ensure power(n) > n
    decreases n
    grows(n - 1)

impl total(xs: List[int]) -> int:
    mut n = 0
    for i in range(len(xs)):
        invariant n == sum(
            x for x in xs[:i]
        )
        n += xs[i]
        proof:
            Map.known(xs)
    done(n)
    return n

proof same(n: int):
    assert all(k == k for k in range(n)):
        pass
    assert pair(n) ==
        pair(
            grows(n))
    grows(n)
`

func TestCuts(t *testing.T) {
	want := []struct{ kind, what, left string }{
		{require, "    require n >= 0", ""},
		{decreases, "    decreases n", ""},
		{call, "    grows(n - 1)", "    pass"},
		{impl, "impl total(xs: List[int]) -> int:", ""},
		{invariant, "        invariant n == sum(\n            x for x in xs[:i]\n        )", ""},
		{call, "            Map.known(xs)", "            pass"},
		{proof, "proof same(n: int):", ""},
		{assertion, "    assert all(k == k for k in range(n)):\n        pass", ""},
		{assertion, "    assert pair(n) ==\n        pair(\n            grows(n))", ""},
		{call, "    grows(n)", ""},
	}
	got := cuts(sample)
	if len(got) != len(want) {
		t.Fatalf("%d cuts, want %d: %v", len(got), len(want), got)
	}
	for i, w := range want {
		c := got[i]
		what := c.what(sample)
		if w.kind == impl || w.kind == proof {
			what = what[:len(w.what)]
		}
		if c.kind != w.kind || what != w.what || c.pass != (w.left != "") {
			t.Errorf("cut %d is %s %q pass %t, want %s %q", i, c.kind, what, c.pass, w.kind, w.what)
		}
	}
}

func TestEdits(t *testing.T) {
	text := "a\nb\n"
	got := apply(map[string]string{"x.sa": text}, []edit{{File: "x.sa", Line: 2, Text: "  one\n"}, {File: "x.sa", Line: 3, Text: "end"}, {File: "x.sa", Line: 3, Text: "of all"}, {File: "x.sa", Line: 2, Text: "  one\n"}, {File: "y.sa", Line: 1, Text: "new"}, {File: "x.sa", Line: 1, Text: "A", Instead: true}})
	if got["x.sa"] != "A\n  one\nb\nend\nof all\n" || got["y.sa"] != "new\n" {
		t.Errorf("got %q", got)
	}
}

// TestTry goes through what can become of a line that was taken out, with a check
// that wants every line of the sample.
func TestTry(t *testing.T) {
	files := map[string]string{"a.sa": "one\ntwo\n"}
	says := func(edits string) checker {
		return func(dir string) ([]byte, error) {
			got, err := os.ReadFile(filepath.Join(dir, "a.sa"))
			if err != nil || string(got) == files["a.sa"] {
				return []byte(`{"ok": true}`), err
			}
			return []byte(`{"ok": false, "diagnostics": [{"edits": [` + edits + `]}]}`), nil
		}
	}
	taken := cut{file: "a.sa", kind: assertion, from: 1, to: 2}
	for _, c := range []struct {
		edits string
		of    cut
		want  outcome
	}{
		{"", cut{file: "a.sa", kind: assertion}, unneeded},
		{"", taken, silent},
		{`{"file": "a.sa", "line": 1, "text": "two"}`, taken, wrong},
		{`{"file": "a.sa", "line": 2, "text": "two"}`, taken, repaired},
	} {
		if r := try(says(c.edits), files, c.of); r.failed != nil || r.outcome != c.want {
			t.Errorf("%q: %v %v, want %v", c.edits, r.outcome, r.failed, c.want)
		}
	}
}
