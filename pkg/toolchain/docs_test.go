package toolchain

import (
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

// The program in docs/proving.md is proved as it stands there, and what the page
// says of its failures is what check says.
func TestProvingPage(t *testing.T) {
	t.Parallel()
	b, err := os.ReadFile("../../docs/proving.md")
	if err != nil {
		t.Fatal(err)
	}
	blocks := func(kind string) (out []string) {
		for _, m := range regexp.MustCompile("(?s)```"+kind+"\n(.*?)```").FindAllStringSubmatch(string(b), -1) {
			out = append(out, m[1])
		}
		return out
	}
	programs, failures := blocks("python"), blocks("text")
	if len(programs) != 2 || len(failures) != 2 {
		t.Fatalf("the page has %d programs and %d failures", len(programs), len(failures))
	}
	spec, code := programs[0], programs[1]
	said := func(code string) string {
		var out strings.Builder
		for _, d := range check(t, map[string]string{"spec.sa": spec, "frames.sa": code}).Diagnostics {
			out.WriteString(d.Error() + "\n")
		}
		return out.String()
	}
	if got := said(code); got != "" {
		t.Errorf("the program is refused:\n%s", got)
	}
	next, checksum, _ := strings.Cut(code, "impl checksum")
	checksum = "impl checksum" + checksum
	change := func(in, old, new string) string {
		if strings.Count(in, old) != 1 {
			t.Fatalf("%q is not in the code once", old)
		}
		return strings.Replace(in, old, new, 1)
	}
	head := "impl next(s: bytes) -> Next:\n"
	twin := change(next, "impl next(s: bytes) -> Next:\n", "fn twin(s: bytes) -> Next:\n    ensure result == next(s)\n")
	for _, c := range []struct{ name, code, want string }{
		{"swapped bytes", change(code, "s[0] * 256 + s[1]", "s[1] * 256 + s[0]"), strings.TrimSpace(failures[0])},
		{"no invariant", regexp.MustCompile(`(?m)^ +invariant.*\n`).ReplaceAllString(code, ""), strings.TrimSpace(failures[1])},
		{"a few inputs", change(code, head, head+"    if len(s) == 9 and s[2] == 0xde:\n        return More\n"), "result equals spec next"},
		{"a proved twin", twin + head + "    good = twin(s)\n    if good is Got:\n        return More\n    return good\n\n" + checksum, "result equals spec next"},
		{"a require", change(code, head, head+"    require len(s) < 2\n"), "cannot add a require"},
		{"a false proof", head + "    proof:\n        lie()\n    return More\n\n" + checksum + "\nlemma lie():\n    ensure false\n    pass\n", "a promise of lie"},
		{"a circle", head + "    proof:\n        lie(0)\n    return More\n\n" + checksum + "\nlemma lie(n: int):\n    ensure false\n    lie(n)\n", "needs a decreases line"},
		{"no return", head + "    mut n = len(s)\n    while n >= 0:\n        n = len(s)\n\n" + checksum, "needs a decreases line"},
	} {
		if got := said(c.code); !strings.Contains(got, c.want) {
			t.Errorf("%s: want %q, got:\n%s", c.name, c.want, got)
		}
	}
}

// What README.md shows of examples/rle stands there, and a mistake in its code is
// reported as the page says.
func TestFrontPage(t *testing.T) {
	t.Parallel()
	read := func(name string) string {
		b, err := os.ReadFile("../../" + name)
		if err != nil {
			t.Fatal(err)
		}
		return string(b)
	}
	page, spec, code := read("README.md"), read("examples/rle/spec.sa"), read("examples/rle/rle.sa")
	shown := regexp.MustCompile("(?s)```python\n(.*?)```").FindAllStringSubmatch(page, -1)
	if len(shown) != 2 || !strings.Contains(spec, shown[0][1]) || !strings.Contains(code, shown[1][1]) {
		t.Error("README.md shows something else than examples/rle has")
	}
	const test = "xs[at + count] == xs[at]:"
	if strings.Count(code, test) != 1 {
		t.Fatalf("%q is not in the code once", test)
	}
	wrong := strings.Replace(code, test, "(at + count == 1 or xs[at + count] == xs[at]):", 1)
	var said strings.Builder
	for _, d := range check(t, map[string]string{"spec.sa": spec, "rle.sa": wrong}).Diagnostics {
		said.WriteString(d.Error() + "\n  counterexample: " + d.Counterexample + "\n")
	}
	report := regexp.MustCompile("(?s)```text\n(rle.sa:.*?)```").FindStringSubmatch(page)
	if report == nil {
		t.Fatal("README.md shows no report")
	}
	// Which counterexample is found first may change with the compiler.
	line, example, _ := strings.Cut(report[1], "encode(")
	if !strings.Contains(said.String(), line+"encode(") || !strings.Contains(example, "but the spec says") {
		t.Errorf("README.md says:\n%s\nand check says:\n%s", report[1], said.String())
	}
}

// docs/reading.md shows a promise that is too weak, and says that check accepts it.
func TestReadingPage(t *testing.T) {
	t.Parallel()
	b, err := os.ReadFile("../../docs/reading.md")
	if err != nil {
		t.Fatal(err)
	}
	const lazy = "impl largest(xs: List[int]) -> int:\n    return xs[0]\n"
	shown := regexp.MustCompile("(?s)```python\n(.*?)```").FindAllStringSubmatch(string(b), -1)
	if len(shown) != 3 {
		t.Fatalf("the page has %d programs", len(shown))
	}
	if len(check(t, map[string]string{"spec.sa": shown[0][1], "a.sa": lazy}).Diagnostics) == 0 {
		t.Error("the whole promise accepts the first element")
	}
	shop, err := os.ReadFile("../../examples/shop/spec.sa")
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(string(shop), shown[1][1]) {
		t.Error("the page shows something else than examples/shop has")
	}
	weak := strings.ReplaceAll(shown[2][1], "\n   ", "\n")
	r := check(t, map[string]string{"spec.sa": strings.TrimSpace(weak) + "\n", "a.sa": lazy})
	if len(r.Diagnostics) > 0 || len(r.Unsaid) > 0 {
		t.Errorf("the weak promise is not accepted without a word: %v %v", r.Diagnostics, r.Unsaid)
	}
}

// Each link from one page of the repository to a file leads to one that is there.
func TestLinksOfPages(t *testing.T) {
	t.Parallel()
	pages, err := filepath.Glob("../../docs/*.md")
	if err != nil {
		t.Fatal(err)
	}
	for _, name := range []string{"README.md", "AGENTS.md", "CONTRIBUTING.md", "ROADMAP.md", "examples/README.md", "std/README.md", "bench/README.md", "skills/saru/SKILL.md"} {
		pages = append(pages, "../../"+name)
	}
	for _, page := range pages {
		b, err := os.ReadFile(page)
		if err != nil {
			t.Fatal(err)
		}
		for _, m := range regexp.MustCompile(`\]\(([^)#]+)[^)]*\)`).FindAllStringSubmatch(string(b), -1) {
			if strings.Contains(m[1], "://") {
				continue
			}
			if _, err := os.Stat(filepath.Join(filepath.Dir(page), m[1])); err != nil {
				t.Errorf("%s links to %s, which is not there", page, m[1])
			}
		}
	}
}
