package toolchain

import (
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

const (
	mixedSpec = "law same(x: int):\n    ensure plain(x) == x\n\nfn plain(x: int) -> int:\n    return x\n"
	mixedCode = "impl plain(x: int)->int:\n    return x\n\nproof same(x: int):\n    pass\n"
)

func written(t *testing.T, files map[string]string) string {
	t.Helper()
	dir := t.TempDir()
	for name, text := range files {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o640); err != nil {
			t.Fatal(err)
		}
	}
	return dir
}

func content(t *testing.T, dir, name string) string {
	t.Helper()
	b, err := os.ReadFile(filepath.Join(dir, name))
	if err != nil {
		t.Fatal(err)
	}
	return string(b)
}

func TestFormatWritesFilesOnlyWhenAsked(t *testing.T) {
	t.Parallel()
	dir := written(t, map[string]string{"spec.sa": mixedSpec, "code.sa": mixedCode})
	r, err := Format(dir, true)
	if err != nil || len(r.Files) != 2 || len(r.Diagnostics) != 0 {
		t.Fatalf("got %v, %v", r, err)
	}
	if content(t, dir, "spec.sa") != mixedSpec || content(t, dir, "code.sa") != mixedCode {
		t.Error("a check changed the files")
	}
	if _, err = Format(dir, false); err != nil {
		t.Fatal(err)
	}
	if want := "fn plain(x: int) -> int:\n    return x\n\nlaw same(x: int):\n    ensure plain(x) == x\n"; content(t, dir, "spec.sa") != want {
		t.Errorf("got:\n%s", content(t, dir, "spec.sa"))
	}
	if want := strings.Replace(mixedCode, "->", " -> ", 1); content(t, dir, "code.sa") != want {
		t.Errorf("got:\n%s", content(t, dir, "code.sa"))
	}
	if s, err := os.Stat(filepath.Join(dir, "code.sa")); err != nil || s.Mode().Perm() != 0o640 {
		t.Errorf("the file has another mode: %v, %v", s.Mode(), err)
	}
	if all, _ := os.ReadDir(dir); len(all) != 2 {
		t.Errorf("there are other files: %v", all)
	}
	if r, err = Format(dir, false); err != nil || len(r.Files) != 0 {
		t.Errorf("it changes again: %v, %v", r, err)
	}
}

// Which method a name of before means depends on the type of the value, so a type of the
// program can have one of that name.
func TestFormatRenamesMethodsByTheirType(t *testing.T) {
	t.Parallel()
	dir := written(t, map[string]string{
		"spec.sa": "use std::container::tree\n\ntype Own(n: int):\n    fn get(self, a: int, b: int) -> int:\n        return self.n + a + b\n\nfn f(m: Map[int, int], k: int) -> int:\n    ensure result == m.get(k, m.get(1, 0))\n\nfn g(t: tree.Tree[int, int]) -> string:\n    ensure tree.get(t, 1, 2) == t.get(1, 2)\n",
		"code.sa": "impl f(m: Map[int, int], k: int) -> int:\n    if m.find(k) is Some:\n        return m.get(k, 0)\n    return m.get(1, 0)\n\nimpl g(t: tree.Tree[int, int]) -> string:\n    return f\"{t.get(1, 0)} {Own(1).get(2, 3)}\"\n",
	})
	if r, err := Format(dir, false); err != nil || len(r.Files) != 2 || len(r.Diagnostics) != 0 {
		t.Fatalf("got %v, %v", r, err)
	}
	if want := "use std::collections::sorted\n\ntype Own(n: int):\n    fn get(self, a: int, b: int) -> int:\n        return self.n + a + b\n\nfn f(m: Map[int, int], k: int) -> int:\n    ensure result == m.getOr(k, m.getOr(1, 0))\n\nfn g(t: sorted.Map[int, int]) -> string:\n    ensure sorted.getOr(t, 1, 2) == t.getOr(1, 2)\n"; content(t, dir, "spec.sa") != want {
		t.Errorf("got:\n%s", content(t, dir, "spec.sa"))
	}
	if want := "impl f(m: Map[int, int], k: int) -> int:\n    if m.index(k) is Some:\n        return m.getOr(k, 0)\n    return m.getOr(1, 0)\n\nimpl g(t: sorted.Map[int, int]) -> string:\n    return f\"{t.getOr(1, 0)} {Own(1).get(2, 3)}\"\n"; content(t, dir, "code.sa") != want {
		t.Errorf("got:\n%s", content(t, dir, "code.sa"))
	}
	if r, err := Format(dir, false); err != nil || len(r.Files) != 0 {
		t.Errorf("it changes again: %v, %v", r, err)
	}
}

// What bytes are split by was one byte before, and is bytes as it is a string for a string.
func TestFormatSplitsBytesByBytes(t *testing.T) {
	t.Parallel()
	const spec = "fn f(b: bytes, by: int, s: string) -> int:\n    require 0 <= by < 256\n    ensure true\n"
	const old = `impl f(b: bytes, by: int, s: string) -> int:
    n = len(b.split(',')) % 9 + len(b.split('"')) % 9 + len(b.splitAfter('\n')) % 9
    return n + len(b.split('\'')) % 9 + len(b.split(by)) % 9 + len(s.split(",")) % 9
`
	const now = `impl f(b: bytes, by: int, s: string) -> int:
    n = len(b.split(",")) % 9 + len(b.split("\"")) % 9 + len(b.splitAfter("\n")) % 9
    return n + len(b.split("'")) % 9 + len(b.split([by])) % 9 + len(s.split(",")) % 9
`
	dir := written(t, map[string]string{"spec.sa": spec, "code.sa": old})
	if r, err := Format(dir, false); err != nil || len(r.Diagnostics) != 0 {
		t.Fatalf("got %v, %v", r, err)
	}
	if got := content(t, dir, "code.sa"); got != now {
		t.Errorf("got:\n%s", got)
	}
}

// Fields and cases are told by the type of a value as well.
func TestFormatRenamesFieldsAndCasesByTheirType(t *testing.T) {
	t.Parallel()
	dir := written(t, map[string]string{
		"a.sa": "use std::errors\nuse std::net::http\n\ntype Own(path: int, what: int)\n\nfn f(r: http.Request, own: Own) -> int:\n    return own.path if r.path == r.method else own.what\n\nfn g(p: errors.Problem) -> int:\n    match p:\n        case Cut: return 1\n        case Closed | Garbled: return 2\n        case _: return 3 if p is Cut else 4\n",
	})
	if r, err := Format(dir, false); err != nil || len(r.Diagnostics) != 0 || len(r.Left) != 0 {
		t.Fatalf("got %v, %v", r, err)
	}
	if got, want := content(t, dir, "a.sa"), "use std::errors\nuse std::net::http\n\ntype Own(path: int, what: int)\n\nfn f(r: http.Request, own: Own) -> int:\n    return own.path if r.target == r.method else own.what\n\nfn g(p: errors.Problem) -> int:\n    match p:\n        case Truncated: return 1\n        case Closed | Malformed: return 2\n        case _: return 3 if p is Truncated else 4\n"; got != want {
		t.Errorf("got:\n%s", got)
	}
}

// Nothing else is kept from its new form by a mistake, and what a person has to do is told at once:
// for each declaration the first place, and none that is wrong only because of another one.
// [spec: formatting/goes-on-past-mistakes]
func TestFormatGoesOnPastMistakes(t *testing.T) {
	t.Parallel()
	dir := written(t, map[string]string{
		"a.sa": `use std.net.http

fn wrong(r: http.Request) -> int:
    n: int = "a"
    if r.path == "":
        return n
    return 1

fn char(n: int) -> int:
    return n

fn usesWrong(n: int) -> int:
    return char(n)

type Bad(x: Nothing)

fn usesBad(b: Bad) -> int:
    return 1

fn right(r: http.Request) -> bool:
    return r.path == ""
`,
	})
	r, err := Format(dir, false)
	if err != nil {
		t.Fatal(err)
	}
	if got := content(t, dir, "a.sa"); strings.Contains(got, ".path") || strings.Count(got, "r.target") != 2 {
		t.Errorf("got:\n%s", got)
	}
	var lines []int
	for _, d := range r.Left {
		lines = append(lines, d.Pos.Line)
	}
	if !slices.Equal(lines, []int{4, 9, 13, 15}) {
		t.Errorf("left at %v: %v", lines, r.Left)
	}
	if r, err = Format(dir, false); err != nil || len(r.Files) != 0 || len(r.Left) != 0 {
		t.Errorf("a second time it says %v, %v", r, err)
	}
}

func TestFormatLeavesFilesWithErrorsAlone(t *testing.T) {
	t.Parallel()
	bad := "impl plain(x: int)->int:\n    return x +\n"
	dir := written(t, map[string]string{"spec.sa": mixedSpec, "code.sa": bad})
	r, err := Format(dir, false)
	if err != nil || len(r.Files) != 1 || len(r.Diagnostics) != 1 {
		t.Fatalf("got %v, %v", r, err)
	}
	if content(t, dir, "code.sa") != bad {
		t.Error("the file is another one")
	}
}

func TestCheckRemindsOfTheOrder(t *testing.T) {
	t.Parallel()
	r, err := Check(written(t, map[string]string{"spec.sa": mixedSpec, "code.sa": mixedCode}))
	if err != nil {
		t.Fatal(err)
	}
	if want := "spec.sa:1: law same belongs below fn plain; saru fmt puts it there"; !r.OK || !strings.HasSuffix(r.Reminder, want) || strings.Contains(r.Reminder, "\n") {
		t.Errorf("got %v, %q", r.OK, r.Reminder)
	}
	r, err = Check(written(t, map[string]string{"spec.sa": "fn plain(x: int) -> int:\n    return (x)\n"}))
	if err != nil || !r.OK || !strings.HasPrefix(r.Reminder, "layout: ") {
		t.Errorf("got %v, %v", r, err)
	}
	r, err = Check(written(t, map[string]string{"spec.sa": "fn plain(x: int) -> int:\n    return x\n"}))
	if err != nil || !r.OK || r.Reminder != "" {
		t.Errorf("got %v, %v", r, err)
	}
}
