package toolchain

import (
	"os"
	"path/filepath"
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
