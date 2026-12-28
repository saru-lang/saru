package toolchain

import (
	"maps"
	"os"
	"path/filepath"
	"slices"
	"testing"

	"github.com/saru-lang/saru/pkg/cache"
	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/native"
)

// What saru test has built is used again until something changes that it was made from, be it in
// a package that it needs. A test that is chosen by name has only its own programs built.
func TestBuiltProgramsAreUsedAgain(t *testing.T) {
	t.Setenv("SARU_CACHE", t.TempDir())
	base := write(t, map[string]string{
		"far/saru.toml":  "[package]\nname = \"far\"\n",
		"far/spec.sa":    "fn two() -> int:\n    ensure 0 <= result <= 9\n",
		"far/far.sa":     "pub impl two() -> int:\n    return 2\n",
		"near/saru.toml": "[package]\nname = \"near\"\n\n[dependencies]\nfar = \"../far\"\n",
		"near/spec.sa":   "fn same() -> int:\n    ensure 0 <= result <= 9\n",
		"near/near.sa":   "use far\n\npub impl same() -> int:\n    return far.two()\n",
		"own/saru.toml":  "[package]\nname = \"own\"\n\n[dependencies]\nnear = \"../near\"\n",
		"own/spec.sa":    "fn nothing():\n    pass\n",

		"own/examples/count/saru.toml": "[package]\nname = \"count\"\n\n[dependencies]\nnear = \"../../../near\"\n",
		"own/examples/count/main.sa":   "use near\n\nfn main(args: List[bytes]) -> int:\n    return near.same() + len(embed(\"text\"))\n",
		"own/examples/count/text":      "",
		"own/examples/quiet/main.sa":   "fn main(args: List[bytes]) -> int:\n    return 0\n",

		"own/tests/all.sa": `use std::test

fn counts():
    test.equal(test.run([], program = "examples/count").status, 2)

fn isQuiet():
    test.equal(test.run([], program = "examples/quiet").status, 0)
`,
	})
	kept := cache.Programs(os.Getenv("SARU_CACHE"))
	built := func() map[string]os.FileInfo {
		out := map[string]os.FileInfo{}
		names, err := filepath.Glob(filepath.Join(kept, "*.made"))
		if err != nil {
			t.Fatal(err)
		}
		for _, n := range names {
			if out[n], err = os.Stat(n); err != nil {
				t.Fatal(err)
			}
		}
		return out
	}
	// run says how many tests passed, and how many times something was built.
	run := func(only string) (passed, anew int) {
		t.Helper()
		before := built()
		r, err := Test(filepath.Join(base, "own"), TestOptions{Only: only})
		if err != nil {
			t.Fatal(err)
		}
		if r.Refused != nil {
			t.Fatal(r.Refused.Diagnostics)
		}
		for n, now := range built() {
			if was, ok := before[n]; !ok || !os.SameFile(was, now) {
				anew++
			}
		}
		return r.Passed, anew
	}
	expect := func(what, only string, passed, anew int) {
		t.Helper()
		if p, a := run(only); p != passed || a != anew {
			t.Errorf("%s: %d passed and %d were built, not %d and %d", what, p, a, passed, anew)
		}
	}
	change := func(name, text string) {
		t.Helper()
		if err := os.WriteFile(filepath.Join(base, name), []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	expect("one test has its own program", "isQuiet", 1, 2)
	expect("the other program comes with the other test", "", 2, 1)
	expect("nothing has changed", "", 2, 0)
	change("far/far.sa", "pub impl two() -> int:\n    return 3\n")
	expect("a package that a needed one needs", "", 1, 1)
	change("far/far.sa", "pub impl two() -> int:\n    return 2\n")
	expect("it is as it was", "", 2, 0)
	change("own/examples/count/text", "more")
	expect("a file that the program embeds", "", 1, 1)
	change("own/examples/quiet/main.sa", "fn main(args: List[bytes]) -> int:\n    return 1\n")
	expect("the program itself", "", 0, 1)
	change("own/tests/all.sa", "use std::test\n\nfn isLoud():\n    test.equal(test.run([], program = \"examples/quiet\").status, 1)\n")
	expect("the tests", "", 1, 1)

	files := slices.Collect(maps.Keys(built()))
	for _, n := range files {
		if err := os.WriteFile(n, []byte("{"), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	expect("what is kept is damaged", "", 1, 2)
	if err := os.RemoveAll(filepath.Join(base, "own/examples/quiet")); err != nil {
		t.Fatal(err)
	}
	if r, err := Test(filepath.Join(base, "own"), TestOptions{}); err != nil || r.Refused == nil {
		t.Errorf("a program that is gone gives %v, %v", r, err)
	}
}

// Another saru, and another way to build, make another program of the same sources.
func TestWhatElseABuiltProgramDependsOn(t *testing.T) {
	t.Parallel()
	p := &frontend.Package{Files: map[string]string{"main.sa": ""}}
	seen := map[string]bool{}
	for _, one := range []struct {
		saru string
		how  native.Options
		more string
	}{
		{"one", native.Options{Target: Linux}, ""},
		{"another", native.Options{Target: Linux}, ""},
		{"one", native.Options{Target: LinuxX86}, ""},
		{"one", native.Options{Target: Linux, CheckMemory: true}, ""},
		{"one", native.Options{Target: Linux}, "tests"},
	} {
		key := (&maker{saru: one.saru}).key(p, one.how, one.more)
		if seen[key] {
			t.Errorf("%+v is taken for one before", one)
		}
		seen[key] = true
	}
}
