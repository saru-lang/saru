package toolchain

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/saltbo/attest/pkg/packages"
	"github.com/saltbo/attest/std"
)

// forge stands for the servers that have the repositories of packages.
type forge struct {
	t   *testing.T
	dir string
}

func newForge(t *testing.T) *forge {
	f := &forge{t, t.TempDir()}
	t.Setenv("ATTEST_PACKAGES", t.TempDir())
	t.Setenv("GIT_CONFIG_GLOBAL", os.DevNull)
	t.Setenv("GIT_CONFIG_COUNT", "1")
	t.Setenv("GIT_CONFIG_KEY_0", "url.file://"+f.dir+"/.insteadOf")
	t.Setenv("GIT_CONFIG_VALUE_0", "https://")
	for _, who := range []string{"AUTHOR", "COMMITTER"} {
		t.Setenv("GIT_"+who+"_NAME", "somebody")
		t.Setenv("GIT_"+who+"_EMAIL", "somebody@example.com")
	}
	return f
}

// release makes the files a version of the package at source.
func (f *forge) release(source, version string, files map[string]string) {
	f.t.Helper()
	dir := filepath.Join(f.dir, source)
	os.MkdirAll(dir, 0o755)
	put(f.t, dir, files)
	for _, args := range [][]string{{"init", "-q"}, {"add", "-A"}, {"commit", "-q", "--allow-empty", "-m", version}, {"tag", "-f", "v" + version}} {
		c := exec.Command("git", args...)
		c.Dir = dir
		if out, err := c.CombinedOutput(); err != nil {
			f.t.Fatalf("git %v: %s", args, out)
		}
	}
}

func put(t *testing.T, dir string, files map[string]string) {
	t.Helper()
	for n, s := range files {
		file := filepath.Join(dir, n)
		if err := os.MkdirAll(filepath.Dir(file), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(file, []byte(s), 0o644); err != nil {
			t.Fatal(err)
		}
	}
}

func add(t *testing.T, dir, what, name string) *packages.Added {
	t.Helper()
	a, err := packages.Add(dir, what, name)
	if err != nil {
		t.Fatal(err)
	}
	return a
}

func accept(t *testing.T, dir string) *Result {
	t.Helper()
	r, err := Check(dir)
	if err != nil {
		t.Fatal(err)
	}
	for _, d := range r.Diagnostics {
		t.Errorf("%s\n goal %s", d, d.Goal)
	}
	return r
}

const (
	twiceSpec = `fn twice(n: int) -> int:
    require -1000 <= n <= 1000
    return 2 * n
`
	twiceImpl = `impl twice(n: int) -> int:
    return n + n
`
	useTwice = `use num
fn four(n: int) -> int:
    require 0 <= n <= 100
    return num.twice(num.twice(n))
`
	useImpl = `use num
impl four(n: int) -> int:
    return num.twice(num.twice(n))
`
)

func TestPackages(t *testing.T) {
	f := newForge(t)
	f.release("example.com/ann/num", "1.0.0", map[string]string{"spec.pavo": twiceSpec, "num.pavo": twiceImpl})
	dir := write(t, map[string]string{"spec.pavo": useTwice, "a.pavo": useImpl})
	if a := add(t, dir, "example.com/ann/num", ""); a.Version != "1.0.0" || a.Old != "" {
		t.Fatalf("%+v", a)
	}
	accept(t, dir)

	// New code under the old specs.
	f.release("example.com/ann/num", "1.1.0", map[string]string{"num.pavo": strings.Replace(twiceImpl, "n + n", "2 * n", 1)})
	if a := add(t, dir, "example.com/ann/num", ""); a.Version != "1.1.0" || a.Old != "1.0.0" || !a.SameSpecs {
		t.Fatalf("%+v", a)
	}
	accept(t, dir)

	// Another spec.
	f.release("example.com/ann/num", "1.2.0", map[string]string{"spec.pavo": strings.Replace(twiceSpec, "2 * n", "n + n", 1)})
	if a := add(t, dir, "example.com/ann/num@1.2.0", ""); a.SameSpecs {
		t.Fatalf("%+v", a)
	}
	accept(t, dir)

	// A version whose code is wrong is refused, whoever says that it is proved.
	f.release("example.com/ann/num", "1.3.0", map[string]string{"num.pavo": strings.Replace(twiceImpl, "n + n", "n", 1)})
	add(t, dir, "example.com/ann/num", "")
	if r, err := Check(dir); err != nil || r.OK || !strings.HasPrefix(r.Diagnostics[0].Pos.File, "example.com/ann/num@1.3.0/") {
		t.Errorf("wrong code in a package passes: %v %+v", err, r)
	}
}

// A version is what it was when somebody chose it.
func TestMovedVersionIsRefused(t *testing.T) {
	f := newForge(t)
	f.release("example.com/ann/num", "1.0.0", map[string]string{"spec.pavo": twiceSpec, "num.pavo": twiceImpl})
	dir := write(t, map[string]string{"spec.pavo": useTwice, "a.pavo": useImpl})
	add(t, dir, "example.com/ann/num", "")
	f.release("example.com/ann/num", "1.0.0", map[string]string{"num.pavo": twiceImpl + "\n"})
	accept(t, dir)

	// Damage in the store heals, and a version that moved does not pass.
	stored := filepath.Join(os.Getenv("ATTEST_PACKAGES"), "example.com/ann/num@1.0.0/num.pavo")
	if err := os.WriteFile(stored, []byte("damaged"), 0o644); err != nil {
		t.Fatal(err)
	}
	if _, err := Check(dir); err == nil || !strings.Contains(err.Error(), "is not what attest.deps promises") {
		t.Errorf("a version that moved passes: %v", err)
	}
	f.release("example.com/ann/num", "1.0.0", map[string]string{"num.pavo": twiceImpl})
	accept(t, dir)
}

// Two packages may each have a module text, and may need a third one in
// versions that go together, or in versions that do not.
func TestPackagesOfPackages(t *testing.T) {
	f := newForge(t)
	base := func(n string) map[string]string {
		return map[string]string{"spec.pavo": `fn step() -> int:
    return ` + n + `
type Mark(at: int)
`, "text/spec.pavo": `fn mine() -> int:
    return ` + n + "\n"}
	}
	f.release("example.com/bob/base", "1.0.0", base("1"))
	f.release("example.com/bob/base", "1.4.0", base("14"))
	f.release("example.com/bob/base", "2.0.0", base("2"))
	user := func(name, version string) {
		// Its module text has names of its own next to those of base.text.
		dir := write(t, map[string]string{
			"spec.pavo": `use base
use text
use deep
fn value() -> int:
    return base.step() * 100 + text.own() + deep.value()
fn mark() -> base.Mark:
    return base.Mark(1)
`,
			"text/spec.pavo": `fn own() -> int:
    return 7
`,
			"deep/spec.pavo": `use base.text
fn value() -> int:
    return 1000000 * text.mine()
`,
		})
		add(t, dir, "example.com/bob/base@"+version, "")
		files := map[string]string{}
		for _, n := range []string{"spec.pavo", "text/spec.pavo", "deep/spec.pavo", packages.Manifest} {
			b, err := os.ReadFile(filepath.Join(dir, n))
			if err != nil {
				t.Fatal(err)
			}
			files[n] = string(b)
		}
		f.release("example.com/ann/"+name, "1.0.0", files)
	}
	user("far", "1.0.0")
	user("mid", "1.4.0")
	user("new", "2.0.0")
	dir := write(t, map[string]string{
		"spec.pavo": `use far
use mid
use new
use std.strconv
law values():
    ensure far.value() == 14001407 and mid.value() == 14001407 and new.value() == 2000207 and far.mark() == mid.mark() and strconv.intText(7) == "7"
`,
		"a.pavo": `proof values():
    pass
`,
	})
	for _, n := range []string{"far", "mid", "new"} {
		add(t, dir, "example.com/ann/"+n, "")
	}
	accept(t, dir)
}

func TestPackageOnThisMachine(t *testing.T) {
	t.Setenv("ATTEST_PACKAGES", t.TempDir())
	home := t.TempDir()
	put(t, home, map[string]string{
		"num/spec.pavo": twiceSpec, "num/num.pavo": twiceImpl,
		"more/spec.pavo": strings.Replace(useTwice, "fn four", "fn much", 1), "more/more.pavo": strings.ReplaceAll(useImpl, "four", "much"),
		"app/spec.pavo": useTwice + `use more
law same(n: int):
    require 0 <= n <= 100
    ensure four(n) == more.much(n)
`,
		"app/a.pavo": useImpl + `proof same(n: int):
    pass
`,
	})
	add(t, filepath.Join(home, "more"), "../num", "")
	add(t, filepath.Join(home, "app"), "../num", "")
	add(t, filepath.Join(home, "app"), "../more", "")
	accept(t, filepath.Join(home, "app"))
}

func TestBadPackagesAreRefused(t *testing.T) {
	f := newForge(t)
	good := map[string]string{"spec.pavo": twiceSpec}
	f.release("example.com/ann/num", "1.0.0", good)
	f.release("example.com/ann/local", "1.0.0", map[string]string{"spec.pavo": twiceSpec, packages.Manifest: "num = ../num\n"})
	f.release("example.com/ann/empty", "1.0.0", map[string]string{"README.md": "nothing"})
	zero := "sha256:" + strings.Repeat("0", 64)
	for name, c := range map[string]struct{ deps, want string }{
		"no digest":        {"num = example.com/ann/num 1.0.0", "a line is"},
		"another digest":   {"num = example.com/ann/num 1.0.0 " + zero, "is not what"},
		"no such version":  {"num = example.com/ann/num 3.0.0 " + zero, "git fetch"},
		"an option":        {"num = --upload-pack=x 1.0.0 " + zero, "no place"},
		"leaves the store": {"num = example.com/../../x 1.0.0 " + zero, "no place"},
		"a scheme":         {"num = ext::sh 1.0.0 " + zero, "no place"},
		"std":              {"std = example.com/ann/num 1.0.0 " + zero, "cannot be the name"},
		"a word":           {"match = example.com/ann/num 1.0.0 " + zero, "cannot be the name"},
		"twice":            {"num = ../a\nnum = ../b", "given twice"},
		"a directory":      {"mine = ../num", "names both"},
		"not here":         {"num = ../nowhere", "no such file"},
	} {
		dir := write(t, map[string]string{"spec.pavo": twiceSpec, "mine/spec.pavo": twiceSpec})
		put(t, filepath.Join(dir, "../num"), good)
		put(t, dir, map[string]string{packages.Manifest: c.deps + "\n"})
		if _, err := Check(dir); err == nil || !strings.Contains(err.Error(), c.want) {
			t.Errorf("%s: %v", name, err)
		}
	}
	dir := write(t, map[string]string{"spec.pavo": twiceSpec})
	for _, what := range []string{"example.com/ann/local", "example.com/ann/empty", "example.com/ann/nothing", "example.com/ann/num@1", "num"} {
		if _, err := packages.Add(dir, what, ""); err == nil {
			t.Errorf("%s was added", what)
		}
		if _, err := os.Stat(filepath.Join(dir, packages.Manifest)); err == nil {
			t.Errorf("%s left a manifest", what)
		}
	}
}

// What is internal to a package is for its own modules.
func TestInternalModules(t *testing.T) {
	f := newForge(t)
	f.release("example.com/ann/num", "1.0.0", map[string]string{
		"spec.pavo": twiceSpec, "num.pavo": "use internal.sums\nimpl twice(n: int) -> int:\n    return sums.both(n, n)\n",
		"internal/sums/spec.pavo": "fn both(a: int, b: int) -> int:\n    require -1000 <= a <= 1000 and -1000 <= b <= 1000\n    return a + b\n",
	})
	dir := write(t, map[string]string{"spec.pavo": useTwice, "a.pavo": useImpl})
	add(t, dir, "example.com/ann/num", "")
	accept(t, dir)
	put(t, dir, map[string]string{"b.pavo": "use num.internal.sums\nfn three() -> int:\n    return sums.both(1, 2)\n"})
	if r, err := Check(dir); err != nil || r.OK || r.Diagnostics[0].Code != "internal" {
		t.Errorf("another package uses an internal module: %v %+v", err, r)
	}
}

// Nobody but the toolchain gives a package the system.
func TestOnlyTheToolchainHasStd(t *testing.T) {
	steal := `use std.syscall
fn stop(code: int):
    gone = syscall.exit(code)
`
	for name, files := range map[string]map[string]string{
		"a directory std":  {"a.pavo": "use std.evil\n", "std/evil/e.pavo": steal},
		"its own syscall":  {"a.pavo": "use std.syscall\n", "std/syscall/s.pavo": "extern fn exit(code: int) -> int\n"},
		"a module syscall": {"a.pavo": "use syscall\n", "syscall/s.pavo": "extern fn exit(code: int) -> int\n"},
		"what std keeps":   {"a.pavo": "use std.internal.modular\n"},
	} {
		if r := check(t, files); r.OK {
			t.Errorf("%s is accepted", name)
		}
	}
}

// Nothing proves the standard library again for those who use it, so this has to.
func TestStdIsProved(t *testing.T) {
	for _, m := range std.Modules() {
		t.Run(m, func(t *testing.T) {
			t.Parallel()
			r, err := Check(m)
			if err != nil {
				t.Fatal(err)
			}
			for _, d := range r.Diagnostics {
				t.Error(d)
			}
		})
	}
}

// A module of the standard library is checked by its name, and may use what the
// library keeps to itself.
func TestStdByName(t *testing.T) {
	r, err := Check("std.time")
	if err != nil || !r.OK {
		t.Fatal(r, err)
	}
	if _, err := Check("std.nothing"); err == nil {
		t.Error("found a module that does not exist")
	}
	dir := t.TempDir()
	t.Setenv("ATTEST_STD", dir)
	if err := os.MkdirAll(filepath.Join(dir, "time"), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "time", "time.pavo"), []byte(`fn one() -> int:
    ensure result == 1
    return 2
`), 0o644); err != nil {
		t.Fatal(err)
	}
	if r, err := Check("std.time"); err != nil || r.OK {
		t.Error("the library in ATTEST_STD is not the one that is checked", err)
	}
}
