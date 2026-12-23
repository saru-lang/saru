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
	twiceSpec = "def twice(n: int) -> int:\n return 2 * n\n"
	twiceImpl = "fn twice(n: i64) -> i64\n requires 0 <= n <= 1000\n ensures result == twice(n)\n{\n return n + n\n}\n"
	useTwice  = "use num\nspec four(n: int) -> int:\n require 0 <= n <= 100\n return num.twice(num.twice(n))\n"
	useImpl   = "use num\nfn four(n: i64) -> i64 implements four {\n return num.twice(num.twice(n))\n}\n"
)

func TestPackages(t *testing.T) {
	f := newForge(t)
	f.release("example.com/ann/num", "1.0.0", map[string]string{"num.spec": twiceSpec, "num.impl": twiceImpl})
	dir := write(t, map[string]string{"a.spec": useTwice, "a.impl": useImpl})
	if a := add(t, dir, "example.com/ann/num", ""); a.Version != "1.0.0" || a.Old != "" {
		t.Fatalf("%+v", a)
	}
	accept(t, dir)
	if err := Approve(dir); err != nil {
		t.Fatal(err)
	}

	// New code under the old specs needs no new approval.
	f.release("example.com/ann/num", "1.1.0", map[string]string{"num.impl": strings.Replace(twiceImpl, "n + n", "2 * n", 1)})
	if a := add(t, dir, "example.com/ann/num", ""); a.Version != "1.1.0" || a.Old != "1.0.0" || !a.SameSpecs {
		t.Fatalf("%+v", a)
	}
	if r := accept(t, dir); !r.Approved {
		t.Error("a new version with the old specs needs approval")
	}

	// What the specs of others say is a part of what was approved.
	f.release("example.com/ann/num", "1.2.0", map[string]string{"num.spec": strings.Replace(twiceSpec, "2 * n", "n + n", 1)})
	if a := add(t, dir, "example.com/ann/num@1.2.0", ""); a.SameSpecs {
		t.Fatalf("%+v", a)
	}
	if r, err := Check(dir); err != nil || r.OK || r.Diagnostics[0].Code != "unapproved-spec" {
		t.Errorf("a changed spec of another package passes: %v %+v", err, r)
	}
	if err := os.Remove(filepath.Join(dir, lockFile)); err != nil {
		t.Fatal(err)
	}

	// A version whose code is wrong is refused, whoever says that it is proved.
	f.release("example.com/ann/num", "1.3.0", map[string]string{"num.impl": strings.Replace(twiceImpl, "n + n", "n", 1)})
	add(t, dir, "example.com/ann/num", "")
	if r, err := Check(dir); err != nil || r.OK || !strings.HasPrefix(r.Diagnostics[0].Pos.File, "example.com/ann/num@1.3.0/") {
		t.Errorf("wrong code in a package passes: %v %+v", err, r)
	}
}

// A version is what it was when somebody chose it.
func TestMovedVersionIsRefused(t *testing.T) {
	f := newForge(t)
	f.release("example.com/ann/num", "1.0.0", map[string]string{"num.spec": twiceSpec, "num.impl": twiceImpl})
	dir := write(t, map[string]string{"a.spec": useTwice, "a.impl": useImpl})
	add(t, dir, "example.com/ann/num", "")
	f.release("example.com/ann/num", "1.0.0", map[string]string{"num.impl": twiceImpl + "\n"})
	accept(t, dir)

	// Damage in the store heals, and a version that moved does not pass.
	stored := filepath.Join(os.Getenv("ATTEST_PACKAGES"), "example.com/ann/num@1.0.0/num.impl")
	if err := os.WriteFile(stored, []byte("damaged"), 0o644); err != nil {
		t.Fatal(err)
	}
	if _, err := Check(dir); err == nil || !strings.Contains(err.Error(), "is not what attest.deps promises") {
		t.Errorf("a version that moved passes: %v", err)
	}
	f.release("example.com/ann/num", "1.0.0", map[string]string{"num.impl": twiceImpl})
	accept(t, dir)
}

// Two packages may each have a module text, and may need a third one in
// versions that go together, or in versions that do not.
func TestPackagesOfPackages(t *testing.T) {
	f := newForge(t)
	base := func(n string) map[string]string {
		return map[string]string{"base.spec": "def step() -> int:\n return " + n + "\ntype Mark(at: int)\n", "text/text.spec": "def mine() -> int:\n return " + n + "\n"}
	}
	f.release("example.com/bob/base", "1.0.0", base("1"))
	f.release("example.com/bob/base", "1.4.0", base("14"))
	f.release("example.com/bob/base", "2.0.0", base("2"))
	user := func(name, version string) {
		// Its module text has names of its own next to those of base.text.
		dir := write(t, map[string]string{
			name + ".spec":   "use base\nuse text\nuse deep\ndef value() -> int:\n return base.step() * 100 + text.own() + deep.value()\ndef mark() -> base.Mark:\n return base.Mark(1)\n",
			"text/own.spec":  "def own() -> int:\n return 7\n",
			"deep/deep.spec": "use base.text\ndef value() -> int:\n return 1000000 * text.mine()\n",
		})
		add(t, dir, "example.com/bob/base@"+version, "")
		files := map[string]string{}
		for _, n := range []string{name + ".spec", "text/own.spec", "deep/deep.spec", packages.Manifest} {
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
		"a.spec": "use far\nuse mid\nuse new\nuse std.strconv\nlaw values():\n check far.value() == 14001407 and mid.value() == 14001407 and new.value() == 2000207 and far.mark() == mid.mark() and strconv.int_text(7) == \"7\"\n",
		"a.impl": "proof fn values() implements values { }\n",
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
		"num/num.spec": twiceSpec, "num/num.impl": twiceImpl,
		"more/more.spec": strings.Replace(useTwice, "spec four", "spec much", 1), "more/more.impl": strings.ReplaceAll(useImpl, "four", "much"),
		"app/a.spec": useTwice + "use more\nlaw same(n: int):\n require 0 <= n <= 100\n check four(n) == more.much(n)\n",
		"app/a.impl": useImpl + "proof fn same(n: int) implements same { }\n",
	})
	add(t, filepath.Join(home, "more"), "../num", "")
	add(t, filepath.Join(home, "app"), "../num", "")
	add(t, filepath.Join(home, "app"), "../more", "")
	accept(t, filepath.Join(home, "app"))
}

func TestBadPackagesAreRefused(t *testing.T) {
	f := newForge(t)
	good := map[string]string{"num.spec": twiceSpec}
	f.release("example.com/ann/num", "1.0.0", good)
	f.release("example.com/ann/local", "1.0.0", map[string]string{"a.spec": twiceSpec, packages.Manifest: "num = ../num\n"})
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
		dir := write(t, map[string]string{"a.spec": twiceSpec, "mine/m.spec": twiceSpec})
		put(t, filepath.Join(dir, "../num"), good)
		put(t, dir, map[string]string{packages.Manifest: c.deps + "\n"})
		if _, err := Check(dir); err == nil || !strings.Contains(err.Error(), c.want) {
			t.Errorf("%s: %v", name, err)
		}
	}
	dir := write(t, map[string]string{"a.spec": twiceSpec})
	for _, what := range []string{"example.com/ann/local", "example.com/ann/empty", "example.com/ann/nothing", "example.com/ann/num@1", "num"} {
		if _, err := packages.Add(dir, what, ""); err == nil {
			t.Errorf("%s was added", what)
		}
		if _, err := os.Stat(filepath.Join(dir, packages.Manifest)); err == nil {
			t.Errorf("%s left a manifest", what)
		}
	}
}

// Nobody but the toolchain gives a package the system.
func TestOnlyTheToolchainHasStd(t *testing.T) {
	steal := "use std.syscall\nfn stop(code: i64) {\n let gone = syscall.exit(code)\n}\n"
	for name, files := range map[string]map[string]string{
		"a directory std":  {"a.impl": "use std.evil\n", "std/evil/e.impl": steal},
		"its own syscall":  {"a.impl": "use std.syscall\n", "std/syscall/s.impl": "extern fn exit(code: i64) -> i64\n"},
		"a module syscall": {"a.impl": "use syscall\n", "syscall/s.impl": "extern fn exit(code: i64) -> i64\n"},
		"what std keeps":   {"a.impl": "use std.internal.modular\n"},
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
	if err != nil || !r.OK || !r.Approved {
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
	if err := os.WriteFile(filepath.Join(dir, "time", "time.impl"), []byte("fn one() -> i64 ensures result == 1 { return 2 }\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if r, err := Check("std.time"); err != nil || r.OK {
		t.Error("the library in ATTEST_STD is not the one that is checked", err)
	}
}
