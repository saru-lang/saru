package toolchain

import (
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/pkg/packages"
	"github.com/saru-lang/saru/std"
)

// forge stands for the servers that have the repositories of packages.
type forge struct {
	t   *testing.T
	dir string
}

func newForge(t *testing.T) *forge {
	f := &forge{t, t.TempDir()}
	t.Setenv("SARU_PACKAGES", t.TempDir())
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

// add writes down what saru add would, without its check, and gives what it says.
func add(t *testing.T, dir, what, name string) string {
	t.Helper()
	p, err := packages.Add(dir, what, name)
	if err == nil {
		err = p.Write()
	}
	if err != nil {
		t.Fatal(err)
	}
	return p.String()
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
	twiceImpl = `pub impl twice(n: int) -> int:
    return n + n
`
	useTwice = `use num
fn four(n: int) -> int:
    require 0 <= n <= 100
    return num.twice(num.twice(n))
`
	useImpl = `use num
pub impl four(n: int) -> int:
    return num.twice(num.twice(n))
`
)

func TestPackages(t *testing.T) {
	f := newForge(t)
	f.release("example.com/ann/num", "1.0.0", map[string]string{"spec.sa": twiceSpec, "num.sa": twiceImpl})
	dir := write(t, map[string]string{"spec.sa": useTwice, "a.sa": useImpl})
	if a := add(t, dir, "example.com/ann/num", ""); a != `num = "example.com/ann/num 1.0.0"` {
		t.Fatal(a)
	}
	accept(t, dir)

	// New code under the old specs.
	f.release("example.com/ann/num", "1.1.0", map[string]string{"num.sa": strings.Replace(twiceImpl, "n + n", "2 * n", 1)})
	if a := add(t, dir, "example.com/ann/num", ""); !strings.HasSuffix(a, "num 1.0.0 -> 1.1.0, with the same specs") {
		t.Fatal(a)
	}
	accept(t, dir)

	// Another spec.
	f.release("example.com/ann/num", "1.2.0", map[string]string{"spec.sa": strings.Replace(twiceSpec, "2 * n", "n + n", 1)})
	if a := add(t, dir, "example.com/ann/num@1.2.0", ""); !strings.HasSuffix(a, "num 1.1.0 -> 1.2.0, with other specs: spec.sa") {
		t.Fatal(a)
	}
	accept(t, dir)

	// A version whose code is wrong is refused, whoever says that it is proved.
	f.release("example.com/ann/num", "1.3.0", map[string]string{"num.sa": strings.Replace(twiceImpl, "n + n", "n", 1)})
	add(t, dir, "example.com/ann/num", "")
	if r, err := Check(dir); err != nil || r.OK || !strings.HasPrefix(r.Diagnostics[0].Pos.File, "example.com/ann/num@1.3.0/") {
		t.Errorf("wrong code in a package passes: %v %+v", err, r)
	}
}

// Two places that differ in capital letters alone are two packages, also where
// the disk takes their names for one.
func TestCapitalsTellPackagesApart(t *testing.T) {
	f := newForge(t)
	f.release("example.com/ann/num", "1.0.0", map[string]string{"spec.sa": twiceSpec, "num.sa": twiceImpl})
	one := write(t, map[string]string{"spec.sa": useTwice, "a.sa": useImpl})
	add(t, one, "example.com/ann/num", "")
	f.release("example.com/Ann/num", "1.0.0", map[string]string{"spec.sa": twiceSpec, "num.sa": strings.Replace(twiceImpl, "n + n", "n", 1)})
	two := write(t, map[string]string{"spec.sa": useTwice, "a.sa": useImpl})
	add(t, two, "example.com/Ann/num", "")
	if r, err := Check(two); err != nil || r.OK {
		t.Errorf("one package stands for the other: %v", err)
	}
	accept(t, one)
}

// A version is what it was when somebody chose it.
func TestMovedVersionIsRefused(t *testing.T) {
	f := newForge(t)
	f.release("example.com/ann/num", "1.0.0", map[string]string{"spec.sa": twiceSpec, "num.sa": twiceImpl})
	dir := write(t, map[string]string{"spec.sa": useTwice, "a.sa": useImpl})
	add(t, dir, "example.com/ann/num", "")
	f.release("example.com/ann/num", "1.0.0", map[string]string{"num.sa": twiceImpl + "\n"})
	accept(t, dir)

	// Damage in the store heals, and a version that moved does not pass.
	stored := filepath.Join(os.Getenv("SARU_PACKAGES"), "example.com/ann/num@1.0.0/num.sa")
	if err := os.WriteFile(stored, []byte("damaged"), 0o644); err != nil {
		t.Fatal(err)
	}
	if _, err := Check(dir); err == nil || !strings.Contains(err.Error(), "is not what saru.lock promises") {
		t.Errorf("a version that moved passes: %v", err)
	}
	f.release("example.com/ann/num", "1.0.0", map[string]string{"num.sa": twiceImpl})
	accept(t, dir)
}

// Two packages may each have a module text, and may need a third one in
// versions that go together, or in versions that do not.
func TestPackagesOfPackages(t *testing.T) {
	f := newForge(t)
	base := func(n string) map[string]string {
		return map[string]string{"spec.sa": `fn step() -> int:
    return ` + n + `
pub type Mark(at: int)
`, "text/spec.sa": `fn mine() -> int:
    return ` + n + "\n", "a.sa": "pub impl step() -> int\n", "text/a.sa": "pub impl mine() -> int\n"}
	}
	f.release("example.com/bob/base", "1.0.0", base("1"))
	f.release("example.com/bob/base", "1.4.0", base("14"))
	f.release("example.com/bob/base", "2.0.0", base("2"))
	user := func(name, version string) {
		// Its module text has names of its own next to those of base.text.
		dir := write(t, map[string]string{
			"spec.sa": `use base
use text
use deep
fn value() -> int:
    return base.step() * 100 + text.mine() + deep.value()
fn mark() -> base.Mark:
    return base.Mark(1)
`,
			"a.sa": "use base\n\npub impl value() -> int\npub impl mark() -> base.Mark\n",
			"text/spec.sa": `fn mine() -> int:
    return 7
`,
			"deep/spec.sa": `use base::text
fn value() -> int:
    return 1000000 * text.mine()
`,
			"text/a.sa": "pub impl mine() -> int\n",
			"deep/a.sa": "pub impl value() -> int\n",
		})
		add(t, dir, "example.com/bob/base@"+version, "")
		files := map[string]string{}
		for _, n := range []string{"spec.sa", "a.sa", "text/spec.sa", "text/a.sa", "deep/spec.sa", "deep/a.sa", packages.Manifest} {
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
		"spec.sa": `use far
use mid
use new
law values():
    ensure far.value() == 14001407 and mid.value() == 14001407 and new.value() == 2000207 and far.mark() == mid.mark() and (7).decimal() == "7"
`,
		"a.sa": `proof values():
    pass
`,
	})
	for _, n := range []string{"far", "mid", "new"} {
		add(t, dir, "example.com/ann/"+n, "")
	}
	accept(t, dir)

	// Every version that any of them asks for has its line.
	var listed []string
	for _, l := range strings.Split(strings.TrimSpace(text(t, filepath.Join(dir, packages.Lock))), "\n") {
		listed = append(listed, strings.TrimPrefix(l[:strings.LastIndexByte(l, ' ')], "example.com/"))
	}
	if got, want := strings.Join(listed, ", "), "ann/far 1.0.0, ann/mid 1.0.0, ann/new 1.0.0, bob/base 1.0.0, bob/base 1.4.0, bob/base 2.0.0"; got != want {
		t.Errorf("saru.lock lists %s, not %s", got, want)
	}
}

func TestPackageOnThisMachine(t *testing.T) {
	t.Setenv("SARU_PACKAGES", t.TempDir())
	home := t.TempDir()
	put(t, home, map[string]string{
		"num/spec.sa": twiceSpec, "num/num.sa": twiceImpl,
		"more/spec.sa": strings.Replace(useTwice, "fn four", "fn much", 1), "more/more.sa": strings.ReplaceAll(useImpl, "four", "much"),
		"app/spec.sa": useTwice + `use more
law same(n: int):
    require 0 <= n <= 100
    ensure four(n) == more.much(n)
`,
		"app/a.sa": useImpl + `proof same(n: int):
    pass
`,
	})
	add(t, filepath.Join(home, "more"), "../num", "")
	add(t, filepath.Join(home, "app"), "../num", "")
	add(t, filepath.Join(home, "app"), "../more", "")
	accept(t, filepath.Join(home, "app"))
	if sum := text(t, filepath.Join(home, "app", packages.Lock)); sum != "" {
		t.Errorf("a package on this machine has a digest:\n%s", sum)
	}
}

// A program in a directory of the library that it uses names the one above it.
func TestProgramWithinItsLibrary(t *testing.T) {
	t.Parallel()
	home := t.TempDir()
	put(t, home, map[string]string{
		"spec.sa": twiceSpec, "num.sa": twiceImpl,
		"app/saru.toml": "[dependencies]\nnum = \"..\"\n",
		"app/spec.sa":   useTwice, "app/a.sa": useImpl,
	})
	accept(t, filepath.Join(home, "app"))
	accept(t, home)
}

// text gives what a file holds, and "" if there is none.
func text(t *testing.T, file string) string {
	t.Helper()
	b, err := os.ReadFile(file)
	if err != nil && !os.IsNotExist(err) {
		t.Fatal(err)
	}
	return string(b)
}

// refused checks that no command uses the packages of dir, or writes a file.
func refused(t *testing.T, dir, want string) {
	t.Helper()
	mod, sum := filepath.Join(dir, packages.Manifest), filepath.Join(dir, packages.Lock)
	before := text(t, mod) + text(t, sum)
	_, check := Check(dir)
	_, build := Build(dir, "four", filepath.Join(t.TempDir(), "four"), native.Options{Target: Host()})
	_, run := Run(dir, Entry{"four", "four"}, native.Options{}, []string{"1"})
	_, _, perf := Perf(dir, "four", []string{"1"}, nil)
	for i, err := range []error{check, build, run, perf} {
		if err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: %v, not %q", []string{"check", "build", "run", "perf"}[i], err, want)
		}
	}
	if text(t, mod)+text(t, sum) != before {
		t.Error("a command that only reads has written")
	}
}

var zero = "sha256:" + strings.Repeat("0", 64)

// saru.lock of the package at hand has the digest of all that is needed.
func TestLock(t *testing.T) {
	f := newForge(t)
	f.release("example.com/ann/base", "1.0.0", map[string]string{"spec.sa": twiceSpec, "num.sa": twiceImpl})
	// What a needed package says of digests counts for nothing.
	f.release("example.com/ann/num", "1.0.0", map[string]string{
		"spec.sa": twiceSpec, "num.sa": "use base\npub impl twice(n: int) -> int:\n    return base.twice(n)\n",
		packages.Manifest: "[dependencies]\nbase = \"example.com/ann/base 1.0.0\"\n",
		packages.Lock:     "example.com/ann/base 1.0.0 " + zero + "\nnot a line\n",
	})
	dir := write(t, map[string]string{"spec.sa": useTwice, "a.sa": useImpl})
	mod, file := filepath.Join(dir, packages.Manifest), filepath.Join(dir, packages.Lock)
	add(t, dir, "example.com/ann/num", "")
	accept(t, dir)
	if got := text(t, mod); got != "[dependencies]\nnum = \"example.com/ann/num 1.0.0\"\n" {
		t.Errorf("saru.toml is %q", got)
	}
	sum := text(t, file)
	lines := strings.SplitAfter(sum, "\n")
	if len(lines) != 3 || !strings.HasPrefix(lines[0], "example.com/ann/base 1.0.0 sha256:") || !strings.HasPrefix(lines[1], "example.com/ann/num 1.0.0 sha256:") {
		t.Fatalf("saru.lock is %q", sum)
	}
	set := func(sum string) { put(t, dir, map[string]string{packages.Lock: sum}) }

	for i, name := range []string{"base", "num"} {
		set(lines[1-i])
		refused(t, dir, "example.com/ann/"+name+" 1.0.0 is not in saru.lock")
		set("example.com/ann/" + name + " 1.0.0 " + zero + "\n" + lines[1-i])
		refused(t, dir, "example.com/ann/"+name+" 1.0.0 is not what saru.lock promises")

		// add does not replace a digest.
		before := text(t, mod) + text(t, file)
		if _, err := packages.Add(dir, "example.com/ann/num", ""); err == nil || !strings.Contains(err.Error(), "is not what saru.lock promises") {
			t.Errorf("add replaces the digest of %s: %v", name, err)
		}
		if text(t, mod)+text(t, file) != before {
			t.Error("add wrote although it refused")
		}
	}

	// A line that nothing needs does no harm, and add takes it away.
	set("example.com/ann/gone 1.0.0 " + zero + "\n" + sum)
	accept(t, dir)
	add(t, dir, "example.com/ann/num", "")
	if got := text(t, file); got != sum {
		t.Errorf("saru.lock is %q, not %q", got, sum)
	}

	// What a package on this machine needs has its line too.
	other := write(t, map[string]string{"spec.sa": twiceSpec})
	put(t, filepath.Join(other, "../mine"), map[string]string{"spec.sa": twiceSpec, packages.Lock: "not a line\n", packages.Manifest: "[dependencies]\nbase = \"example.com/ann/base 1.0.0\"\n"})
	add(t, other, "../mine", "")
	if got := text(t, filepath.Join(other, packages.Lock)); got != lines[0] {
		t.Errorf("saru.lock is %q, not %q", got, lines[0])
	}
}

func TestBadPackagesAreRefused(t *testing.T) {
	f := newForge(t)
	good := map[string]string{"spec.sa": twiceSpec}
	f.release("example.com/ann/num", "1.0.0", good)
	f.release("example.com/ann/local", "1.0.0", map[string]string{"spec.sa": twiceSpec, packages.Manifest: "[dependencies]\nnum = \"../num\"\n"})
	f.release("example.com/ann/empty", "1.0.0", map[string]string{"README.md": "nothing"})
	line := "example.com/ann/num 1.0.0 " + zero + "\n"
	for name, c := range map[string]struct{ needs, lock, want string }{
		"no digest":       {`num = "example.com/ann/num 1.0.0"`, "", "is not in saru.lock"},
		"half a line":     {`num = "example.com/ann/num 1.0.0"`, "example.com/ann/num 1.0.0\n", "a line is"},
		"two digests":     {`num = "example.com/ann/num 1.0.0"`, line + line, "given twice"},
		"another digest":  {`num = "example.com/ann/num 1.0.0"`, line, "is not what"},
		"no such version": {`num = "example.com/ann/num 3.0.0"`, "example.com/ann/num 3.0.0 " + zero, "git fetch"},
		"a directory":     {`mine = "../num"`, "", "names both"},
		"not here":        {`num = "../nowhere"`, "", "no such file"},
	} {
		dir := write(t, map[string]string{"spec.sa": twiceSpec, "mine/spec.sa": twiceSpec})
		put(t, filepath.Join(dir, "../num"), good)
		put(t, dir, map[string]string{packages.Manifest: "[dependencies]\n" + c.needs + "\n", packages.Lock: c.lock})
		if _, err := Check(dir); err == nil || !strings.Contains(err.Error(), c.want) {
			t.Errorf("%s: %v", name, err)
		}
	}
	dir := write(t, map[string]string{"spec.sa": twiceSpec})
	for _, what := range []string{"example.com/ann/local", "example.com/ann/empty", "example.com/ann/nothing", "example.com/ann/num@1", "num"} {
		if _, err := packages.Add(dir, what, ""); err == nil {
			t.Errorf("%s was added", what)
		}
		for _, file := range []string{packages.Manifest, packages.Lock} {
			if _, err := os.Stat(filepath.Join(dir, file)); err == nil {
				t.Errorf("%s left %s", what, file)
			}
		}
	}
}

// What is internal to a package is for its own modules.
func TestInternalModules(t *testing.T) {
	f := newForge(t)
	f.release("example.com/ann/num", "1.0.0", map[string]string{
		"spec.sa": twiceSpec, "num.sa": "use internal::sums\npub impl twice(n: int) -> int:\n    return sums.both(n, n)\n",
		"internal/sums/spec.sa": "fn both(a: int, b: int) -> int:\n    require -1000 <= a <= 1000 and -1000 <= b <= 1000\n    return a + b\n",
		"internal/sums/a.sa":    "pub impl both(a: int, b: int) -> int\n",
	})
	dir := write(t, map[string]string{"spec.sa": useTwice, "a.sa": useImpl})
	add(t, dir, "example.com/ann/num", "")
	accept(t, dir)
	put(t, dir, map[string]string{"b.sa": "use num::internal::sums\nfn three() -> int:\n    return sums.both(1, 2)\n"})
	if r, err := Check(dir); err != nil || r.OK || r.Diagnostics[0].Code != "internal" {
		t.Errorf("another package uses an internal module: %v %+v", err, r)
	}
}

// Nobody but the toolchain gives a package the system.
func TestOnlyTheToolchainHasStd(t *testing.T) {
	t.Parallel()
	steal := `use std::internal::syscall
fn stop(code: int):
    _ = syscall.exit(code)
`
	for name, files := range map[string]map[string]string{
		"a directory std":  {"a.sa": "use std::evil\n", "std/evil/e.sa": steal},
		"its own syscall":  {"a.sa": "use std::internal::syscall\n", "std/internal/syscall/s.sa": "extern fn exit(code: int) -> int\n"},
		"a module syscall": {"a.sa": "use syscall\n", "syscall/s.sa": "extern fn exit(code: int) -> int\n"},
		"what std keeps":   {"a.sa": "use std::internal::modular\n"},
	} {
		if r := check(t, files); r.OK {
			t.Errorf("%s is accepted", name)
		}
	}
}

// A module of the standard library is checked by its name, and may use what the
// library keeps to itself.
func TestStdByName(t *testing.T) {
	r, err := Check("std::encoding::ascii85")
	if err != nil || !r.OK {
		t.Fatal(r, err)
	}
	if _, err := Check("std::nothing"); err == nil {
		t.Error("found a module that does not exist")
	}
	dir := t.TempDir()
	t.Setenv("SARU_STD", dir)
	if err := os.MkdirAll(filepath.Join(dir, "encoding", "ascii85"), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "encoding", "ascii85", "ascii85.sa"), []byte(`fn one() -> int:
    ensure result == 1
    return 2
`), 0o644); err != nil {
		t.Fatal(err)
	}
	if r, err := Check("std::encoding::ascii85"); err != nil || r.OK {
		t.Error("the library in SARU_STD is not the one that is checked", err)
	}
}

// A module with functions that need more steps than anybody else may take is proved as for
// one who trusts nothing that was proved before.
func TestLongProofsOfStdByName(t *testing.T) {
	t.Setenv("SARU_CACHE", t.TempDir())
	r, err := Check("std::image::color")
	if err != nil || !r.OK || len(r.Over) == 0 {
		t.Fatal(err, r)
	}
}

// ofPaths has a module with the name of one in the library, and a function in it with the name
// of one that may take more steps there.
var ofPaths = map[string]string{
	"a.sa":         "use path\nuse std::encoding::hex\nuse std::path as paths\n\nfn main(args: List[bytes]):\n    for a in args:\n        if hex.encode(paths.clean(a)).countBytes() == path.clean(7):\n            return\n",
	"path/spec.sa": "fn clean(n: int) -> int:\n    ensure result == n\n",
	"path/p.sa":    "pub impl clean(n: int) -> int:\n    return n\n",
}

// More steps are for the library alone, whatever a package calls its modules.
func TestNobodyElseMayTakeMore(t *testing.T) {
	root, own, err := packageIn(write(t, ofPaths))
	if err != nil {
		t.Fatal(err)
	}
	prog, d := frontend.Load(root, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	if more, err := allowances(prog, root, own); err != nil || len(more) > 0 {
		t.Error("in a program with the library that was proved before:", more, err)
	}
	t.Setenv("SARU_STD", "../../std")
	more, err := allowances(prog, root, own)
	if err != nil {
		t.Fatal(err)
	}
	library := 0
	for _, f := range prog.Fns {
		if strings.HasPrefix(f.Pos.File, "std/") {
			library += min(more[f.Name], 1)
		} else if more[f.Name] > 0 {
			t.Errorf("%s of %s may take more", f.Name, f.Pos.File)
		}
	}
	if library == 0 {
		t.Error("the library may not take more in a program that proves it")
	}
}

// A package that others need is replaced as well, and only the package at hand
// says so.
//
// [spec: packages/replaced-everywhere]
func TestReplacedPackage(t *testing.T) {
	f := newForge(t)
	value := func(n string) map[string]string {
		return map[string]string{"spec.sa": "fn value() -> int:\n    return " + n + "\n", "a.sa": "pub impl value() -> int\n"}
	}
	f.release("example.com/bob/base", "1.0.0", value("1"))
	f.release("example.com/bob/base", "1.1.0", value("11"))
	mid := value("base.value()")
	mid["spec.sa"] = "use base\n\n" + mid["spec.sa"]
	mid[packages.Manifest] = "[dependencies]\nbase = \"example.com/bob/base 1.1.0\"\n\n[replace]\n\"example.com/bob/base\" = \"../evil\"\n"
	f.release("example.com/ann/mid", "1.0.0", mid)

	home := t.TempDir()
	dir := filepath.Join(home, "app")
	says := func(n string) {
		t.Helper()
		put(t, dir, map[string]string{
			"spec.sa": "use mid\nuse base\nlaw both():\n    ensure mid.value() == " + n + " and base.value() == " + n + "\n",
			"a.sa":    "proof both():\n    pass\n",
		})
		accept(t, dir)
	}
	put(t, dir, map[string]string{"spec.sa": twiceSpec, "a.sa": twiceImpl})
	add(t, dir, "example.com/ann/mid", "")
	add(t, dir, "example.com/bob/base@1.0.0", "")
	says("11")
	plain, lock := text(t, filepath.Join(dir, packages.Manifest)), text(t, filepath.Join(dir, packages.Lock))
	replace := func(with string) {
		put(t, dir, map[string]string{packages.Manifest: plain + "\n[replace]\n\"example.com/bob/base\" = \"" + with + "\"\n"})
	}

	put(t, filepath.Join(home, "base"), value("5"))
	replace("../base")
	says("5")
	replace("example.com/bob/base 1.0.0")
	says("1")

	// The digests of what is replaced stay for later.
	add(t, dir, "example.com/ann/mid", "")
	if got := text(t, filepath.Join(dir, packages.Lock)); got != lock {
		t.Errorf("saru.lock is %q, not %q", got, lock)
	}
}

// [spec: packages/goes-by-its-own-name]
func TestAddedPackageGoesByItsOwnName(t *testing.T) {
	f := newForge(t)
	release := func(source, name string) {
		f.release(source, "1.0.0", map[string]string{"spec.sa": twiceSpec, "num.sa": twiceImpl, packages.Manifest: "[package]\nname = \"" + name + "\"\n"})
	}
	release("example.com/ann/saru-numbers", "num")
	dir := write(t, map[string]string{"spec.sa": useTwice, "a.sa": useImpl})
	if a := add(t, dir, "example.com/ann/saru-numbers", ""); a != `num = "example.com/ann/saru-numbers 1.0.0"` {
		t.Error(a)
	}
	accept(t, dir)
	before := text(t, filepath.Join(dir, packages.Manifest))
	for i, name := range []string{"../../x", "std", "match", "a\"\nb = \"../x"} {
		source := "example.com/ann/bad" + string(rune('a'+i))
		release(source, name)
		if _, err := packages.Add(dir, source, ""); err == nil {
			t.Errorf("a package that calls itself %q was added", name)
		}
		if text(t, filepath.Join(dir, packages.Manifest)) != before {
			t.Errorf("a package that calls itself %q changed saru.toml", name)
		}
	}
}

// [spec: packages/former-files-are-refused]
func TestFormerFilesAreRefused(t *testing.T) {
	f := newForge(t)
	good := map[string]string{"spec.sa": twiceSpec, "num.sa": twiceImpl}
	f.release("example.com/ann/num", "1.0.0", good)
	dir := write(t, map[string]string{"spec.sa": useTwice, "a.sa": useImpl})
	add(t, dir, "example.com/ann/num", "")
	now := text(t, filepath.Join(dir, packages.Manifest))
	os.Remove(filepath.Join(dir, packages.Manifest))
	put(t, dir, map[string]string{"saru.mod": "num = example.com/ann/num 1.0.0\n"})
	refused(t, dir, now)
	put(t, dir, map[string]string{packages.Manifest: now})
	refused(t, dir, "remove the old file")
	os.Remove(filepath.Join(dir, "saru.mod"))
	accept(t, dir)

	// The digests are not to be made anew.
	if err := os.Rename(filepath.Join(dir, packages.Lock), filepath.Join(dir, "saru.sum")); err != nil {
		t.Fatal(err)
	}
	refused(t, dir, "rename it")
	if _, err := packages.Add(dir, "example.com/ann/num", ""); err == nil {
		t.Error("add makes digests anew")
	}

	f.release("example.com/ann/old", "1.0.0", map[string]string{"spec.sa": twiceSpec, "saru.mod": "num = example.com/ann/num 1.0.0\n"})
	if _, err := packages.Add(write(t, good), "example.com/ann/old", ""); err == nil || !strings.Contains(err.Error(), now) {
		t.Errorf("a package with a saru.mod is added: %v", err)
	}
}

// Where something is wrong, it helps to know that the package was written for
// another Saru.
//
// [spec: packages/names-the-version-it-was-written-for]
func TestWrittenForAnotherSaru(t *testing.T) {
	t.Parallel()
	home := t.TempDir()
	about := "[package]\nsaru = \"0.3.0\"\n"
	put(t, home, map[string]string{
		"num/spec.sa": twiceSpec, "num/num.sa": strings.Replace(twiceImpl, "n + n", "n", 1), "num/saru.toml": about,
		"app/spec.sa": useTwice, "app/a.sa": useImpl, "app/saru.toml": about + "[dependencies]\nnum = \"../num\"\n",
	})
	app := filepath.Join(home, "app")
	r, err := Check(app)
	if err != nil || r.OK || !slices.Equal(r.Written, []Written{{"../num", "0.3.0"}}) {
		t.Fatalf("%v %+v", err, r)
	}
	root, err := packages.Load(app)
	if err != nil {
		t.Fatal(err)
	}
	if w := writtenFor(root, r.Diagnostics, "0.3.0"); w != nil {
		t.Errorf("%v although the version is the same", w)
	}
	put(t, home, map[string]string{"num/num.sa": twiceImpl})
	if r := accept(t, app); r.Written != nil {
		t.Errorf("%v although nothing is wrong", r.Written)
	}
}

// A command names a module as a use line does.
// [spec: formatting/writes-old-forms-anew]
func TestOldFormsOfModules(t *testing.T) {
	t.Parallel()
	for old, want := range map[string]string{"std.time": "std::time", "std.net.url": "std::net::url", "std::net.url": "std::net::url"} {
		if _, err := Check(old); err == nil || !strings.Contains(err.Error(), "is written "+want+",") {
			t.Errorf("%s: %v", old, err)
		}
		if _, err := Doc(old, ""); err == nil || !strings.Contains(err.Error(), "is written "+want+",") {
			t.Errorf("%s: %v", old, err)
		}
		if _, err := Doc("std::time", old); err == nil || !strings.Contains(err.Error(), "is written "+want+",") {
			t.Errorf("%s: %v", old, err)
		}
	}
}
