package toolchain

import (
	"path/filepath"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/packages"
)

// files gives what saru.toml and saru.lock hold.
func files(t *testing.T, dir string) string {
	t.Helper()
	return text(t, filepath.Join(dir, packages.Manifest)) + "---\n" + text(t, filepath.Join(dir, packages.Lock))
}

// works makes a change that is to work, and gives what it says.
func works(t *testing.T, p *packages.Plan, err error) string {
	t.Helper()
	if err != nil {
		t.Fatal(err)
	}
	r, broken, err := Change(p)
	if err != nil || !r.OK {
		t.Fatal(err, broken, r)
	}
	return p.String()
}

// fails makes a change that does not work, and gives why.
func fails(t *testing.T, dir string, p *packages.Plan, err error) string {
	t.Helper()
	if err != nil {
		t.Fatal(err)
	}
	before := files(t, dir)
	r, broken, err := Change(p)
	if err != nil || r.OK {
		t.Fatal(err, "the change is made")
	}
	if after := files(t, dir); after != before {
		t.Errorf("the files were\n%s\nand are\n%s", before, after)
	}
	return strings.Join(broken, "\n")
}

func same(t *testing.T, got, want string) {
	t.Helper()
	if got != want {
		t.Errorf("got\n%s\nnot\n%s", got, want)
	}
}

// needy gives a package that calls fn of base.
func needy(name, fn, version string) map[string]string {
	return map[string]string{
		"spec.sa":         "fn " + name + "() -> int:\n    return 7\n",
		"a.sa":            "use base\n\npub impl " + name + "() -> int:\n    return base." + fn + "()\n",
		packages.Manifest: "[dependencies]\nbase = \"example.com/bob/base " + version + "\"\n",
	}
}

func basis(names ...string) map[string]string {
	out := map[string]string{"spec.sa": "", "a.sa": ""}
	for _, n := range names {
		out["spec.sa"] += "fn " + n + "() -> int:\n    return 7\n\n"
		out["a.sa"] += "pub impl " + n + "() -> int\n\n"
	}
	return out
}

const useMid = "use mid\n\npub impl seven() -> int:\n    return mid.seven()\n"

// [spec: packages/upgrade-that-breaks-changes-nothing]
// [spec: packages/upgrade-of-what-others-need]
// [spec: packages/older-version-stays]
func TestUpdate(t *testing.T) {
	f := newForge(t)
	f.release("example.com/bob/base", "1.0.0", basis("seven", "gone"))
	f.release("example.com/ann/mid", "1.0.0", needy("seven", "gone", "1.0.0"))
	dir := write(t, map[string]string{"spec.sa": "fn seven() -> int:\n    return 7\n", "a.sa": useMid})
	p, err := packages.Add(dir, "example.com/ann/mid", "")
	same(t, works(t, p, err), `mid = "example.com/ann/mid 1.0.0"`)
	p, err = packages.Update(dir, "")
	same(t, works(t, p, err), "the packages in [dependencies] have their newest versions")

	// The package that others need loses what one of them calls.
	f.release("example.com/bob/base", "1.1.0", basis("seven"))
	p, err = packages.Update(dir, "example.com/bob/base")
	same(t, fails(t, dir, p, err), "example.com/ann/mid 1.0.0 does not work with example.com/bob/base 1.1.0")
	p, err = packages.Add(dir, "example.com/bob/base@1.1.0", "")
	same(t, fails(t, dir, p, err), "example.com/ann/mid 1.0.0 does not work with example.com/bob/base 1.1.0")

	// It comes back, and a version that is not compatible does not count.
	f.release("example.com/bob/base", "1.2.0", basis("seven", "gone", "more"))
	f.release("example.com/bob/base", "2.0.0", basis("seven"))
	p, err = packages.Update(dir, "example.com/bob/base")
	same(t, works(t, p, err), "base = \"example.com/bob/base 1.2.0\"\nexample.com/bob/base 1.0.0 -> 1.2.0, with other specs: spec.sa")
	if r := accept(t, dir); len(r.Idle) > 0 {
		t.Errorf("%v is needed by another package", r.Idle)
	}
	tree, err := packages.Deps(dir, "")
	if err != nil {
		t.Fatal(err)
	}
	same(t, tree, `mid = "example.com/ann/mid 1.0.0"
  base = "example.com/bob/base 1.0.0", gets 1.2.0
base = "example.com/bob/base 1.2.0"
`)

	// Two versions that are not compatible. The other package goes back to what
	// it asked for.
	p, err = packages.Update(dir, "base")
	same(t, works(t, p, err), `base = "example.com/bob/base 2.0.0"
example.com/bob/base 1.2.0 -> 1.0.0, with other specs: spec.sa
example.com/bob/base 1.2.0 -> 2.0.0, with other specs: spec.sa
example.com/bob/base 1.0.0 stays in use beside 2.0.0, for example.com/ann/mid 1.0.0`)
	if r := accept(t, dir); strings.Join(r.Idle, " ") != "base" {
		t.Errorf("%v is unused, not base", r.Idle)
	}
	who, err := packages.Deps(dir, "base")
	if err != nil {
		t.Fatal(err)
	}
	same(t, who, `example.com/bob/base 1.0.0
  example.com/ann/mid 1.0.0 asks for 1.0.0
example.com/bob/base 2.0.0
  this package asks for 2.0.0
`)

	// One package takes another along, and all get newer at once.
	f.release("example.com/ann/mid", "1.1.0", needy("seven", "seven", "2.0.0"))
	p, err = packages.Update(dir, "")
	same(t, works(t, p, err), "mid = \"example.com/ann/mid 1.1.0\"\nexample.com/ann/mid 1.0.0 -> 1.1.0, with the same specs")
	for what, want := range map[string]string{
		"mid@1.0.0": "is newer than 1.0.0", "example.com/ann/none": "no package needs", "mid@1": "is no version", "none": "no package needs",
	} {
		if _, err := packages.Update(dir, what); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("update %s: %v", what, err)
		}
	}
	if lock := text(t, filepath.Join(dir, packages.Lock)); strings.Count(lock, "\n") != 2 {
		t.Errorf("saru.lock has lines for what nothing needs:\n%s", lock)
	}
}

// What was wrong before is not the fault of a new version.
func TestUpdateOfWhatFailsAnyway(t *testing.T) {
	f := newForge(t)
	f.release("example.com/ann/mid", "1.0.0", basis("seven"))
	f.release("example.com/ann/mid", "1.1.0", basis("seven", "more"))
	dir := write(t, map[string]string{"spec.sa": "fn seven() -> int:\n    return 8\n", "a.sa": useMid})
	add(t, dir, "example.com/ann/mid@1.0.0", "")
	p, err := packages.Update(dir, "")
	same(t, fails(t, dir, p, err), "this package does not work with example.com/ann/mid 1.1.0\nthe check fails with the versions before as well")

	// Wrong code in the package itself.
	wrong := basis("seven")
	wrong["a.sa"] = "pub impl seven() -> int:\n    return 8\n"
	f.release("example.com/ann/mid", "1.2.0", wrong)
	put(t, dir, map[string]string{"spec.sa": "fn seven() -> int:\n    return 7\n"})
	p, err = packages.Update(dir, "")
	same(t, fails(t, dir, p, err), "example.com/ann/mid 1.2.0 does not pass the check by itself")

	// Somebody else writes while the check runs.
	if p, err = packages.Update(dir, "mid@1.1.0"); err != nil {
		t.Fatal(err)
	}
	now := text(t, filepath.Join(dir, packages.Manifest)) + "# mine\n"
	put(t, dir, map[string]string{packages.Manifest: now})
	if _, _, err := Change(p); err == nil || !strings.Contains(err.Error(), "in the meantime") {
		t.Errorf("a change of somebody else is overwritten: %v", err)
	}
	same(t, text(t, filepath.Join(dir, packages.Manifest)), now)

	// A version that moved does not get another digest.
	f.release("example.com/ann/mid", "1.0.0", basis("seven", "moved"))
	t.Setenv("SARU_PACKAGES", t.TempDir())
	before := files(t, dir)
	if _, err := packages.Add(dir, "example.com/ann/mid@1.0.0", ""); err == nil || !strings.Contains(err.Error(), "is not what saru.lock promises") {
		t.Errorf("another digest: %v", err)
	}
	same(t, files(t, dir), before)
}

// [spec: packages/removed-with-its-digests]
func TestRemove(t *testing.T) {
	f := newForge(t)
	f.release("example.com/bob/base", "1.0.0", basis("seven", "gone"))
	f.release("example.com/ann/mid", "1.0.0", needy("seven", "gone", "1.0.0"))
	dir := write(t, map[string]string{"spec.sa": "fn seven() -> int:\n    return 7\n", "a.sa": "pub impl seven() -> int\n"})
	put(t, dir, map[string]string{packages.Manifest: "[dependencies]\n# as it is\nmine = \"../mine\"\n"})
	put(t, filepath.Join(dir, "../mine"), basis("seven"))
	before := files(t, dir)
	add(t, dir, "example.com/ann/mid", "")
	for _, what := range []string{"mid", "example.com/ann/mid"} {
		p, err := packages.Remove(dir, what)
		if err != nil {
			t.Fatal(err)
		}
		if err := p.Write(); err != nil {
			t.Fatal(err)
		}
		same(t, files(t, dir), before)
		add(t, dir, "example.com/ann/mid", "")
	}
	if r := accept(t, dir); strings.Join(r.Idle, " ") != "mine mid" {
		t.Errorf("%v is unused, not mine and mid", r.Idle)
	}
	if _, err := packages.Remove(dir, "base"); err == nil {
		t.Error("removed what is not listed")
	}

	// What cannot be had any more can still be removed.
	put(t, dir, map[string]string{packages.Manifest: "[dependencies]\nmid = \"example.com/ann/nowhere 1.0.0\"\n", "a.sa": useMid})
	p, err := packages.Remove(dir, "mid")
	if err != nil {
		t.Fatal(err)
	}
	same(t, p.String(), "removed mid = \"example.com/ann/nowhere 1.0.0\"\nthe code still uses mid")
}
