package toolchain

import (
	"archive/tar"
	"bytes"
	"io"
	"path/filepath"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/native"
)

const (
	shown = `fn logo() -> int:
    ensure result == 5

fn byte(i: int) -> int:
    require 0 <= i < 5
    ensure 0 <= result < 256

fn pack() -> Bytes:
    ensure len(result) > 0
`
	shownImpl = `impl logo() -> int:
    return len(embed("logo.txt"))

impl byte(i: int) -> int:
    logo = embed("logo.txt")
    return logo[i]

impl pack() -> Bytes:
    return embed("assets/").clone()
`
)

func TestEmbed(t *testing.T) {
	t.Parallel()
	dir := t.TempDir()
	put(t, dir, map[string]string{
		"spec.sa": shown, "a.sa": shownImpl, "logo.txt": "a\x00\xff\"\n",
		"assets/b/two": "zwei", "assets/one": "eins", "assets/.hidden": "no", "assets/.git/x": "no",
	})
	accept(t, dir)
	file := filepath.Join(t.TempDir(), "pack")
	run := func(name string, args ...string) string {
		t.Helper()
		if r, err := Build(dir, name, file, native.Options{Target: Host()}); err != nil {
			t.Fatal(err)
		} else if len(r.Diagnostics) > 0 {
			t.Fatal(r.Diagnostics)
		}
		out, err := output(t, file, args...)
		if err != nil {
			t.Fatal(err)
		}
		return out
	}
	if got := run("byte", "2"); strings.TrimSpace(got) != "255" {
		t.Errorf("byte 2 of the file is %q", got)
	}
	in := tar.NewReader(strings.NewReader(run("pack")))
	var got []string
	for {
		h, err := in.Next()
		if err == io.EOF {
			break
		}
		if err != nil {
			t.Fatal(err)
		}
		var b bytes.Buffer
		io.Copy(&b, in)
		got = append(got, h.Name+"="+b.String())
	}
	if s := strings.Join(got, " "); s != "b/two=zwei one=eins" {
		t.Errorf("the archive has %s", s)
	}
}

func TestEmbedIsRefused(t *testing.T) {
	t.Parallel()
	for _, c := range []struct{ spec, code, want string }{
		{shown, strings.Replace(shownImpl, "logo.txt", "none.txt", 1), "there is no none.txt in the package"},
		{shown, strings.Replace(shownImpl, "logo.txt", "../logo.txt", 1), "there is no ../logo.txt in the package"},
		{shown, strings.Replace(shownImpl, "assets/", "none/", 1), "there is no none/ in the package"},
		{shown, strings.Replace(shownImpl, `"logo.txt"`, "1", 1), "embed takes the path of a file"},
		{strings.Replace(shown, "result == 5", `result == len(embed("logo.txt"))`, 1), shownImpl, "says what is true"},
	} {
		home := t.TempDir()
		put(t, home, map[string]string{"logo.txt": "above", "p/spec.sa": c.spec, "p/a.sa": c.code, "p/logo.txt": "12345", "p/assets/x": ""})
		r, err := Check(filepath.Join(home, "p"))
		if err != nil {
			t.Fatal(err)
		}
		if len(r.Diagnostics) != 1 || !strings.Contains(r.Diagnostics[0].Message, c.want) {
			t.Errorf("%v, not %q", r.Diagnostics, c.want)
		}
	}
}

// The files belong to a package: they come with it, and its digest is of them too.
func TestPackageEmbeds(t *testing.T) {
	f := newForge(t)
	files := map[string]string{
		"spec.sa": "fn first() -> int:\n    ensure 0 <= result < 256\n",
		"a.sa":    "pub impl first() -> int:\n    return embed(\"data/a\")[0]\n", "data/a": "x", "data/b": "y",
	}
	f.release("example.com/num", "1.0.0", files)
	dir := t.TempDir()
	put(t, dir, map[string]string{
		"spec.sa": "fn four(n: int) -> int:\n    ensure 0 <= result < 256\n", "a.sa": "use num\nimpl four(n: int) -> int:\n    return num.first()\n",
	})
	add(t, dir, "example.com/num@1.0.0", "")
	accept(t, dir)
	sums := text(t, filepath.Join(dir, "saru.lock"))
	files["data/a"] = "z"
	f.release("example.com/num", "1.0.1", files)
	add(t, dir, "example.com/num@1.0.1", "")
	accept(t, dir)
	first := func(s string) string { return s[strings.Index(s, "sha256:"):] }
	if first(sums) == first(text(t, filepath.Join(dir, "saru.lock"))) {
		t.Error("another file, and the same digest")
	}
}
