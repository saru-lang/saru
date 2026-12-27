// Package programs holds the programs of the web site to what its pages say of them.
//
// Each directory here is a page. Its directory program has a program that is right,
// and each other one what to put in place of its files to get a program with a
// mistake. Beside these files lies what saru says: check.txt has the messages of a
// program that is refused, and output.txt what one writes that is accepted. The pages
// show both. This writes them anew:
//
//	go test ./site/programs -update
package programs

import (
	"bytes"
	"errors"
	"flag"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

var update = flag.Bool("update", false, "write what saru says into the files that the pages show")

const right = "program"

func TestPrograms(t *testing.T) {
	t.Parallel()
	saru := filepath.Join(t.TempDir(), "saru")
	if out, err := exec.Command("go", "build", "-o", saru, "../../cmd/saru").CombinedOutput(); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
	dirs, err := filepath.Glob("*/*")
	if err != nil {
		t.Fatal(err)
	}
	t.Run("all", func(t *testing.T) {
		for _, dir := range dirs {
			// Those that begin with _ are in other languages.
			if info, err := os.Stat(dir); err != nil || !info.IsDir() || filepath.Base(dir)[0] == '_' {
				continue
			}
			t.Run(dir, func(t *testing.T) {
				t.Parallel()
				hold(t, saru, dir)
			})
		}
	})
}

// hold compares what saru says of a program with the files beside it.
func hold(t *testing.T, saru, dir string) {
	at := t.TempDir()
	overlay(t, at, filepath.Join(filepath.Dir(dir), right))
	overlay(t, at, dir)
	check, err := run(at, saru, "check", ".")
	accepted := err == nil
	if refused := new(exec.ExitError); err != nil && (!errors.As(err, &refused) || refused.ExitCode() != 1) {
		t.Fatalf("check: %v\n%s", err, check)
	}
	if !accepted && filepath.Base(dir) == right {
		t.Errorf("the program is refused:\n%s", check)
	}
	said := map[string]string{"check.txt": "", "output.txt": ""}
	if accepted {
		if said["output.txt"], err = run(at, saru, "run", "."); err != nil {
			t.Fatalf("run: %v\n%s", err, said["output.txt"])
		}
	} else {
		// How many claims were proved changes with the library, and tells a reader nothing.
		messages, _, ok := cutLine(check, regexp.MustCompile(`(?m)^\d+ proved, .*\n`))
		if !ok {
			t.Fatalf("check gave no sum:\n%s", check)
		}
		said["check.txt"] = messages
	}
	for name, got := range said {
		file := filepath.Join(dir, name)
		if *update {
			if got == "" {
				err = os.Remove(file)
			} else {
				err = os.WriteFile(file, []byte(got), 0o644)
			}
			if err != nil && !errors.Is(err, fs.ErrNotExist) {
				t.Fatal(err)
			}
			continue
		}
		want, err := os.ReadFile(file)
		if err != nil && !errors.Is(err, fs.ErrNotExist) {
			t.Fatal(err)
		}
		if same(got) != same(string(want)) {
			t.Errorf("%s says\n%s\nand saru says\n%s\nIf the page is still true with that, run go test ./site/programs -update", file, want, got)
		}
	}
}

var large = regexp.MustCompile(`\d{7,}`)

// same gives a text without its large numbers. Those of a counterexample are found by
// chance and are others after most changes of the compiler or the library.
func same(s string) string { return large.ReplaceAllString(s, "N") }

// overlay puts the files of a program into a directory, over those that are there.
func overlay(t *testing.T, to, from string) {
	files, err := filepath.Glob(filepath.Join(from, "*.sa"))
	if err != nil || len(files) == 0 {
		t.Fatalf("%s has no program: %v", from, err)
	}
	for _, f := range files {
		b, err := os.ReadFile(f)
		if err == nil {
			err = os.WriteFile(filepath.Join(to, filepath.Base(f)), b, 0o644)
		}
		if err != nil {
			t.Fatal(err)
		}
	}
}

func run(dir, name string, args ...string) (string, error) {
	c := exec.Command(name, args...)
	c.Dir = dir
	var out bytes.Buffer
	c.Stdout, c.Stderr = &out, &out
	err := c.Run()
	return strings.ReplaceAll(out.String(), dir, "."), err
}

// cutLine cuts a text around the first line that fits.
func cutLine(s string, line *regexp.Regexp) (before, after string, ok bool) {
	at := line.FindStringIndex(s)
	if at == nil {
		return s, "", false
	}
	return s[:at[0]], s[at[1]:], true
}
