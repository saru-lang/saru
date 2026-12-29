package toolchain

import (
	"bytes"
	"net"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/style"
)

func examples(t *testing.T) []string {
	t.Helper()
	dirs, err := filepath.Glob("../../examples/*")
	if err != nil || len(dirs) < 8 {
		t.Fatalf("found %d examples: %v", len(dirs), err)
	}
	return slices.DeleteFunc(dirs, func(dir string) bool { return filepath.Ext(dir) == ".md" })
}

// measured gives all packages of the benchmark: its programs, the everyday ones, and those that
// measure the library, the net and coroutines.
func measured(t *testing.T) []string {
	t.Helper()
	dirs, err := filepath.Glob("../../bench/programs/*/saru")
	if err != nil || len(dirs) < 8 {
		t.Fatalf("found %d programs: %v", len(dirs), err)
	}
	others, err := filepath.Glob("../../bench/*/saru")
	if err != nil || len(others) < 3 {
		t.Fatalf("found %d other packages: %v", len(others), err)
	}
	everyday, err := filepath.Glob("../../bench/everyday/*/saru")
	if err != nil || len(everyday) < 8 {
		t.Fatalf("found %d everyday programs: %v", len(everyday), err)
	}
	return slices.Concat(dirs, others, everyday)
}

func TestExamplesAreProved(t *testing.T) {
	t.Parallel()
	shown := examples(t)
	for _, p := range changedOf(slices.Concat(shown, measured(t)), os.Getenv("CHANGED")) {
		t.Run(strings.TrimPrefix(p, "../../"), func(t *testing.T) {
			t.Parallel()
			r, err := Check(p)
			if err != nil {
				t.Fatal(err)
			}
			isProved(t, r)
			for _, h := range r.Style {
				if slices.Contains(shown, p) && !givenByHTTP(h) {
					t.Errorf("%s:%d: %s", h.Pos.File, h.Pos.Line, h.Text)
				}
			}
		})
	}
}

func isProved(t *testing.T, r *Result) {
	t.Helper()
	for _, d := range r.Diagnostics {
		t.Errorf("%s\n goal %s\n facts %s", d, d.Goal, strings.Join(d.Facts, "\n  "))
	}
}

func TestSamplesAreProved(t *testing.T) {
	t.Parallel()
	for _, p := range []string{"testdata/basics", "testdata/search", "testdata/shapes", "testdata/order", "testdata/coroutines"} {
		t.Run(filepath.Base(p), func(t *testing.T) {
			t.Parallel()
			r, err := Check(p)
			if err != nil {
				t.Fatal(err)
			}
			isProved(t, r)
		})
	}
}

// givenByHTTP says that a hint is about r and a, as the interfaces of std::net::http call
// the request and the answer. A type that implements them has to use the same names.
func givenByHTTP(h style.Hint) bool {
	return h.Rule == style.Letter && (strings.HasPrefix(h.Text, "the name r in ") || strings.HasPrefix(h.Text, "the names r and a in isRight"))
}

// The first comment of an example has the commands that run it, each behind "$ ", and what
// they print below. Here they are run in their order in one directory. One that ends with
// "&" is a server, which runs until all others are done. A command without "$ " needs a
// window or another machine, and is not run.
func TestExamplesRunAsTheySay(t *testing.T) {
	t.Parallel()
	some := changedOf(examples(t), os.Getenv("CHANGED"))
	if len(some) == 0 {
		return
	}
	bin := t.TempDir()
	if out, err := exec.Command("go", "build", "-o", filepath.Join(bin, "saru"), "../../cmd/saru").CombinedOutput(); err != nil {
		t.Fatalf("%v: %s", err, out)
	}
	all, err := filepath.Abs("../../examples")
	if err != nil {
		t.Fatal(err)
	}
	for _, example := range some {
		steps := stepsOf(t, example)
		if len(steps) == 0 {
			continue
		}
		t.Run(filepath.Base(example), func(t *testing.T) {
			t.Parallel()
			dir := t.TempDir()
			if err := os.Symlink(all, filepath.Join(dir, "examples")); err != nil {
				t.Fatal(err)
			}
			port := freePort(t)
			for _, s := range steps {
				line, server := strings.CutSuffix(strings.ReplaceAll(s.command, ":8080", ":"+port), " &")
				if server {
					line = "exec " + line
				}
				c := exec.Command("sh", "-c", line)
				var out, said bytes.Buffer
				c.Dir, c.Stdout, c.Stderr = dir, &out, &said
				c.Env = append(os.Environ(), "PATH="+bin+":"+os.Getenv("PATH"))
				if err := c.Start(); err != nil {
					t.Fatal(err)
				}
				if server {
					t.Cleanup(func() { c.Process.Kill(); c.Wait() })
					listens(t, "127.0.0.1:"+port)
					continue
				}
				if err := c.Wait(); err != nil || strings.TrimSpace(out.String()) != strings.TrimSpace(s.prints) {
					t.Errorf("%s\nprints\n%s\nand not\n%s\n%v: %s", s.command, &out, s.prints, err, &said)
				}
			}
		})
	}
}

// listens waits until a server takes connections. It may have to be proved first.
func listens(t *testing.T, address string) {
	t.Helper()
	for end := time.Now().Add(3 * time.Minute); ; time.Sleep(50 * time.Millisecond) {
		if c, err := net.Dial("tcp", address); err == nil {
			c.Close()
			return
		} else if time.Now().After(end) {
			t.Fatal(err)
		}
	}
}

type step struct{ command, prints string }

// stepsOf reads the first comment of main.sa or spec.sa.
func stepsOf(t *testing.T, example string) (steps []step) {
	t.Helper()
	const indent = "#     "
	for _, name := range []string{"main.sa", "spec.sa"} {
		text, err := os.ReadFile(filepath.Join(example, name))
		if err != nil {
			continue
		}
		for line := range strings.Lines(string(text)) {
			if !strings.HasPrefix(line, "#") {
				break
			}
			said, ok := strings.CutPrefix(line, indent)
			if command, is := strings.CutPrefix(said, "$ "); ok && is {
				steps = append(steps, step{command: strings.TrimSpace(command)})
			} else if ok && len(steps) > 0 {
				steps[len(steps)-1].prints += said
			}
		}
	}
	return steps
}

// The examples pass the tests that they show.
func TestExamplesPassTheirTests(t *testing.T) {
	t.Parallel()
	var dirs []string
	for _, dir := range examples(t) {
		if _, err := os.Stat(filepath.Join(dir, frontend.TestsDir)); err == nil {
			dirs = append(dirs, dir)
		}
	}
	if len(dirs) == 0 {
		t.Fatal("no example has tests")
	}
	for _, dir := range changedOf(dirs, os.Getenv("CHANGED")) {
		t.Run(strings.TrimPrefix(dir, "../../"), func(t *testing.T) {
			t.Parallel()
			r, err := Test(dir, TestOptions{})
			if err != nil {
				t.Fatal(err)
			}
			if r.Refused != nil {
				t.Fatal(r.Refused.Diagnostics)
			}
			for _, o := range r.Tests {
				if o.Outcome != Passed {
					t.Errorf("%s: %s %v %s", o.Name, o.Outcome, o.Failures, o.Lacks)
				}
			}
		})
	}
}
