package toolchain

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/native"
)

// began builds the program in a directory and runs it there.
func began(t *testing.T, dir string, args ...string) (string, int) {
	t.Helper()
	e, ok, err := Program(dir)
	if err != nil || !ok {
		t.Fatalf("%s is no program: %v", dir, err)
	}
	exe := filepath.Join(t.TempDir(), e.Name)
	r, err := Build(dir, e.Function, exe, native.Options{CheckMemory: true, Target: tested(t)})
	if err != nil {
		t.Fatal(err)
	}
	if !r.OK {
		t.Fatal(r.Diagnostics)
	}
	return runIn(t, dir, exe, "", args...)
}

func TestMainBegins(t *testing.T) {
	t.Parallel()
	const cat = `use std::errors
use std::fs
use std::os

fn main(args: List[bytes]) -> Result[Void, errors.Problem]:
    for i in range(len(args)):
        data = try fs.read(args[i])
        try os.stdout().write(data)
    return Ok
`
	const count = `fn main(args: List[bytes]) -> int:
    return len(args) if len(args) < 3 else 256
`
	const greet = `use entry
use std::os

fn main(args: List[bytes]):
    _ = os.stdout().write(entry.greeting())
`
	for _, c := range []struct {
		name  string
		files map[string]string
		args  string
		out   string
		code  int
	}{
		{"a result", map[string]string{"main.sa": cat, "a": "one ", "b": "two"}, "a b", "one two", 0},
		{"a failure", map[string]string{"main.sa": cat}, "a", "not found\n", 1},
		{"no arguments", map[string]string{"main.sa": count}, "", "", 0},
		{"a code", map[string]string{"main.sa": count}, "x y", "", 2},
		{"no such code", map[string]string{"main.sa": count}, "x y z", "", 255},
		{"nothing", map[string]string{"main.sa": greet, "entry/spec.sa": "fn greeting() -> bytes:\n    return \"hello\"\n", "entry/entry.sa": "pub impl greeting() -> bytes\n"}, "", "hello", 0},
	} {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			if out, code := began(t, write(t, c.files), strings.Fields(c.args)...); out != c.out || code != c.code {
				t.Errorf("ended with %d and printed %q, want %d and %q", code, out, c.code, c.out)
			}
		})
	}
}

// Several programs share a package that is next to them.
func TestMainUsesAPackageNextToIt(t *testing.T) {
	t.Parallel()
	dir := write(t, map[string]string{
		"stock/spec.sa":    "fn left(had: int, sold: int) -> int:\n    require 0 <= sold <= had <= 100\n    return had - sold\n",
		"stock/stock.sa":   "pub impl left(had: int, sold: int) -> int\n",
		"server/saru.toml": "[dependencies]\nstock = \"../stock\"\n",
		"server/main.sa":   "use stock\n\nfn main(args: List[bytes]) -> int:\n    return stock.left(10, 3)\n",
		"admin/saru.toml":  "[dependencies]\nstock = \"../stock\"\n",
		"admin/main.sa":    "use stock\n\nfn main(args: List[bytes]) -> int:\n    return stock.left(10, len(args))\n",
	})
	if _, code := began(t, filepath.Join(dir, "server")); code != 7 {
		t.Error("ended with", code)
	}
	// main has to keep to what stock requires, like all other code.
	r, err := Check(filepath.Join(dir, "admin"))
	if err != nil || r.OK {
		t.Error("nothing says that so many are there", err)
	}
	if _, ok, err := Program(filepath.Join(dir, "stock")); ok || err != nil {
		t.Error("a directory without main.sa is a program", err)
	}
}

func TestMainIsRefused(t *testing.T) {
	t.Parallel()
	const good = "fn main(args: List[bytes]):\n    pass\n"
	for _, c := range []struct {
		name, want string
		files      map[string]string
	}{
		{"in the spec", "no promise", map[string]string{"main.sa": good, "spec.sa": "fn main(args: List[bytes]) -> int:\n    return 0\n"}},
		{"in another file", "has the function that the program begins with", map[string]string{"main.sa": "const a = 1\n", "other.sa": good}},
		{"without arguments", "takes the arguments", map[string]string{"main.sa": "fn main():\n    pass\n"}},
		{"with numbers", "takes the arguments", map[string]string{"main.sa": "fn main(args: List[int]):\n    pass\n"}},
		{"with a truth", "expected Result[Void, errors.Problem]", map[string]string{"main.sa": "fn main(args: List[bytes]) -> bool:\n    return true\n"}},
		{"out of range", "cannot prove that the index is in range", map[string]string{"main.sa": "fn main(args: List[bytes]) -> int:\n    return 0 if len(args[0]) == 0 else 1\n"}},
	} {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			r := check(t, c.files)
			if len(r.Diagnostics) == 0 || !strings.Contains(r.Diagnostics[0].Message, c.want) {
				t.Errorf("%v, not %q", r.Diagnostics, c.want)
			}
		})
	}
}

func TestFetch(t *testing.T) {
	t.Parallel()
	dir := "../../examples/fetch"
	port := serveOnce(t, []byte("HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\nhello"))
	exe := tool(t, dir)
	if out, code := runIn(t, t.TempDir(), exe, "", "http://127.0.0.1:"+port+"/"); out != "hello" || code != 0 {
		t.Errorf("ended with %d and printed %q", code, out)
	}
	gone := serveOnce(t, []byte("HTTP/1.1 404 Not Found\r\nContent-Length: 5\r\n\r\nhello"))
	if out, code := runIn(t, t.TempDir(), exe, "", "http://127.0.0.1:"+gone+"/"); out != "the status is 404\n" || code != 1 {
		t.Errorf("ended with %d and printed %q", code, out)
	}
	cut := serveOnce(t, []byte("HTTP/1.1 200 OK\r\nContent-Length: 6\r\n\r\nhello"))
	if out, code := runIn(t, t.TempDir(), exe, "", "http://127.0.0.1:"+cut+"/"); out == "hello" || code != 1 {
		t.Errorf("ended with %d and printed %q", code, out)
	}
}

// The command takes a function only where there is no main.
func TestCommandBegins(t *testing.T) {
	t.Parallel()
	saru := filepath.Join(t.TempDir(), "saru")
	if out, err := exec.Command("go", "build", "-o", saru, "../../cmd/saru").CombinedOutput(); err != nil {
		t.Fatalf("%v: %s", err, out)
	}
	dir := write(t, map[string]string{
		"seven/main.sa": "fn main(args: List[bytes]) -> int:\n    return 7 if len(args) == 1 else 8\n",
		"lib/spec.sa":   "fn twice(n: int) -> int:\n    require 0 <= n <= 100\n    return 2 * n\n",
	})
	for _, c := range []struct {
		args, want string
		code       int
	}{
		{"run seven twice", "", 7},
		{"run lib twice 4", "8\n", 0},
		{"run lib", "name a function", 2},
		{"build seven twice", "build takes no function", 2},
		{"build -o seven.out seven", "0 failed", 0},
	} {
		cmd := exec.Command(saru, strings.Fields(c.args)...)
		cmd.Dir = dir
		out, _ := cmd.CombinedOutput()
		if code := cmd.ProcessState.ExitCode(); code != c.code || !strings.Contains(string(out), c.want) {
			t.Errorf("saru %s ended with %d and printed %q", c.args, code, out)
		}
	}
	if _, err := os.Stat(filepath.Join(dir, "seven.out")); err != nil {
		t.Error(err)
	}
}
