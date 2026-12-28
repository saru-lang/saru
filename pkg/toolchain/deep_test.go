package toolchain

import (
	"bytes"
	"errors"
	"os/exec"
	"path/filepath"
	"runtime"
	"testing"

	"github.com/saru-lang/saru/pkg/native"
)

const deepFunction = `
fn depth(n: int) -> int:
    require 0 <= n
    ensure result == n
    decreases n
    if n <= 0:
        return 0
    return 1 + depth(n - 1)

fn numberIn(args: List[bytes]) -> int:
    ensure 0 <= result <= 1_000_000_000
    n = int.parse(args[0] if len(args) > 0 else "")
    return n.value if n is Ok and 0 <= n.value <= 1_000_000_000 else 0
`

// The stack of main is large whatever the system gives, and a program that uses it up says so
// and in which function.
func TestDeepRecursion(t *testing.T) {
	t.Parallel()
	const without = "the stack ran out in depth\n"
	const small = "ulimit -s 1024; "
	type run struct {
		ahead, n string
		code     int
		out, err string
	}
	runs := []run{
		{"", "1000000", 0, "1000000\n", ""},
		{small, "1000000", 0, "1000000\n", ""},
		{"", "1000000000", native.ExitNoStack, "", without},
		{small, "1000000000", native.ExitNoStack, "", without},
	}
	refused := []run{
		{"ulimit -v 400000; ", "1000000", 0, "1000000\n", ""},
		{"ulimit -v 400000; ", "1000000000", native.ExitNoStack, "", "the stack of 256 MB ran out in depth\n"},
		{"ulimit -v 2000; ", "1", native.ExitNoMemory, "", "the memory ran out\n"},
	}
	for name, c := range map[string]struct {
		main string
		runs []run
	}{
		"alone": {"    _ = os.stdout().write(f\"{depth(n)}\\n\")\n", append(runs, refused...)},
		"with coroutines": {
			"    beside = spawn depth(min(n, 1000))\n    text: bytes = f\"{depth(n)}\\n\"\n    _ = beside.wait()\n    _ = os.stdout().write(text)\n",
			runs,
		},
		"in a coroutine": {
			"    beside = spawn depth(n)\n    _ = os.stdout().write(f\"{beside.wait()}\\n\")\n",
			[]run{{"", "1000", 0, "1000\n", ""}, {"", "1000000000", native.ExitNoStack, "", "the stack ran out in depth\n"}},
		},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			exe := filepath.Join(t.TempDir(), "deep")
			r, err := Build(write(t, map[string]string{"main.sa": "use std::os\n\nfn main(args: List[bytes]):\n    n = numberIn(args)\n" + c.main + deepFunction}), "main", exe, native.Options{Target: tested(t)})
			if err != nil || !r.OK {
				t.Fatal(err, r)
			}
			for _, w := range c.runs {
				if runtime.GOOS != "linux" && len(w.ahead) > 0 && w.ahead != small {
					continue // macOS does not limit addresses
				}
				var out, said bytes.Buffer
				cmd := exec.Command("sh", "-c", w.ahead+`exec "$0" "$1"`, exe, w.n)
				cmd.Stdout, cmd.Stderr = &out, &said
				var ended *exec.ExitError
				if err := cmd.Run(); err != nil && !errors.As(err, &ended) {
					t.Fatal(err)
				}
				if code := cmd.ProcessState.ExitCode(); code != w.code || out.String() != w.out || said.String() != w.err {
					t.Errorf("%s%s ends with %d, writes %q and says %q", w.ahead, w.n, code, out.String(), said.String())
				}
			}
		})
	}
}

func TestMemoryThatRunsOutIsSaid(t *testing.T) {
	t.Parallel()
	exe := filepath.Join(t.TempDir(), "large")
	r, err := Build(write(t, map[string]string{"main.sa": "fn main(args: List[bytes]):\n    mut large: bytes = \"\"\n    large.reserve(1_000_000_000_000_000)\n    large.push(len(args) % 2)\n"}), "main", exe, native.Options{Target: tested(t)})
	if err != nil || !r.OK {
		t.Fatal(err, r)
	}
	var said bytes.Buffer
	cmd := exec.Command(exe)
	cmd.Stderr = &said
	_ = cmd.Run()
	if code := cmd.ProcessState.ExitCode(); code != native.ExitNoMemory || said.String() != "the memory ran out\n" {
		t.Errorf("it ends with %d and says %q", code, said.String())
	}
}
