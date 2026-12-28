package toolchain

import (
	"bytes"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"testing"
	"time"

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

const asleep = `use std::time

fn main(args: List[bytes]):
    mut napping: List[Coroutine[int]] = []
    for _ in range(20):
        napping.push(spawn nap(len(args)))
    while len(napping) > 0:
        decreases len(napping)
        _ = napping.pop().wait()

fn nap(n: int) -> int:
    require 0 <= n
    _ = time.sleep(time.minute)
    return depth(n)

fn depth(n: int) -> int:
    require 0 <= n
    ensure result == n
    decreases n
    if n <= 0:
        return 0
    return 1 + depth(n - 1)
`

// A huge page would give a coroutine 2 MB for the little that it needs. Since 6.7 Linux gives none
// to what is asked for as a stack, which is why this holds for the stack of main as well.
func TestStacksHaveNoHugePages(t *testing.T) {
	t.Parallel()
	if runtime.GOOS != "linux" {
		t.Skip("only Linux has them")
	}
	exe := filepath.Join(t.TempDir(), "asleep")
	r, err := Build(write(t, map[string]string{"main.sa": asleep}), "main", exe, native.Options{Target: tested(t)})
	if err != nil || !r.OK {
		t.Fatal(err, r)
	}
	cmd := exec.Command(exe)
	if err := cmd.Start(); err != nil {
		t.Fatal(err)
	}
	defer cmd.Wait()
	defer cmd.Process.Kill()
	// The stack of main and those of the first 64 coroutines have 512 MB each. Linux may show
	// them as one.
	const both = 1 << 20 // kB
	for begun := time.Now(); ; time.Sleep(10 * time.Millisecond) {
		maps, err := os.ReadFile(fmt.Sprintf("/proc/%d/smaps", cmd.Process.Pid))
		if err != nil {
			t.Fatal(err)
		}
		size, stacks := 0, 0
		var wrong []string
		for line := range strings.Lines(string(maps)) {
			if of, ok := strings.CutPrefix(line, "Size:"); ok {
				fmt.Sscan(of, &size)
			} else if flags, ok := strings.CutPrefix(line, "VmFlags:"); ok && size >= both/4 {
				stacks += size
				if !slices.Contains(strings.Fields(flags), "nh") {
					wrong = append(wrong, fmt.Sprintf("%d kB with %s", size, flags))
				}
			}
		}
		if stacks >= both && len(wrong) == 0 {
			return
		}
		if time.Since(begun) > 10*time.Second {
			t.Fatalf("there are %d kB of stacks, and these may be in huge pages: %q", stacks, wrong)
		}
	}
}
