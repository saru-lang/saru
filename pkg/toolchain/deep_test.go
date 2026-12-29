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

// Giving up a long chain jumps to the last part instead of calling it, so the stack does not
// grow with the chain.
func TestLongChainsAreGivenUp(t *testing.T) {
	t.Parallel()
	for name, c := range map[string]struct {
		code   string
		opts   native.Options
		memory bool
	}{
		"chain": {
			code: `type Chain = End
    | Link(n: int, next: Chain)

fn main(args: List[bytes]) -> int:
    mut chain: Chain = End
    for i in range(20_000_000):
        chain = Link(i, chain)
    return 0 if chain is Link else 1
`,
		},
		"shared": {
			code: `type Env = Bottom
    | Passed(home: Shared[Env])

fn main(args: List[bytes]) -> int:
    mut env: Env = Bottom
    for _ in range(20_000_000):
        env = Passed(Shared.new(env))
    return 0 if env is Passed else 1
`,
		},
		"first field": {
			memory: true,
			code: `type Chain = End
    | Link(next: Chain, text: bytes)

fn work() -> int:
    mut chain: Chain = End
    for _ in range(500_000):
        chain = Link(chain, "x".clone())
    return 0 if chain is Link else 1

fn main(args: List[bytes]) -> int:
    t = spawn work()
    return t.wait()
`,
		},
		"shared first field": {
			memory: true,
			code: `type Env = Bottom
    | Passed(home: Shared[Env], text: bytes)

fn work() -> int:
    mut env: Env = Bottom
    for _ in range(500_000):
        env = Passed(Shared.new(env), "x".clone())
    return 0 if env is Passed else 1

fn main(args: List[bytes]) -> int:
    t = spawn work()
    return t.wait()
`,
		},
		"option": {
			memory: true,
			code: `type Node(next: Option[Node], text: bytes)

fn work() -> int:
    mut node = Node(None, "")
    for _ in range(500_000):
        node = Node(Some(node), "x".clone())
    return 0 if node.next is Some else 1

fn main(args: List[bytes]) -> int:
    t = spawn work()
    return t.wait()
`,
		},
		"list of one": {
			memory: true,
			code: `type Tree(kids: List[Tree], text: bytes)

fn work() -> int:
    mut tree = Tree([], "")
    for _ in range(500_000):
        tree = Tree([tree], "x".clone())
    return 0 if len(tree.kids) == 1 else 1

fn main(args: List[bytes]) -> int:
    t = spawn work()
    return t.wait()
`,
		},
		"wide": {
			memory: true,
			code: `type Wide = End
    | Link(
        a: int,
        b: int,
        c: int,
        d: int,
        e: int,
        f: int,
        g: int,
        h: int,
        i: int,
        j: int,
        k: int,
        l: int,
        m: int,
        n: int,
        next: Wide
    )

fn work() -> int:
    mut w: Wide = End
    for x in range(500_000):
        w = Link(x, x, x, x, x, x, x, x, x, x, x, x, x, x, w)
    return 0 if w is Link else 1

fn main(args: List[bytes]) -> int:
    t = spawn work()
    return t.wait()
`,
		},
		"guarded": {
			memory: true,
			code: `type Node = End
    | Link(next: Option[Shared[List[Node]]], text: bytes)

fn work() -> int:
    mut node: Node = End
    for _ in range(500_000):
        node = Link(Some(Shared.new([node])), "x".clone())
    return 0 if node is Link else 1

fn main(args: List[bytes]) -> int:
    t = spawn work()
    match t.result():
        case Ok(x):
            return x
        case Err(_):
            return 2
`,
		},
		"spilled": {
			memory: true,
			opts:   native.Options{Spills: 1},
			code: `type Chain = End
    | Link(next: Chain, text: bytes)

fn work() -> int:
    mut chain: Chain = End
    for _ in range(500_000):
        chain = Link(chain, "x".clone())
    return 0 if chain is Link else 1

fn main(args: List[bytes]) -> int:
    t = spawn work()
    return t.wait()
`,
		},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			exe := filepath.Join(t.TempDir(), "chain")
			opts := c.opts
			opts.CheckMemory = c.memory
			opts.Target = tested(t)
			r, err := Build(write(t, map[string]string{"main.sa": c.code}), "main", exe, opts)
			if err != nil || !r.OK {
				t.Fatal(err, r)
			}
			var said bytes.Buffer
			cmd := exec.Command(exe)
			cmd.Stderr = &said
			if err := cmd.Run(); err != nil {
				t.Fatalf("ends with %v and says %q", err, said.String())
			}
		})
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
