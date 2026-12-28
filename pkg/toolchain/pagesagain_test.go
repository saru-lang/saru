package toolchain

import (
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"syscall"
	"testing"

	"github.com/saru-lang/saru/pkg/native"
)

// The pages of a block beyond 1 MB are kept for the next of that size. Six
// sizes come and go, some of them while others are in use, and no block may
// ever be another's. A program that checks its memory keeps none, so this one
// does not.
func TestPagesAreUsedAgain(t *testing.T) {
	t.Parallel()
	dir := write(t, map[string]string{"run.sa": `fn filled(n: int, k: int) -> List[int]:
    require 0 <= n <= 1000000 and 0 <= k <= 1000
    ensure len(result) == n
    mut xs: List[int] = []
    xs.reserve(n)
    for i in range(n):
        invariant len(xs) == i
        xs.push(i + k)
    return xs

fn odd(xs: view List[int], k: int) -> int:
    require len(xs) <= 1000000 and 0 <= k <= 1000
    ensure 0 <= result <= len(xs)
    mut wrong = 0
    for i in range(len(xs)):
        invariant 0 <= wrong <= i
        if xs[i] != i + k:
            wrong += 1
    return wrong

impl run(rounds: int) -> int:
    mut wrong = 0
    mut last: List[int] = []
    mut before = 0
    for r in range(rounds if 0 < rounds < 1000 else 0):
        invariant 0 <= wrong <= r * 3000000 and len(last) <= 1000000 and 0 <= before <= 1000
        n = 200000 + r % 6 * 20000
        a = filled(n, r)
        b = filled(n + r % 2 * 20000, r + 1 if r < 1000 else 0)
        wrong += odd(a, r) + odd(b, r + 1 if r < 1000 else 0) + odd(last, before)
        last = a
        before = r
    return wrong
`, "spec.sa": "fn run(rounds: int) -> int:\n    ensure true\n"})
	exe := filepath.Join(t.TempDir(), "run")
	if r, err := Build(dir, "run", exe, native.Options{Target: tested(t)}); err != nil || !r.OK {
		t.Fatal(err, r)
	}
	if out, err := output(t, exe, "100"); err != nil || strings.TrimSpace(out) != "0" {
		t.Errorf("%q, %v", out, err)
	}
}

// A list that is a little longer each time gets the pages of the last one. It asks for more
// each time, and for far more addresses than are kept with memory in them. What the system has
// to do for new pages shows in how often it had to put one there.
func TestPagesOfALongerList(t *testing.T) {
	t.Parallel()
	const rounds = 300
	dir := write(t, map[string]string{"run.sa": `impl run(rounds: int) -> int:
    mut total = 0
    for r in range(rounds if 0 < rounds < 1000 else 0):
        invariant 0 <= total <= r
        mut xs: List[int] = []
        xs.reserve(200000 + r * 500)
        for i in range(200000 + r * 500):
            invariant len(xs) == i
            xs.push(i)
        total += 1 if xs[len(xs) - 1] == len(xs) - 1 else 0
    return total
`, "spec.sa": "fn run(rounds: int) -> int:\n    ensure true\n"})
	exe := filepath.Join(t.TempDir(), "run")
	if r, err := Build(dir, "run", exe, native.Options{Target: tested(t)}); err != nil || !r.OK {
		t.Fatal(err, r)
	}
	cmd := exec.CommandContext(t.Context(), exe, strconv.Itoa(rounds))
	if out, err := cmd.Output(); err != nil || strings.TrimSpace(string(out)) != strconv.Itoa(rounds) {
		t.Fatalf("%q, %v", out, err)
	}
	each := rounds * 200000 * 8 / os.Getpagesize() // if all of them were new in each round
	if got := int(cmd.ProcessState.SysUsage().(*syscall.Rusage).Minflt); got > each/4 {
		t.Errorf("%d pages were put there, and new ones each time are %d", got, each)
	}
}
