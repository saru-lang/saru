package toolchain

import (
	"math"
	"path/filepath"
	"strconv"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/std"
)

// fair has coroutines that compute for long, more than there are processors,
// and one that wants to go on at a time all along.
const fair = `use std::time

impl fair(coroutines: int, rounds: int) -> List[int]:
    mut ts: List[Coroutine[int]] = []
    ticks = spawn late(200)
    for i in range(coroutines):
        ts.push(spawn mixed(i % 3, rounds))
    mut out = [ticks.wait()]
    for i in range(coroutines):
        x = ts[i].replace(spawn same(0)).wait()
        out.push(x)
    return out

fn same(x: int) -> int:
    return x

# By how many milliseconds the worst of so many naps was too long.
fn late(naps: int) -> int:
    mut worst = 0
    for _ in range(naps):
        begin = time.monotonic()
        _ = time.sleep(time.millisecond)
        took = (time.monotonic() - begin) // time.millisecond
        worst = took if took > worst else worst
    return worst

# Computes with numbers, with floats and vectors, or with memory.
fn mixed(kind: int, rounds: int) -> int:
    if kind == 0:
        mut x = 12345
        for _ in range(rounds):
            x = (x * 1103515245 + 12345) % 2147483648
        return x
    if kind == 1:
        mut xs: List[f64] = []
        for i in range(1000):
            xs.push(f64(i) / 7.0)
        mut sum = 0.0
        for _ in range(rounds // 1000):
            for j in range(1000):
                sum = sum * 0.999 + xs[j] * xs[j]
        return f64.trunc(sum)
    mut out = 7
    for k in range(rounds // 100):
        mut xs: List[int] = []
        for i in range(30):
            xs.push((out + i * k) % 1000003)
        mut sum = 0
        for j in range(30):
            sum = (sum + xs[j]) % 1000003
        out = sum
    return out
`

const fairSpec = `fn fair(coroutines: int, rounds: int) -> List[int]:
    ensure true
`

// fairly makes the program with a scheduler that looks every so many
// nanoseconds whether a coroutine has to let others run.
func fairly(t *testing.T, target, watch string) []byte {
	const usual = "const watch = 2000000\n"
	module := func(name string) map[string]string {
		files := std.Module(name)
		if name == "std/internal/coroutines" {
			found := false
			for name, text := range files {
				found = found || strings.Contains(text, usual)
				files[name] = strings.Replace(text, usual, "const watch = "+watch+"\n", 1)
			}
			if !found {
				t.Fatal("the scheduler does not say how often it looks")
			}
		}
		return files
	}
	prog, d := frontend.Load(&frontend.Package{Files: map[string]string{"a.sa": fair, "spec.sa": fairSpec}}, module)
	if d != nil {
		t.Fatal(d)
	}
	code, err := executable(prog, prog.Fn("fair"), native.Options{CheckMemory: true, Target: target})
	if err != nil {
		t.Fatal(err)
	}
	return code
}

// Coroutines that compute share the processors with the others, and what they
// compute does not suffer from that, however often they are cut.
func TestCoroutinesThatComputeLetOthersRun(t *testing.T) {
	target := tested(t)
	for _, each := range targets(t) {
		if each != target {
			fairly(t, each, "2000000")
		}
	}
	for _, c := range []struct {
		watch, rounds string
		runs          int
	}{{"2000000", "60000000", 3}, {"20000", "5000000", 10}} {
		exe := filepath.Join(t.TempDir(), "fair")
		if err := writeProgram(exe, fairly(t, target, c.watch)); err != nil {
			t.Fatal(err)
		}
		soonest := math.MaxInt
		for range c.runs {
			out, err := output(t, exe, "48", c.rounds)
			if err != nil {
				t.Fatal(err, out)
			}
			got := strings.Fields(out)
			if len(got) != 49 {
				t.Fatal(out)
			}
			late, err := strconv.Atoi(got[0])
			if err != nil {
				t.Fatal(out)
			}
			soonest = min(soonest, late)
			for i, x := range got[1:] {
				if x != got[1+i%3] {
					t.Errorf("coroutine %d gives %s, not %s", i, x, got[1+i%3])
				}
			}
		}
		// Without this a nap takes as long as a coroutine computes in every run, which
		// is some hundred milliseconds. When the machine has other work, one run can.
		if soonest > 100 {
			t.Errorf("a nap of a millisecond took %d or more", soonest)
		}
	}
}
