package toolchain

import (
	"fmt"
	"path/filepath"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/std"
)

const waited = `
fn double(n: int) -> int:
    return n * 2 if 0 <= n < 1000 else 0
fn names(n: int) -> List[bytes]:
    mut out: List[bytes] = []
    for i in range(n % 5):
        out.push(i.decimal())
    return out
fn work(n: int) -> int:
    mut sum = 0
    for i in range(n):
        a = spawn double(i)
        b = spawn names(i)
        c = spawn names(n + 1)
        sum = (sum + a.wait() + len(b.wait())) % 100000
        if i % 2 == 0:
            sum += len(c.wait())
    return sum
impl run(n: int) -> int:
    t = spawn work(n)
    match t.result():
        case Ok(x): return x
        case Err(_): return -1
`

// Whoever waits for a coroutine frees its record, and so does who gives it up. That holds
// wherever the size of the record is meanwhile: in a register, or in a place of the frame that
// something else takes as soon as it can.
func TestRecordsOfCoroutinesAreFreed(t *testing.T) {
	t.Parallel()
	prog, d := frontend.Load(&frontend.Package{Files: map[string]string{"a.sa": waited, "spec.sa": "fn run(n: int) -> int:\n    ensure true\n"}, Std: true, Shown: true}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	for _, spills := range []int{0, 1, 2, 3} {
		t.Run(fmt.Sprint("spills ", spills), func(t *testing.T) {
			t.Parallel()
			made, err := executable(prog, prog.Fn("run"), native.Options{CheckMemory: true, Spills: spills, Target: tested(t)})
			if err != nil {
				t.Fatal(err)
			}
			exe := filepath.Join(t.TempDir(), "run")
			if err := install(exe, made); err != nil {
				t.Fatal(err)
			}
			if out, err := output(t, exe, "20"); err != nil || strings.TrimSpace(out) != "430" {
				t.Errorf("got %q, %v", out, err)
			}
		})
	}
}
