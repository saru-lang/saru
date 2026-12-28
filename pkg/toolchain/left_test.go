package toolchain

import (
	"bytes"
	"errors"
	"fmt"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/std"
)

// No program can leave memory, so this one takes it as the library alone can.
func TestMemoryThatIsLeftIsNamed(t *testing.T) {
	t.Parallel()
	files := map[string]string{
		"spec.sa": "fn main(n: int) -> int:\n    ensure true\n",
		"a.sa":    "use std::internal::machine\n\nimpl main(n: int) -> int:\n    return machine.alloc(16 * n) % 2\n",
	}
	prog, d := frontend.Load(&frontend.Package{Std: true, Path: "std/odd", Files: files}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	code, err := executable(prog, prog.Fn("main"), native.Options{CheckMemory: true, Target: tested(t)})
	if err != nil {
		t.Fatal(err)
	}
	exe := filepath.Join(t.TempDir(), "main")
	if err := writeProgram(exe, code); err != nil {
		t.Fatal(err)
	}
	for n, want := range map[string]int{"0": 0, "1": native.ExitLeak} {
		var said bytes.Buffer
		c := exec.Command(exe, n)
		c.Stderr = &said
		var ended *exec.ExitError
		if err := c.Run(); err != nil && !errors.As(err, &ended) {
			t.Fatal(err)
		}
		if got := c.ProcessState.ExitCode(); got != want || (said.String() == native.LeftMemory) != (want != 0) {
			t.Errorf("with %s it ends with %d and says %q", n, got, said.String())
		}
	}
}

// A test fails when its program leaves memory, also if it looks at nothing but the output.
func TestMemoryThatIsLeftFailsATest(t *testing.T) {
	t.Parallel()
	report := func(status, errors string) string {
		return fmt.Sprintf("5 6 0 %d %d endeda.sa:3%s%s", len(status), len(errors), status, errors)
	}
	for _, c := range []struct {
		report string
		want   int
	}{
		{report("9", "so far\n"+native.LeftMemory), 1},
		{report("9", "I say 9 myself\n"), 0},
		{report("5", ""), 0},
	} {
		var o Outcome
		o.read([]byte(c.report))
		if len(o.Failures) != c.want || c.want > 0 && !strings.HasPrefix(o.Failures[0].String(), "tests/a.sa:3: the program left memory") {
			t.Errorf("%q gives %v", c.report, o.Failures)
		}
	}
}
