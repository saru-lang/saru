package toolchain

import (
	"encoding/binary"
	"fmt"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/arm64"
	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/std"
)

// Most places of a large program are too far away for some instructions of
// ARM64. With a smaller reach that is so in small programs as well.
func TestFarPlacesAreReached(t *testing.T) {
	whole := arm64.Reach
	arm64.Reach = 1 << 7
	defer func() { arm64.Reach = whole }()
	t.Run("texts", TestSealsAreThoseOfGo)
	t.Run("tasks", TestTasks)
	t.Run("profile", TestPerfFindsTheSlowLine)
}

// A function of more than a reach still reaches all of its places.
func TestLongFunctionIsReached(t *testing.T) {
	whole := arm64.Reach
	arm64.Reach = 1 << 7
	defer func() { arm64.Reach = whole }()
	var code strings.Builder
	code.WriteString("impl f(n: int) -> int:\n    mut x = n\n    for _ in range(n):\n")
	for range 300 {
		code.WriteString("        x = (x * 3 + 1) % 1000003\n")
	}
	code.WriteString("    return x\n")
	files := map[string]string{
		"a.sa":    code.String(),
		"spec.sa": "fn f(n: int) -> int:\n    ensure true\n",
	}
	prog, d := frontend.Load(&frontend.Package{Files: files, Std: true}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	img, err := arm64.Program(prog, prog.Fn("f"), native.Options{Target: Linux})
	if err != nil {
		t.Fatal(err)
	}
	start, end := -1, len(img.Code)
	for _, m := range img.Marks {
		if m.Fn == "f" {
			if start < 0 {
				start = m.At
			}
		} else if start >= 0 {
			end = m.At
			break
		}
	}
	if start < 0 {
		t.Fatal("no mark for f")
	}
	for at := start; at+4 <= end; at += 4 {
		w := binary.LittleEndian.Uint32(img.Code[at:])
		if w&0xFF000010 == 0x54000000 {
			if off := int(int32(w<<8) >> 13); off <= -arm64.Reach || off >= arm64.Reach {
				t.Fatalf("a conditional branch at %d goes %d instructions, beyond reach %d", at, off, arm64.Reach)
			}
		}
	}
	exe := program(t, code.String(), "fn f(n: int) -> int:\n    ensure true\n", "f")
	if out, err := output(t, exe, "0"); err != nil || strings.TrimSpace(out) != "0" {
		t.Fatalf("f(0) gives %q, %v", out, err)
	}
	want := 2
	for range 2 {
		for range 300 {
			want = (want*3 + 1) % 1000003
		}
	}
	if out, err := output(t, exe, "2"); err != nil || strings.TrimSpace(out) != fmt.Sprint(want) {
		t.Fatalf("f(2) gives %q, %v, not %d", out, err, want)
	}
}
