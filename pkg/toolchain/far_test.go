package toolchain

import (
	"encoding/binary"
	"fmt"
	"path/filepath"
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
	t.Run("texts", seal)
	t.Run("tasks", tasks)
	t.Run("profile", TestPerfFindsTheSlowLine)
}

// What a program embeds may be of any size, and what lies behind it is reached as well.
func TestLargeFilesAreInTheWay(t *testing.T) {
	t.Parallel()
	large, small := make([]byte, 17<<20), make([]byte, 5000)
	large[len(large)-1], small[4999] = 7, 35
	files := &frontend.Package{Files: map[string]string{
		"a.sa":    "impl f(n: int) -> int:\n    return embed(\"large\")[n] + embed(\"small\")[4999]\n",
		"spec.sa": "fn f(n: int) -> int:\n    require 0 <= n < 17825792\n    ensure true\n",
	}, Data: map[string]string{"large": string(large), "small": string(small)}}
	prog, d := frontend.Load(files, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	exe := filepath.Join(t.TempDir(), "f")
	if err := writeProgram(exe, compiled(t, prog, "f", tested(t))); err != nil {
		t.Fatal(err)
	}
	if got, err := output(t, exe, "17825791"); err != nil || strings.TrimSpace(got) != "42" {
		t.Errorf("got %q, %v", got, err)
	}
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
	prog, d := frontend.Load(&frontend.Package{Files: files, Std: true, Shown: true}, std.Module)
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

// A search jumps into a table by how far it got. Nothing that leads to a far place may lie in
// it, wherever the code of the search comes to stand.
func TestSearchesKeepTheirTables(t *testing.T) {
	target := tested(t)
	if target == LinuxX86 {
		t.Skip("jumps go everywhere there")
	}
	whole := arm64.Reach
	defer func() { arm64.Reach = whole }()
	const code = `fn at(s: bytes, c: u8) -> int:
    mut i = 0
    while i < len(s) and s[i] != c:
        decreases len(s) - i
        i += 1
    return i

impl f(xs: List[int]) -> List[int]:
    mut s: bytes = []
    for x in xs:
        s.push(x & 255)
    return [at(s, 7), at(s, 9)]
`
	var inputs [][]int64
	for k := range 16 {
		xs := make([]int64, 20)
		xs[k], xs[15-k] = 7, 9
		inputs = append(inputs, xs)
	}
	for arm64.Reach = 96; arm64.Reach <= 124; arm64.Reach += 4 {
		_, at, wrong, err := differs(t.TempDir(), code, target, nil, inputs)
		if err != nil {
			t.Fatal(err)
		}
		if wrong != "" {
			t.Errorf("with a reach of %d, f(%v): %s", arm64.Reach, at, wrong)
		}
	}
}
