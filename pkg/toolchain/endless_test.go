package toolchain

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/std"
)

const sources = `interface Source:
    fn next(mut self) -> Option[int]:
        ensure true
    fn width(self) -> int
type Three(left: int)
struct Three implements Source:
    fn next(mut self) -> Option[int]:
        if self.left <= 0:
            return None
        self.left -= 1
        return Some(self.left)
    fn width(self) -> int:
        return 3
type Same(n: int)
struct Same implements Source:
    fn next(self) -> Option[int]:
        return Some(self.n)
    fn width(self) -> int:
        return 1
fn total[S: Source](mut from: S, most: int) -> int:
    mut out = 0
    while true:
        invariant 0 <= out < 1000000
        match from.next():
            case None:
                return out
            case Some(x):
                if x < 0 or x > 1000 or out >= most:
                    return out
                out = (out + x) % 1000000
`

// A loop that waits for what is outside of the program has no line about its
// end, and no other loop goes without one.
func TestLoopsThatWait(t *testing.T) {
	for _, c := range []struct{ name, code, kind string }{
		{"for a type that is not known", "", ""},
		{"for a channel", `fn f(inbox: Receiver[int]) -> int:
    while true:
        x = inbox.receive(10)
        if x is Ok:
            return x.value
`, ""},
		{"through a call", `fn once(inbox: Receiver[int]) -> bool:
    x = inbox.receive(10)
    return x is Ok
fn f(inbox: Receiver[int]):
    while true:
        if once(inbox):
            break
`, ""},
		{"for nothing", `fn f(n: int) -> int:
    mut i = 0
    while true:
        if i == n:
            return i
        i = (i + 1) % 100
`, "termination"},
		{"for what it did before", `fn f(inbox: Receiver[int]) -> int:
    x = inbox.receive()
    mut i = 0
    while true:
        i = (i + 1) % 100
        if i == 200:
            return i
`, "termination"},
		{"for a function that promises can speak of", `fn f[S: Source](from: S) -> int:
    while true:
        if from.width() == 7:
            return 7
`, "termination"},
		{"with a condition", `fn f(inbox: Receiver[int]):
    mut i = 0
    while i < 10:
        x = inbox.receive()
`, "termination"},
		{"and what is promised holds in each turn", `fn f(inbox: Receiver[int]):
    mut i = 0
    while true:
        invariant i < 2
        x = inbox.receive(10)
        i = 5
`, "invariant"},
	} {
		t.Run(c.name, func(t *testing.T) {
			ds := check(t, map[string]string{"a.sa": sources + c.code}).Diagnostics
			if c.kind == "" {
				for _, d := range ds {
					t.Error(d)
				}
				return
			}
			if len(ds) == 0 {
				t.Fatal("accepted")
			}
			if !strings.Contains(ds[0].Code+" "+ds[0].Message, c.kind) {
				t.Error(ds[0])
			}
		})
	}
}

// A method that leaves its value alone carries out one that may change it.
func TestMethodsThatChangeLess(t *testing.T) {
	got := numbered(t, sources+`impl results() -> List[int]:
    mut three = Three(3)
    mut same = Same(7)
    mut out: List[int] = []
    a = total(mut three, 100)
    b = total(mut same, 50)
    out.push(a)
    out.push(b)
    mut both: List[Source] = [Three(9), Same(5)]
    for i in range(2):
        invariant len(both) == 2
        for k in range(2):
            invariant len(both) == 2
            match both[i].next():
                case Some(x):
                    out.push(x)
                case None:
                    pass
    return out
`)
	if s := strings.Join(got, " "); s != "3 56 8 7 5 5" {
		t.Error(s)
	}
}

// numbered runs a function that has no parameters and gives a list of numbers.
func numbered(t *testing.T, code string) []string {
	t.Helper()
	target := tested(t)
	files := map[string]string{"a.sa": code, "spec.sa": "fn results() -> out: List[int]:\n    ensure len(out) >= 0\n"}
	prog, d := frontend.Load(&frontend.Package{Files: files, Std: true}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	program, err := executable(prog, prog.Fn("results"), true, target)
	if err != nil {
		t.Fatal(err)
	}
	exe := filepath.Join(t.TempDir(), "all")
	if err := os.WriteFile(exe, program, 0o755); err != nil {
		t.Fatal(err)
	}
	out, err := output(t, exe)
	if err != nil {
		t.Fatal(err)
	}
	return strings.Fields(out)
}
