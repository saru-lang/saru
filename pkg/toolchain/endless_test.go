package toolchain

import (
	"path/filepath"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/std"
)

const sources = `use std::time
interface Source:
    fn next(mut self) -> Option[int]:
        ensure true
    fn width(self) -> int
type Three(left: int) implements Source
impl Three:
    fn next(mut self) -> Option[int]:
        if self.left <= 0:
            return None
        self.left -= 1
        return Some(self.left)
    fn width(self) -> int:
        return 3
type Same(n: int) implements Source
impl Same:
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
	t.Parallel()
	for _, c := range []struct{ name, code, kind string }{
		{"for a type that is not known", "", ""},
		{"for a channel", `fn f(inbox: Receiver[int]) -> int:
    while true:
        x = inbox.receiveWithin(10 * time.millisecond)
        if x is Ok:
            return x.value
`, ""},
		{"through a call", `fn once(inbox: Receiver[int]) -> bool:
    x = inbox.receiveWithin(10 * time.millisecond)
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
    _ = inbox.receive()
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
        _ = inbox.receive()
`, "termination"},
		{"and what is promised holds in each turn", `fn f(inbox: Receiver[int]):
    mut i = 0
    while true:
        invariant i < 2
        _ = inbox.receiveWithin(10 * time.millisecond)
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
	t.Parallel()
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
        for _ in range(2):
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
	prog, d := frontend.Load(&frontend.Package{Files: files, Std: true, Shown: true}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	program, err := executable(prog, prog.Fn("results"), native.Options{CheckMemory: true, Target: target})
	if err != nil {
		t.Fatal(err)
	}
	exe := filepath.Join(t.TempDir(), "all")
	if err := writeProgram(exe, program); err != nil {
		t.Fatal(err)
	}
	out, err := output(t, exe)
	if err != nil {
		t.Fatal(err)
	}
	return strings.Fields(out)
}

// What an interface promises of a ghost fn holds where its require does, as for any other fn
// that says its answer.
func TestRequireOfAGhostFn(t *testing.T) {
	t.Parallel()
	const spec = `interface Steps:
    ghost fn step(self, at: int) -> int:
        require 0 < at
        ensure result < at
type Down(n: int) implements Steps:
    fn step(self, at: int) -> int:
        return at - 1 if at > LEAST else 7
law oneLess[S: Steps](s: S, at: int):
    require FROM < at
    ensure s.step(at) < at
`
	const code = "proof oneLess[S: Steps](s: S, at: int):\n    pass\n"
	for _, c := range []struct{ least, from, fails string }{
		{"0", "3", ""}, {"0", "-3", "a check of spec oneLess"}, {"1", "3", "a check of def Down.step"},
	} {
		ds := check(t, map[string]string{"spec.sa": strings.NewReplacer("LEAST", c.least, "FROM", c.from).Replace(spec), "a.sa": code}).Diagnostics
		if c.fails == "" && len(ds) > 0 || c.fails != "" && (len(ds) != 1 || !strings.Contains(ds[0].Message, c.fails)) {
			t.Errorf("%v, not %q", ds, c.fails)
		}
	}
}

// A type that says in spec.sa which interface it implements need not say again
// what that promises.
func TestPromisesOfAnInterface(t *testing.T) {
	t.Parallel()
	const spec = `interface Store:
    fn put(mut self, x: int) -> bool:
        require 0 < x
        ensure result == (x < 100)
type One(x: int) implements Store:
    fn put(mut self, x: int) -> bool:
        ensure self.x == x
type Any(n: int) implements Store:
    fn put(self, x: int) -> bool
type Two(x: int, y: int) implements Store
type Row = List[int] implements Store:
    fn new() -> Row:
        ensure result == []
fn stored(x: int) -> n: int:
    ensure n == 4 or x < 1 or 99 < x
`
	const code = `impl One:
    impl put(mut self, x: int) -> bool:
        self.x = x
        return x < 100
impl Any:
    impl put(self, x: int) -> bool:
        return x < 100
impl Two:
    fn put(mut self, x: int) -> bool:
        self.y = x
        return x < 100
impl Row:
    items: List[int]
    represents self.items
    impl new() -> Row:
        return Row([])
    fn put(mut self, x: int) -> bool:
        self.items.push(x)
        return x < 100
fn twice[S: Store](mut s: S, x: int) -> bool:
    require 0 < x
    ensure result == (x < 100)
    _ = s.put(x)
    return s.put(x)
impl stored(x: int) -> int:
    if x < 1:
        return 0
    mut one = One(1)
    other = Any(2)
    mut two = Two(3, 4)
    mut row = Row.new()
    a = twice(mut one, x)
    b = other.put(x)
    c = twice(mut two, x)
    d = twice(mut row, x)
    return (1 if a else 0) + (1 if b else 0) + (1 if c else 0) + (1 if d else 0)
`
	for _, c := range []struct{ name, spec, code, says string }{
		{"as they are", "", "", ""},
		{"that ask for more", "ensure self.x == x\n", "require x < 5\n        ensure self.x == x\n", "cannot add a require"},
		{"of nobody", "fn put(self, x: int) -> bool\n", "fn put(self, x: int) -> bool\n    fn odd(self) -> bool\n", "odd"},
		{"without a struct", "type Row = List[int] implements Store:\n", "type Bare = List[int] implements Store\ntype Row = List[int] implements Store:\n", "Bare needs an impl"},
	} {
		t.Run(c.name, func(t *testing.T) {
			ds := check(t, map[string]string{"spec.sa": strings.Replace(spec, c.spec, c.code, 1), "a.sa": code}).Diagnostics
			if c.says == "" {
				for _, d := range ds {
					t.Error(d)
				}
			} else if len(ds) == 0 || !strings.Contains(ds[0].Message, c.says) {
				t.Error("accepted, or for another reason", ds)
			}
		})
	}
}
