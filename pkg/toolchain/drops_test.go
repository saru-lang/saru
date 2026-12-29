package toolchain

import (
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/std"
)

// closing has a type whose values say their letter when they are given up.
const closing = `
use std::internal::syscall
type Door(name: int, note: bytes)
impl Door:
    name: int
    note: bytes
    fn new(name: int) -> Door:
        return Door(name, [name])
    fn look(self) -> int:
        return self.name
    fn drop(self):
        _ = syscall.put(1, self.note)
type Room(door: Door, other: Option[Door])
fn keep(move d: Door):
    say(",")
fn say(text: bytes):
    _ = syscall.put(1, text)
fn early(n: int) -> int:
    _ = Door.new('a')
    if n > 0:
        return 1
    _ = Door.new('b')
    return 2
fn give(name: int) -> Door:
    d = Door.new(name)
    _ = Door.new('x')
    return d
fn maybe(n: int) -> Option[Door]:
    return Some(Door.new('m')) if n > 0 else None
impl doors(n: int) -> int:
    _ = early(1)
    say(" ")
    _ = early(0)
    say(" ")
    mut c = Door.new('c')
    c = Door.new('d')
    say(" ")
    keep(c)
    say(" ")
    _ = give('g')
    say(" ")
    mut row: List[Door] = []
    for i in range(3):
        row.push(Door.new('0' + i))
    last = row.pop()
    row.truncate(1)
    say("/")
    row.clear()
    say(" ")
    for i in range(2):
        _ = Door.new('p' + i)
    say(" ")
    _ = Room(Door.new('r'), maybe(1))
    match maybe(1):
        case Some(_):
            say("[")
        case None:
            pass
    say(" ")
    t = spawn keep(Door.new('t'))
    t.wait()
    say(" ")
    spawn keep(Door.new('u'))
    return last.look()
`

func TestDrops(t *testing.T) {
	t.Parallel()
	target := tested(t)
	files := map[string]string{"a.sa": closing, "spec.sa": "fn doors(n: int) -> int:\n    ensure true\n"}
	prog, d := frontend.Load(&frontend.Package{Files: files, Std: true, Shown: true}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	code, err := executable(prog, prog.Fn("doors"), native.Options{CheckMemory: true, Target: target})
	if err != nil {
		t.Fatal(err)
	}
	exe := filepath.Join(t.TempDir(), "doors")
	if err := writeProgram(exe, code); err != nil {
		t.Fatal(err)
	}
	out, err := output(t, exe, "1")
	said, last, _ := strings.Cut(out, "t ")
	// The coroutine that has no name ends while the function gives up what it
	// has.
	end := strings.Split(strings.TrimSuffix(last, "50\n"), "")
	slices.Sort(end)
	if err != nil || said != "a ab c ,d x 1/0 pq [m ," || strings.Join(end, "") != ",2gmru" {
		t.Errorf("got %q, %v", out, err)
	}
}

func TestWrongDrops(t *testing.T) {
	t.Parallel()
	const door = "type Door(n: int)\nimpl Door:\n    n: int\n    fn new() -> Door:\n        return Door(1)\n    fn drop(self):\n        pass\n"
	for name, c := range map[string]struct {
		std        bool
		code, kind string
	}{
		"outside of the library": {false, door, "extern"},
		"a copy":                 {true, door + "fn f():\n    d = Door.new()\n    _ = d.clone()\n", "owner"},
		"a comparison":           {true, door + "fn f(mut out: bytes):\n    d = Door.new()\n    e = Door.new()\n    if d == e:\n        out.push(1)\n", "owner"},
		"a use after it moved":   {true, door + "fn eat(move d: Door):\n    pass\nfn f():\n    d = Door.new()\n    eat(d)\n    eat(d)\n", "moved"},
		"more to say":            {true, "type Door(n: int)\nimpl Door:\n    n: int\n    fn drop(self, m: int):\n        pass\n", "signature"},
		"a result":               {true, "type Door(n: int)\nimpl Door:\n    n: int\n    fn drop(self) -> int:\n        return 1\n", "signature"},
	} {
		_, d := frontend.Load(&frontend.Package{Files: map[string]string{"a.sa": c.code, "spec.sa": ""}, Std: c.std}, std.Module)
		if d == nil || !strings.Contains(d.Code, c.kind) {
			t.Errorf("%s: got %v, not %s", name, d, c.kind)
		}
	}
}

// A chain takes no stack when it is given up, however its parts are held, and no memory is
// left behind. Who can see when a part is given up sees it in the same order as before.
func TestLongChains(t *testing.T) {
	t.Parallel()
	const long = `
type Last = End | Link(n: int, next: Last)
type First = Stop | Before(next: First, name: bytes, n: int)
type Env = Bottom | Passed(home: Shared[Env])
type Part(n: int, next: Option[Part])
type Listed(parts: List[Listed], n: int)
type Two = Neither | Even(next: Odd, n: int)
type Odd = Unknown | Uneven(n: int, next: List[Two])
type Wide = Narrow | Broad(a: int, b: int, c: int, d: int, e: int, f: int, g: int, next: Wide, h: int, name: bytes)

impl doors(n: int) -> int:
    mut sum = 0
    if n > 0:
        mut last: Last = End
        for i in range(n):
            last = Link(i, last)
        sum += 1 if last is Link else 0
    if n > 0:
        mut first: First = Stop
        for i in range(n):
            first = Before(first, [], i)
        sum += 1 if first is Before else 0
    if n > 0:
        mut env: Env = Bottom
        for _ in range(n):
            env = Passed(Shared.new(env))
        sum += 1 if env is Passed else 0
    if n > 0:
        mut part = Part(0, None)
        for i in range(n):
            part = Part(i, Some(part))
        sum += 1 if part.next is Some else 0
    if n > 0:
        mut listed = Listed([], 0)
        for i in range(n):
            listed = Listed([Listed([], i), listed], i)
        sum += len(listed.parts)
    if n > 0:
        mut two: Two = Neither
        for i in range(n):
            two = Even(Uneven(i, [two]), i)
        sum += 1 if two is Even else 0
    if n > 0:
        mut wide: Wide = Narrow
        for i in range(n // 4):
            wide = Broad(i, i, i, i, i, i, i, wide, i, [1])
        sum += 1 if wide is Broad else 0
    return sum
`
	const seen = `
use std::internal::syscall
type Door(note: bytes)
impl Door:
    note: bytes
    fn new(name: int) -> Door:
        return Door([name])
    fn drop(self):
        _ = syscall.put(1, self.note)
type Behind = End | Link(next: Behind, door: Door)
type Held = Free | Holding(next: Held, door: Shared[Door])
type Ahead = Stop | Before(door: Door, next: Ahead, name: bytes)
type Tree(door: Door, kids: List[Tree])

impl doors(n: int) -> int:
    if n > 0:
        mut behind: Behind = End
        for i in range(n):
            behind = Link(behind, Door.new('a' + i % 26))
    _ = Door.new('/')
    if n > 0:
        mut held: Held = Free
        for i in range(n):
            held = Holding(held, Shared.new(Door.new('a' + i % 26)))
    _ = Door.new('/')
    if n > 0:
        mut ahead: Ahead = Stop
        for i in range(n):
            ahead = Before(Door.new('a' + i % 26), ahead, [])
    _ = Door.new('/')
    _ = Tree(Door.new('1'), [Tree(Door.new('2'), [Tree(Door.new('3'), [])]), Tree(Door.new('4'), []), Tree(Door.new('5'), [Tree(Door.new('6'), [])])])
    _ = Door.new(' ')
    return n
`
	for _, c := range []struct{ name, code, n, want string }{
		{"long", long, "8000000", "8\n"}, {"seen", seen, "4", "abcdabcddcba///123456 4\n"},
	} {
		prog, d := frontend.Load(&frontend.Package{Files: map[string]string{"a.sa": c.code, "spec.sa": "fn doors(n: int) -> int:\n    ensure true\n"}, Std: true, Shown: true}, std.Module)
		if d != nil {
			t.Fatal(d)
		}
		code, err := executable(prog, prog.Fn("doors"), native.Options{CheckMemory: true, Target: tested(t)})
		if err != nil {
			t.Fatal(err)
		}
		exe := filepath.Join(t.TempDir(), c.name)
		if err := writeProgram(exe, code); err != nil {
			t.Fatal(err)
		}
		if out, err := output(t, exe, c.n); err != nil || out != c.want {
			t.Errorf("%s: got %.200q, %v", c.name, out, err)
		}
	}
}
