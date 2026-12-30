package toolchain

import (
	"encoding/binary"
	"fmt"
	"math/rand"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"sync/atomic"
	"testing"

	"github.com/saru-lang/saru/pkg/arm64"
	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/interp"
	"github.com/saru-lang/saru/pkg/ir"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/pkg/x86"
	"github.com/saru-lang/saru/std"
)

// guarded makes a program. If it starves, the first allocation of its coroutines
// fails, then the second one after that, and so on, so a program that tries again
// until all is well has seen each one fail.
func guarded(t *testing.T, code string, starves bool) string {
	t.Helper()
	return guardedProgram(t, guardedStart+code, starves)
}

func guardedProgram(t *testing.T, code string, starves bool) string {
	t.Helper()
	files := map[string]string{"a.sa": code, "spec.sa": "fn run(n: int) -> int:\n    ensure true\n"}
	prog, d := frontend.Load(&frontend.Package{Files: files, Std: true, Shown: true}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	made, err := executable(prog, prog.Fn("run"), native.Options{CheckMemory: true, Starve: starves, Target: tested(t)})
	if err != nil {
		t.Fatal(err)
	}
	exe := filepath.Join(t.TempDir(), "run")
	if err := writeProgram(exe, made); err != nil {
		t.Fatal(err)
	}
	return exe
}

// guardedStart is what the programs of TestGuarded begin with. A Door says its
// letter when it is made, and the small one when it is given up.
const guardedStart = `
use std::errors
use std::internal::syscall
type Door(name: int, note: bytes)
impl Door:
    name: int
    note: bytes
    fn new(name: int) -> Door:
        note: bytes = ['a' + name % 26]
        say(['A' + name % 26])
        return Door(name, note)
    fn drop(self):
        _ = syscall.put(1, self.note)
fn say(text: bytes):
    _ = syscall.put(1, text)
impl run(n: int) -> int:
    for _ in range(n):
        t = spawn work(n)
        match t.result():
            case Ok(x):
                say(" fine")
                return x
            case Err(_):
                say(" gone\n")
    return 0
`

var guardedCode = map[string]string{
	"lists": `
fn work(n: int) -> int:
    a = Door.new(0)
    mut out: List[bytes] = []
    for i in range(5):
        mut line = i.decimal()
        line.append(" and more")
        out.push(line)
    b = Door.new(1)
    return len(out) + a.name + b.name
`,
	"doors in a list": `
fn work(n: int) -> int:
    mut out: List[Door] = []
    for i in range(6):
        out.push(Door.new(i))
    out.truncate(5)
    _ = out.pop()
    out.clear()
    out.push(Door.new(20))
    mut more = [Door.new(7), Door.new(8), Door.new(9)]
    more[1] = Door.new(11)
    _ = more[0].replace(Door.new(12))
    return len(out) + len(more)
`,
	"changes": `
type Room(doors: List[Door], names: List[bytes])
fn fill(mut room: Room, n: int):
    for i in range(n):
        room.doors.push(Door.new(i))
        room.names.push(i.decimal())
fn more(mut text: bytes, mut doors: List[Door]):
    text.append("0123456789 0123456789")
    doors.push(Door.new(15))
    text.append((123).decimal())
fn work(n: int) -> int:
    mut room = Room([], [])
    fill(mut room, 3)
    mut text: bytes = []
    more(mut text, mut room.doors)
    more(mut room.names[0], mut room.doors)
    return len(room.doors)
`,
	"choices": `
type Thing = One(door: Door) | Two(left: Door, right: Option[Door]) | Nought
fn made(i: int) -> Thing:
    if i % 3 == 0:
        return One(Door.new(i))
    if i % 3 == 1:
        return Two(Door.new(i), Some(Door.new(i + 10)))
    return Nought
fn eat(move t: Thing) -> int:
    match t:
        case One(d):
            _ = Door.new(20)
            return d.name
        case Two(left, _):
            _ = Door.new(21)
            return left.name
        case Nought:
            return len((12).decimal())
fn tried(i: int) -> Result[Door, errors.Problem]:
    d = Door.new(i)
    if i > 3:
        return Err(errors.Exhausted)
    return Ok(d)
fn both() -> Result[int, errors.Problem]:
    a = try tried(1)
    b = try tried(4)
    return Ok(a.name + b.name)
fn work(n: int) -> int:
    mut sum = 0
    for i in range(4):
        sum += eat(made(i))
    _ = both()
    return sum
`,
	"coroutines": `
fn part(i: int) -> Door:
    _ = Door.new(i)
    e = Door.new(i + 1)
    return e
fn quiet(move d: Door):
    _ = d.name.decimal()
fn work(n: int) -> int:
    _ = Door.new(12)
    mut ts: List[Coroutine[Door]] = []
    for i in range(3):
        ts.push(spawn part(i))
    spawn quiet(Door.new(13))
    t = spawn part(5)
    a = t.wait()
    b = ts.pop().wait()
    return a.name + b.name
`,
	"channels": `
fn feed(out: Sender[Door], n: int):
    for i in range(n):
        if out.send(Door.new(i)) is Err:
            return
fn count(inbox: Receiver[Door]) -> int:
    mut n = 0
    for d in inbox:
        x = d.name.decimal()
        n += len(x)
    return n
fn work(n: int) -> int:
    out, inbox = Channel[Door].new(2)
    _ = spawn feed(out, 5)
    out.close()
    u = spawn count(inbox)
    m = count(inbox)
    return m + u.wait()
`,
	"shares": `
type Room(door: Door, names: List[bytes])
type Tree = Leaf | Node(left: Shared[Tree], door: Shared[Door], right: Shared[Tree])
fn tree(n: int) -> Shared[Tree]:
    decreases n
    if n <= 0:
        return Shared.new(Leaf)
    return Shared.new(Node(tree(n - 1), Shared.new(Door.new(n)), tree(n - 2)))
fn work(n: int) -> int:
    a = Shared.new(Room(Door.new(0), [(3).decimal()]))
    b = [a.clone(), a.clone()]
    t = tree(3)
    _ = t.clone()
    mut names = Shared.new([(1).decimal(), (2).decimal()])
    _ = names.clone()
    names.value.push((4).decimal())
    names.value[0].append("and more than there was room for")
    return len(names.value) + len(b)
`,
	"places": `
fn takes(place: Atomic[Door]) -> int:
    a = place.get()
    b = a.value.name.decimal()
    _ = place.get()
    return len(b)
fn work(n: int) -> int:
    place = Atomic.new(Door.new(1))
    t = spawn takes(place)
    many = Shared.new(Atomic.new(Door.new(2)))
    place.set(Door.new(3))
    was = place.get()
    _ = was.clone()
    many.value.set(Door.new(5))
    place.set(Door.new(4))
    _ = spawn takes(many.value)
    return t.wait()
`,
	"coroutines that may fail in one that may": `
fn part(i: int) -> Door:
    _ = Door.new(i)
    return Door.new(i + 1)
fn work(n: int) -> int:
    _ = Door.new(10)
    t = spawn part(1)
    u = spawn part(3)
    _ = t.result()
    _ = Door.new(12)
    y = spawn part(5)
    return u.wait().name + y.wait().name
`,
}

func TestGuarded(t *testing.T) {
	t.Parallel()
	for name, code := range guardedCode {
		t.Run(name, func(t *testing.T) {
			exe := guarded(t, code, true)
			out, err := output(t, exe, "1000")
			tries := strings.SplitAfter(out, " gone\n")
			if err != nil || !strings.Contains(tries[len(tries)-1], " fine") {
				t.Fatalf("%q, %v", out, err)
			}
			for i, try := range tries {
				if !balanced(try) {
					t.Errorf("%d: %q", i, try)
				}
			}
			if len(tries) < 4 {
				t.Errorf("only %d allocations failed", len(tries)-1)
			}
		})
	}
}

// balanced says that each door that was made was given up once.
func balanced(out string) bool {
	out = strings.NewReplacer(" fine", "", " gone\n", "").Replace(out)
	for c := 'a'; c <= 'z'; c++ {
		if strings.Count(out, string(c)) != strings.Count(out, string(c-'a'+'A')) {
			return false
		}
	}
	return true
}

// TestGuardedLimits has coroutines that need more than there is.
func TestGuardedLimits(t *testing.T) {
	t.Parallel()
	for name, code := range map[string]string{
		"stack": `
fn deep(n: int) -> int:
    ensure true
    decreases n
    if n <= 0:
        return 0
    text = n.decimal()
    r = deep(n - 1)
    return r + len(text) if r < 1000 else r
fn work(n: int) -> int:
    _ = Door.new(3)
    return deep(100000000)
`,
		"stack in place": `
type Room(names: List[bytes])
impl Room:
    names: List[bytes]
    fn fill(mut self, n: int) -> int:
        ensure true
        decreases n
        if n <= 0:
            return 0
        self.names.push(n.decimal())
        r = self.fill(n - 1)
        return len(self.names) if r < 1000 else r
fn work(n: int) -> int:
    _ = Door.new(3)
    mut r = Room([])
    return r.fill(100000000)
`,
		"memory": `
fn work(n: int) -> int:
    _ = Door.new(3)
    mut xs: bytes = []
    _ = Door.new(4)
    xs.reserve(1 << 55)
    return len(xs)
`,
		"memory of a list": `
fn work(n: int) -> int:
    _ = Door.new(3)
    mut xs: List[bytes] = [(5).decimal()]
    _ = Door.new(5)
    xs.reserve(1 << 50)
    return len(xs)
`,
		"stack of what it gives up": `
type Tree = Leaf | Fork(text: bytes, first: List[Tree], other: List[Tree])
fn work(n: int) -> int:
    _ = Door.new(3)
    mut t: Tree = Leaf
    for i in range(1000000):
        before = t.replace(Leaf)
        t = Fork(i.decimal(), [before], [])
    _ = Door.new(5)
    return 1
`,
	} {
		t.Run(name, func(t *testing.T) {
			exe := guarded(t, code, false)
			out, err := output(t, exe, "2")
			if err != nil || !balanced(out) || strings.Count(out, " gone\n") != 2 {
				t.Errorf("%q, %v", out, err)
			}
		})
	}
}

const failures = `
fn deep(n: int) -> int:
    ensure true
    decreases n
    if n <= 0:
        return 0
    text = n.decimal()
    r = deep(n - 1)
    return r + len(text) if r < 1000 else r
fn large() -> int:
    mut xs: bytes = []
    xs.reserve(1 << 55)
    return len(xs)
fn quiet():
    _ = deep(100000000)
fn within(kind: int) -> int:
    t = spawn deep(100000000)
    u = spawn large()
    return t.wait() if kind == 0 else u.wait()
fn left():
    _ = spawn deep(100000000)
fn feed(out: Sender[int], n: int):
    _ = out.send(1)
    _ = deep(n)
    _ = out.send(2)
impl run(kind: int) -> int:
    if kind == 0:
        spawn quiet()
        return 1
    if kind == 1:
        a = spawn deep(100000000)
        b = spawn large()
        c = spawn within(0)
        d = spawn within(1)
        x = 1 if a.result() is Err else 0
        y = 1 if b.result() is Err else 0
        z = 1 if c.result() is Err else 0
        return x + y + z + (1 if d.result() is Err else 0)
    if kind == 2:
        t = spawn deep(100000000)
        return t.wait()
    if kind == 3:
        t = spawn large()
        return t.wait()
    if kind == 4:
        t = spawn within(0)
        return t.wait()
    if kind == 5:
        left()
        return 0
    out, inbox = Channel[int].new(4)
    _ = spawn feed(out, 100000000)
    out.close()
    mut sum = 0
    for x in inbox:
        sum = x
    return sum
`

// A failure reaches who waits for the coroutine, up to the program, which then
// ends as if it had failed itself, and nobody else.
func TestFailuresReachWhoWaits(t *testing.T) {
	t.Parallel()
	exe := guardedProgram(t, failures, false)
	for kind, want := range []struct {
		code int
		out  string
	}{{0, "1\n"}, {0, "4\n"}, {native.ExitNoStack, ""}, {native.ExitNoMemory, ""}, {native.ExitNoStack, ""}, {native.ExitNoStack, ""}, {native.ExitNoStack, ""}} {
		out, err := output(t, exe, strconv.Itoa(kind))
		code, _ := exitCode(err)
		if code != want.code || code == 0 && out != want.out {
			t.Errorf("%d: %q, %v", kind, out, err)
		}
	}
}

// Programs that nobody thought of give what the interpreter gives, or else give
// up all that they have, whichever allocation fails. PROGRAMS and SEED are as for
// TestRandomPrograms.
func TestRandomGuarded(t *testing.T) {
	t.Parallel()
	count, first := 40, 1
	if n, err := strconv.Atoi(os.Getenv("PROGRAMS")); err == nil {
		count = n
	}
	if n, err := strconv.Atoi(os.Getenv("SEED")); err == nil {
		first = n
	}
	for i := range count {
		t.Run(strconv.Itoa(first+i), func(t *testing.T) {
			t.Parallel()
			failRandom(t, int64(first+i))
		})
	}
}

// unlike says what is wrong with a program that has an impl of f, if it does
// nothing that a proof would have ruled out. With tries, a coroutine runs it
// until one gets to the end. Of one that did not run, it says why.
func unlike(t *testing.T, exe, code string, xs []int64, tries bool, opts native.Options) (wrong string, ran bool) {
	return unlikeWith(t, exe, randomSpec, code, xs, tries, opts)
}

func unlikeWith(t *testing.T, exe, spec, code string, xs []int64, tries bool, opts native.Options) (wrong string, ran bool) {
	files := map[string]string{"a.sa": code, "spec.sa": spec}
	inner := "f"
	if tries {
		inner, files["a.sa"] = "inner", strings.Replace(code, "impl f(", "fn inner(", 1)+failing
	}
	prog, d := frontend.Load(&frontend.Package{Files: files, Shown: true}, std.Module)
	if d != nil {
		return d.Error(), false
	}
	value, err := interp.Run(prog, prog.Fn(inner), []*interp.Value{interp.ListValue(xs...)})
	if err != nil {
		return err.Error(), false
	}
	made, err := executable(prog, prog.Fn("f"), opts)
	if err != nil {
		return err.Error(), true
	}
	if err := install(exe, made); err != nil {
		t.Fatal(err)
	}
	var parts, args []string
	for _, p := range value.Parts {
		parts = append(parts, p.String())
	}
	for _, x := range xs {
		args = append(args, fmt.Sprint(x))
	}
	out, err := output(t, exe, args...)
	if want := strings.Join(parts, " "); err != nil || strings.TrimSpace(out) != want {
		return fmt.Sprintf("got %q, %v and not %q", out, err, want), true
	}
	return "", true
}

// leftOut counts the random programs that take more steps than the interpreter does, of which
// nothing is compared.
type leftOut struct{ atomic.Int32 }

// allowTooLong lets a few of so many programs be that, and the test fails if there are more.
func allowTooLong(t *testing.T, count int) *leftOut {
	out := &leftOut{}
	t.Cleanup(func() {
		if n := int(out.Load()); n > 2+count/10 {
			t.Errorf("%d of %d programs are too long for the interpreter, so the test says little", n, count)
		}
	})
	return out
}

// is takes what unlike gives.
func (l *leftOut) is(wrong string, ran bool) bool {
	if ran || wrong != "step budget exhausted" {
		return false
	}
	l.Add(1)
	return true
}

func failRandom(t *testing.T, seed int64) {
	r := rand.New(rand.NewSource(seed))
	var without []string
	for _, p := range ir.Passes {
		if r.Intn(4) == 0 {
			without = append(without, p)
		}
	}
	var xs []int64
	for range r.Intn(30) {
		xs = append(xs, r.Int63n(40)-9)
	}
	exe := filepath.Join(t.TempDir(), "f")
	opts := native.Options{CheckMemory: true, Starve: true, Target: tested(t), Without: without, Spills: spilled(seed)}
	wrong := func(code string) string {
		if says, ran := unlike(t, exe, code, xs, true, opts); ran {
			return says
		}
		return ""
	}
	code := randomProgram(r)
	if wrong(code) != "" {
		code = shorter(code, func(code string) bool { return wrong(code) != "" })
		t.Errorf("seed %d, without %v: %s\nf(%v)\n%s", seed, without, wrong(code), xs, code)
	}
}

const failing = `
impl f(xs: List[int]) -> List[int]:
    for _ in range(100000):
        t = spawn inner(xs)
        match t.result():
            case Ok(ys):
                return ys.clone()
            case Err(_):
                pass
    return [987654321]
`

// The table in a program says of each call what the compiler knew that the function holds
// there: the same steps with the same words in the same order. The lists in it share their
// ends, so each is put together again from its links, as mourn.sa goes through them.
func TestTableOfWhatCallsHold(t *testing.T) {
	t.Parallel()
	perProcessor := []string{Linux, LinuxX86}
	for name, c := range map[string]struct {
		code, spec, fn string
		targets        []string
		most           int // that some call holds at least
	}{
		"files over HTTPS": {filer, filerSpec, "f", perProcessor, 200},
		"WebSockets":       {talkers, "fn f(address: bytes, certificate: bytes, key: bytes) -> int:\n    ensure true\n", "f", perProcessor, 200},
		"small":            {guardedStart + guardedCode["choices"], "fn run(n: int) -> int:\n    ensure true\n", "run", Targets, 3},
	} {
		for _, target := range targets(t) {
			if !slices.Contains(c.targets, target) {
				continue
			}
			t.Run(name+" "+target, func(t *testing.T) {
				t.Parallel()
				prog, d := frontend.Load(&frontend.Package{Files: map[string]string{"a.sa": c.code, "spec.sa": c.spec}, Std: true, Shown: true}, std.Module)
				if d != nil {
					t.Fatal(d)
				}
				compile := arm64.Program
				if target == LinuxX86 {
					compile = x86.Program
				}
				var held native.Held
				m, err := compile(prog, prog.Fn(c.fn), native.Options{Target: target, Held: &held})
				if err != nil {
					t.Fatal(err)
				}
				word := func(at uint64) uint64 { return binary.LittleEndian.Uint64(m.Code[held.Table+8*int(at):]) }
				functions, calls := word(0), word(1)
				if calls != uint64(len(held.Calls)) || word(2) != uint64(held.Table) {
					t.Fatalf("the table has %d calls and says that it is at %d, not %d at %d", calls, word(2), len(held.Calls), held.Table)
				}
				most, steps := 0, 0
				for i, want := range held.Calls {
					at := 3 + 2*functions + 2*uint64(i)
					if word(at) != uint64(want.At) || i > 0 && want.At <= held.Calls[i-1].At {
						t.Fatalf("call %d returns to %d, not %d", i, word(at), want.At)
					}
					var got [][]uint64
					for link := word(at + 1); link != 0; {
						step, next := word(link)&0xffffffff, word(link)>>32
						got = append(got, stepAt(word, step))
						if next >= link {
							t.Fatalf("the link at %d goes on at %d", link, next)
						}
						link = next
					}
					if !slices.EqualFunc(got, want.Steps, slices.Equal) {
						t.Fatalf("the call that returns to %d holds %v, not %v", want.At, got, want.Steps)
					}
					most, steps = max(most, len(got)), steps+len(got)
				}
				if t.Logf("%d calls hold %d, at most %d", calls, steps, most); most < c.most {
					t.Errorf("no call holds more than %d, so this says little", most)
				}
			})
		}
	}
}

// stepAt reads the words of a step: what it is, the code that a release calls, and what it
// needs, of which some take two.
func stepAt(word func(uint64) uint64, at uint64) []uint64 {
	out := []uint64{word(at)}
	if out[0]&7 == 0 {
		out = append(out, word(at+1))
	}
	for range out[0] >> 12 & 4095 {
		w := word(at + uint64(len(out)))
		if out = append(out, w); w&7 >= 5 {
			out = append(out, word(at+uint64(len(out))))
		}
	}
	return out
}
