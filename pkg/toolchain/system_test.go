package toolchain

import (
	"errors"
	"net"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"sync/atomic"
	"syscall"
	"testing"
	"time"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/pkg/prover"
	"github.com/saru-lang/saru/pkg/verify"
	"github.com/saru-lang/saru/std"
)

// calls uses each function of std::internal::syscall and gives 0, or the number of the
// first check that fails.
const calls = `
use std::internal::syscall
type Checks(n: int, failed: int)
fn same(mut c: Checks, got: int, want: int):
    n = c.n + 1 if c.n < 1000 else 1000
    c.n = n
    if got != want and c.failed == 0:
        c.failed = n * 1000000 + got % 1000000 if got >= 0 else 0 - n * 1000000 - (0 - got) % 1000000
fn holds(mut c: Checks, ok: bool):
    same(mut c, 1 if ok else 0, 1)
fn sizeOf(path: bytes) -> int:
    require len(path) > 0 and path[len(path) - 1] == 0
    file = syscall.openTo(path, 0, 0)
    if file < 0:
        return file
    n = syscall.length(file)
    _ = syscall.close(file)
    return n
fn files() -> int:
    mut c = Checks(0, 0)
    same(mut c, sizeOf("none\0"), -2)
    same(mut c, syscall.makeDirectory("d\0", 0o777), 0)
    same(mut c, syscall.makeDirectory("d\0", 0o777), -17)
    file = syscall.openTo("d/f\0", 1, 384)
    holds(mut c, file > 2)
    same(mut c, syscall.write(file, "hello world"), 11)
    same(mut c, syscall.write(file, ""), 0)
    same(mut c, syscall.length(file), 11)
    same(mut c, syscall.mode(file), 33152)
    same(mut c, syscall.permit(file, 416), 0)
    same(mut c, syscall.mode(file), 33184)
    mut got: bytes = []
    got.reserve(100)
    r1 = syscall.read(file, mut got, syscall.most)
    same(mut c, r1, -9)
    same(mut c, syscall.truncate(file, 5), 0)
    same(mut c, syscall.truncate(file, -5), -22)
    same(mut c, syscall.length(file), 5)
    holds(mut c, syscall.sync(file) >= 0)
    holds(mut c, syscall.order(file) >= 0)
    same(mut c, syscall.close(file), 0)
    same(mut c, syscall.close(file), -9)
    same(mut c, syscall.write(file, "a"), -9)
    same(mut c, syscall.length(file), -9)
    same(mut c, syscall.mode(file), -9)
    more = syscall.openTo("d/f\0", 2, 384)
    same(mut c, syscall.put(more, " there"), 0)
    same(mut c, syscall.close(more), 0)
    again = syscall.open("d/f\0")
    r2 = syscall.read(again, mut got, syscall.most)
    same(mut c, r2, 11)
    holds(mut c, got == "hello there")
    r3 = syscall.read(again, mut got, syscall.most)
    same(mut c, r3, 0)
    r4 = syscall.readAt(again, mut got, syscall.most, 6)
    same(mut c, r4, 5)
    holds(mut c, got == "hello therethere")
    r5 = syscall.readAt(again, mut got, syscall.most, 11)
    same(mut c, r5, 0)
    some = syscall.readAt(again, mut got, 3, 6)
    same(mut c, some, 3)
    holds(mut c, got == "hello theretherethe")
    nothing = syscall.readAt(again, mut got, 0, 6)
    same(mut c, nothing, 0)
    same(mut c, syscall.put(again, "!"), 0)
    same(mut c, syscall.length(again), 12)
    holds(mut c, not syscall.isTerminal(again) and syscall.window(again) == syscall.Window(0, 0))
    same(mut c, syscall.close(again), 0)
    fresh = syscall.open("d/new\0")
    same(mut c, syscall.mode(fresh), 33152)
    same(mut c, syscall.close(fresh), 0)
    same(mut c, syscall.rename("d/new\0", "d/g\0"), 0)
    same(mut c, syscall.rename("d/new\0", "d/g\0"), -2)
    same(mut c, syscall.removeDirectory("d\0"), -66)
    same(mut c, sizeOf("d/f/f\0"), -20)
    mut long: bytes = []
    for _ in range(300):
        long.push(97)
    same(mut c, sizeOf(syscall.ended(long).value), -63)
    directory = syscall.openTo("d\0", 0, 0)
    mut names: bytes = []
    names.reserve(8192)
    mut count = 0
    for _ in range(10):
        n = syscall.entries(directory, mut names)
        if n <= 0:
            same(mut c, n, 0)
            break
    mut at = 0
    for _ in range(100):
        invariant 0 <= at
        if at + 24 > len(names):
            break
        kind = names[at + syscall.entryKind()]
        count += 100 if kind == 4 else 1 if kind == 8 else 1000
        at += names[at + 16] + 256 * names[at + 17]
    same(mut c, count, 202)
    same(mut c, syscall.close(directory), 0)

    same(mut c, syscall.symlink("f\0", "d/link\0"), 0)
    same(mut c, syscall.symlink("f\0", "d/link\0"), -17)
    same(mut c, sizeOf("d/link\0"), 12)
    got.clear()
    r6 = syscall.readLink("d/link\0", mut got)
    same(mut c, r6, 1)
    holds(mut c, got == "f")
    r7 = syscall.readLink("d/f\0", mut got)
    same(mut c, r7, -22)
    same(mut c, syscall.symlink("round\0", "d/round\0"), 0)
    same(mut c, sizeOf("d/round\0"), -62)
    same(mut c, syscall.setChanged("d/f\0", 1234567890, 123456789), 0)
    same(mut c, syscall.setChanged("none\0", 0, 0), -2)
    about = syscall.about("d/f\0", false)
    same(mut c, about.error, 0)
    same(mut c, about.mode, 33184)
    same(mut c, about.length, 12)
    holds(mut c, about.changed == 1234567890 and about.nanos == 123456789)
    same(mut c, syscall.about("none\0", true).error, -2)
    same(mut c, syscall.about("d/link\0", false).mode // 4096, 10)
    follows = syscall.about("d/link\0", true)
    holds(mut c, follows.device == about.device and follows.number == about.number and about.number != 0)
    holds(mut c, syscall.about("d\0", true).number != about.number)
    same(mut c, syscall.permitAt("d/f\0", 384), 0)
    same(mut c, syscall.about("d/link\0", true).mode, 33152)
    same(mut c, syscall.link("d/f\0", "d/other\0"), 0)
    same(mut c, syscall.link("d/f\0", "d/other\0"), -17)
    holds(mut c, syscall.about("d/other\0", false).number == about.number)
    same(mut c, syscall.remove("d/other\0"), 0)
    same(mut c, syscall.openTo("d/f\0", 3, 384), -17)
    both = syscall.openTo("d/both\0", 3, 384)
    same(mut c, syscall.put(both, "abcdef"), 0)
    same(mut c, syscall.writeAt(both, "XY", 2), 2)
    same(mut c, syscall.seek(both, 1), 1)
    got.clear()
    _ = syscall.read(both, mut got, 4)
    holds(mut c, got == "bXYe")
    same(mut c, syscall.aboutOpen(both).length, 6)
    same(mut c, syscall.close(both), 0)
    same(mut c, syscall.aboutOpen(both).error, -9)
    changing = syscall.openTo("d/both\0", 4, 384)
    same(mut c, syscall.write(changing, "Z"), 1)
    got.clear()
    _ = syscall.readAt(changing, mut got, 100, 0)
    holds(mut c, got == "ZbXYef")
    same(mut c, syscall.close(changing), 0)
    same(mut c, syscall.remove("d/both\0"), 0)
    first = syscall.openTo("d/f\0", 4, 384)
    second = syscall.openTo("d/f\0", 4, 384)
    holds(mut c, first > 2 and second > 2)
    same(mut c, syscall.lock(first, 0, 0, 4), 0)
    same(mut c, syscall.lock(second, 0, 0, 4), 0)
    same(mut c, syscall.lock(second, 1, 0, 4), -35)
    same(mut c, syscall.lock(second, 1, 4, 4), 0)
    same(mut c, syscall.lock(second, 2, 0, 4), 0)
    same(mut c, syscall.lock(first, 2, 0, 4), 0)
    same(mut c, syscall.lock(second, 2, 4, 4), 0)
    same(mut c, syscall.lock(first, 1, 100, 4), 0)
    same(mut c, syscall.lock(second, 1, 100, 4), -35)
    same(mut c, syscall.lock(first, 2, 100, 4), 0)
    same(mut c, syscall.lock(first, 1, 0, 4), 0)
    same(mut c, syscall.close(first), 0)
    same(mut c, syscall.lock(second, 1, 0, 4), 0)
    same(mut c, syscall.lock(second, 2, 0, 4), 0)
    same(mut c, syscall.close(second), 0)
    mut start: bytes = "in "
    startDone = syscall.directory(mut start)
    same(mut c, startDone, 0)
    holds(mut c, start[:4] == "in /")
    same(mut c, syscall.enter("d\0"), 0)
    same(mut c, sizeOf("f\0"), 12)
    mut inner: bytes = "in "
    innerDone = syscall.directory(mut inner)
    same(mut c, innerDone, 0)
    start.append("/d")
    holds(mut c, inner == start)
    same(mut c, syscall.enter("..\0"), 0)
    same(mut c, syscall.enter("none\0"), -2)
    mut path: bytes = []
    pathDone = syscall.programPath(mut path)
    same(mut c, pathDone, 0)
    path.push(0)
    holds(mut c, syscall.isProgram(path))
    mut host: bytes = []
    hostDone = syscall.hostName(mut host)
    same(mut c, hostDone, 0)
    holds(mut c, len(host) > 0)
    holds(mut c, syscall.user() < 100000 and syscall.group() < 100000)
    same(mut c, syscall.remove("d/link\0"), 0)
    same(mut c, syscall.remove("d/round\0"), 0)
    same(mut c, syscall.remove("d/g\0"), 0)
    same(mut c, syscall.remove("d/g\0"), -2)

    mut ends: List[int] = []
    r8 = syscall.pipe(mut ends)
    same(mut c, r8, 0)
    same(mut c, len(ends), 2)
    if len(ends) == 2:
        holds(mut c, syscall.blocks(ends[0]))
        holds(mut c, not syscall.ready(ends[0], 0, 0))
        holds(mut c, syscall.ready(ends[1], 1, 0))
        same(mut c, syscall.write(ends[1], "ab"), 2)
        holds(mut c, syscall.ready(ends[0], 0, 0))
        got.clear()
        r9 = syscall.read(ends[0], mut got, syscall.most)
        same(mut c, r9, 2)
        holds(mut c, got == "ab")
        same(mut c, syscall.patience(ends[0]), -38)
        same(mut c, syscall.close(ends[1]), 0)
        r10 = syscall.read(ends[0], mut got, syscall.most)
        same(mut c, r10, 0)
        same(mut c, syscall.close(ends[0]), 0)
    return c.failed
fn connections(port: int, closed: int) -> int:
    require 0 <= port < 65536 and 0 <= closed < 65536
    mut c = Checks(0, 0)
    same(mut c, syscall.connect([127, 0, 0, 1], closed, 0, 5), -61)
    listener = syscall.serveAt(syscall.place([127, 0, 0, 1], port), false)
    holds(mut c, listener > 2)
    same(mut c, syscall.serveAt(syscall.place([127, 0, 0, 1], port), false), -48)
    same(mut c, syscall.accept(listener), -35)
    same(mut c, syscall.accept(99), -9)
    queue = syscall.queue()
    same(mut c, syscall.watch(queue, listener, 0), 0)
    same(mut c, syscall.watch(queue, 99, 0), -9)
    mut events: List[int] = []
    for _ in range(64):
        events.push(7)
    r11 = syscall.wait(queue, mut events, 0)
    same(mut c, r11, 0)
    r12 = syscall.wait(queue, mut events, 30000000)
    same(mut c, r12, 0)
    near = syscall.connect([127, 0, 0, 1], port, 0, 1)
    holds(mut c, near > 2)
    r13 = syscall.wait(queue, mut events, -1)
    same(mut c, r13, 1)
    same(mut c, events[0], listener)
    same(mut c, events[1], 0)
    far = syscall.accept(listener)
    holds(mut c, far > 2)
    holds(mut c, not syscall.blocks(far) and not syscall.blocks(listener))
    same(mut c, syscall.patience(near), 1000000000)
    same(mut c, syscall.patience(far), 0)
    same(mut c, syscall.outcome(near), 0)
    same(mut c, syscall.watch(queue, far, 0), 0)
    r14 = syscall.wait(queue, mut events, 0)
    same(mut c, r14, 0)
    mut got: bytes = []
    got.reserve(10)
    r15 = syscall.read(far, mut got, syscall.most)
    same(mut c, r15, -35)
    r16 = syscall.read(near, mut got, syscall.most)
    same(mut c, r16, -35)
    same(mut c, syscall.write(near, "hello"), 5)
    r17 = syscall.wait(queue, mut events, 10000000000)
    same(mut c, r17, 1)
    same(mut c, events[0], far)
    same(mut c, events[1], 0)
    r18 = syscall.read(far, mut got, syscall.most)
    same(mut c, r18, 5)
    holds(mut c, got == "hello")
    mut much: bytes = []
    for i in range(1000000):
        much.push(i % 251)
    mut sent = 0
    mut last = 0
    mut refused = 0
    # The system still moves what it took to the other side, which makes room.
    for _ in range(1000):
        last = syscall.write(far, much)
        if last >= 0:
            sent = sent + last if sent < 1000000000 else 0
            refused = 0
        else:
            refused = refused + 1 if refused < 20 else 20
            if refused == 20:
                break
            _ = syscall.sleep(5)
    same(mut c, last, -35)
    holds(mut c, not syscall.ready(far, 1, 0))
    same(mut c, syscall.watch(queue, far, 1), 0)
    r19 = syscall.wait(queue, mut events, 0)
    same(mut c, r19, 0)
    mut taken = 0
    for _ in range(100000):
        if taken >= sent:
            break
        mut part: bytes = []
        part.reserve(65536)
        n = syscall.read(near, mut part, syscall.most)
        if n <= 0:
            break
        taken = taken + n if taken < 1000000000 else 0
    same(mut c, taken, sent)
    r20 = syscall.wait(queue, mut events, 10000000000)
    same(mut c, r20, 1)
    same(mut c, events[0], far)
    same(mut c, events[1], 1)
    r21 = syscall.wait(queue, mut events, 0)
    same(mut c, r21, 0)
    same(mut c, syscall.close(near), 0)
    r22 = syscall.wait(queue, mut events, 10000000000)
    same(mut c, r22, 1)
    r23 = syscall.read(far, mut got, syscall.most)
    same(mut c, r23, 0)
    for _ in range(100):
        last = syscall.write(far, "more")
        if last < 0:
            break
        _ = syscall.sleep(1000000)
    same(mut c, last, -32)
    same(mut c, syscall.close(far), 0)
    waiting = syscall.beginConnect([127, 0, 0, 1], closed, 0, 5)
    if waiting >= 0:
        holds(mut c, syscall.ready(waiting, 1, 1000000000))
        same(mut c, syscall.outcome(waiting), -61)
        same(mut c, syscall.close(waiting), 0)
    else:
        same(mut c, waiting, -61)
    six = syscall.connect([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], closed, 0, 5)
    holds(mut c, six < 0)
    datagrams = syscall.connect([127, 0, 0, 1], closed, 1, 5)
    holds(mut c, datagrams > 2)
    same(mut c, syscall.close(datagrams), 0)
    return c.failed
fn others() -> int:
    mut c = Checks(0, 0)
    same(mut c, syscall.sleep(20000000), 0)
    holds(mut c, 1700000000000000000 < syscall.now() and syscall.now() < 5000000000000000000)
    mut drawn: bytes = []
    syscall.random(mut drawn, 300)
    holds(mut c, len(drawn) == 300 and drawn[:16] != drawn[16:32] and drawn[:16] != drawn[284:])
    holds(mut c, not syscall.ready(-1, 0, 0))
    mut out: bytes = []
    found = syscall.resolve("localhost\0", mut out)
    if found == syscall.noLibrary:
        same(mut c, len(out), 0)
        return c.failed
    same(mut c, found, 0)
    same(mut c, len(out) % 17, 0)
    mut seen = false
    for i in range(len(out) // 17):
        if out[17 * i] == 4 and out[17 * i + 1] == 127 and out[17 * i + 4] == 1:
            seen = true
    holds(mut c, seen)
    r24 = syscall.resolve("no such host\0", mut out)
    same(mut c, r24, -68)
    return c.failed
# A shell writes to a pipe where it runs, what its variable has and what it is
# given, and ends with a code. Another one is ended by a signal.
fn programs() -> int:
    mut c = Checks(0, 0)
    mut ends: List[int] = []
    same(mut c, syscall.makeDirectory("in\0", 0o777), 0)
    first = syscall.pipe(mut ends)
    same(mut c, first, 0)
    second = syscall.pipe(mut ends)
    same(mut c, second, 0)
    if len(ends) != 4:
        return c.failed
    args: List[bytes] = ["sh", "-c", "basename \"$(pwd)\"; echo $WORD $#; cat; exit 3", "", "a b"]
    shell = syscall.start("/bin/sh\0", args, ["WORD=hello", "PATH=/usr/bin:/bin"], "in", [ends[0], ends[3], 2])
    holds(mut c, shell > 0)
    same(mut c, syscall.close(ends[0]), 0)
    same(mut c, syscall.close(ends[3]), 0)
    same(mut c, syscall.endedProgram(shell, false), syscall.running)
    same(mut c, syscall.put(ends[1], "from here"), 0)
    same(mut c, syscall.close(ends[1]), 0)
    mut got: bytes = []
    got.reserve(100)
    read = syscall.readAll(ends[2], mut got, 0)
    same(mut c, read, 0)
    holds(mut c, got == "in\nhello 1\nfrom here")
    same(mut c, syscall.close(ends[2]), 0)
    same(mut c, syscall.endedProgram(shell, true), 3)
    same(mut c, syscall.endedProgram(shell, true), -10)
    sleeper = syscall.start("/bin/sleep\0", ["sleep", "20"], [], "", [0, 1, 2])
    holds(mut c, sleeper > 0)
    if sleeper > 0:
        same(mut c, syscall.signal(sleeper, 15), 0)
    same(mut c, syscall.endedProgram(sleeper, true), 256 + 15)
    same(mut c, syscall.start("/none\0", ["none"], [], "", [0, 1, 2]), -2)
    same(mut c, syscall.start("/bin/sh\0", ["sh"], [], "none", [0, 1, 2]), -2)
    same(mut c, syscall.start("/bin/sh\0", ["sh"], [], "", [0, 1, 999]), -9)
    holds(mut c, syscall.program() > 1)
    mut all1: bytes = []
    known = syscall.variables(mut all1)
    same(mut c, known, 0)
    holds(mut c, len(all1) > 10 and all1[len(all1) - 1] == 0)
    mut word = 0
    for i in range(len(all1)):
        if i + 13 <= len(all1):
            if all1[i:i + 13] == "\0SARU_WORD=x\0":
                word += 1
    same(mut c, word, 1)
    return c.failed
impl calls(kind: int, port: int, closed: int) -> int:
    if kind == 0:
        return files()
    if kind == 1:
        return connections(port % 65536, closed % 65536) if port >= 0 and closed >= 0 else 0
    if kind == 2:
        return others()
    if kind == 4:
        return programs()
    nap = spawn others()
    a = files()
    b = connections(port % 65536, closed % 65536) if port >= 0 and closed >= 0 else 0
    c = nap.wait()
    return a if a != 0 else b if b != 0 else c
`

// ports has the next one to try. Systems give those above 32767 to whoever asks for any,
// and two runs at a time begin at different places.
var ports atomic.Int32

func init() { ports.Store(int32(os.Getpid() % 12000)) }

// freePort gives a port that no other test gets. It never listens there itself: a
// program that another test starts at that moment has a copy of the listener until
// it runs, and for so long the system takes connections that nobody answers and
// then resets them, as if the server under test had done so.
func freePort(t *testing.T) string {
	t.Helper()
	for range 12000 {
		port := strconv.Itoa(20000 + int(ports.Add(1))%12000)
		c, err := net.Dial("tcp", "127.0.0.1:"+port)
		if errors.Is(err, syscall.ECONNREFUSED) {
			return port
		}
		if err == nil {
			c.Close()
		}
	}
	t.Fatal("no port is free")
	return ""
}

func TestSystem(t *testing.T) {
	t.Parallel()
	target := tested(t)
	// Without coroutines and with them, where some functions have another in
	// their place.
	plain := strings.Replace(calls, "nap = spawn others()", "nap = others()", 1)
	plain = strings.Replace(plain, "c = nap.wait()", "c = nap", 1)
	for name, source := range map[string]string{"plain": plain, "coroutines": calls} {
		t.Run(name, func(t *testing.T) {
			exe := filepath.Join(t.TempDir(), "calls")
			files := map[string]string{"a.sa": source, "spec.sa": "fn calls(kind: int, port: int, closed: int) -> int:\n    ensure true\n"}
			prog, d := frontend.Load(&frontend.Package{Files: files, Std: true, Shown: true}, std.Module)
			if d != nil {
				t.Fatal(d)
			}
			for _, each := range targets(t) {
				code, err := executable(prog, prog.Fn("calls"), native.Options{CheckMemory: true, Target: each})
				if err != nil {
					t.Fatal(err)
				}
				if each != target {
					continue
				}
				if err := writeProgram(exe, code); err != nil {
					t.Fatal(err)
				}
			}
			for kind, what := range []string{"files", "connections", "others", "all", "programs"} {
				// How long the program waits at least. The clock of the system
				// may be set meanwhile, so the program cannot tell.
				least := []time.Duration{0, 1030, 20, 1030, 0}[kind] * time.Millisecond
				begin := time.Now()
				dir := t.TempDir()
				cmd := exec.Command(exe, strconv.Itoa(kind), freePort(t), freePort(t))
				cmd.Env = append(os.Environ(), "SARU_WORD=x", "SARU_END=y")
				cmd.Dir = dir
				out, err := cmd.CombinedOutput()
				if err != nil || string(out) != "0\n" {
					t.Errorf("%s: check and result %q, %v", what, out, err)
				}
				if took := time.Since(begin); took < least {
					t.Errorf("%s: took %v, but waits %v", what, took, least)
				}
				if kind == 0 {
					about, err := os.Stat(filepath.Join(dir, "d/f"))
					if err != nil || !about.ModTime().Equal(time.Unix(1234567890, 123456789)) {
						t.Errorf("the times of a file: %v, %v", about, err)
					}
				}
			}
		})
	}
}

// A declaration says how each target is reached, in one form.
func TestDeclarations(t *testing.T) {
	t.Parallel()
	load := func(source string) (*core.Program, *core.Diagnostic) {
		files := map[string]string{"a.sa": source, "spec.sa": "fn main(n: int) -> int:\n    ensure true\n"}
		return frontend.Load(&frontend.Package{Std: true, Path: "std/odd", Files: files}, std.Module)
	}
	const use = "impl main(n: int) -> int:\n    return n\n"
	for name, c := range map[string]struct{ source, want string }{
		"no target":           {"extern fn f() -> int\n", "f does not say how it is reached"},
		"an unknown target":   {"extern fn f() -> int:\n    plan9-arm64 = 3\n", "there is no target plan9-arm64"},
		"a target twice":      {"extern fn f() -> int:\n    linux-arm64 = 3\n    linux-arm64 = 4\n", "f says twice"},
		"no number":           {"extern fn f() -> int:\n    linux-arm64 = true\n", "the number of a system call stands here"},
		"no symbol":           {"extern fn f() -> int:\n    macos-arm64 = \"a b\"\n", "the number of a system call stands here"},
		"a large number":      {"extern fn f() -> int:\n    linux-arm64 = 65536\n", "the number of a system call stands here"},
		"too many values":     {"extern fn f(a: int, b: int, c: int, d: int, e: int, mut g: bytes, h: int) -> int:\n    linux-arm64 = 3\n", "f passes 7 values"},
		"a list of lists":     {"extern fn f(a: List[bytes]) -> int:\n    linux-arm64 = 3\n", "the system cannot take a"},
		"a list to add to":    {"extern fn f(mut a: List[int]) -> int:\n    linux-arm64 = 3\n", "the system cannot take a"},
		"two lists to add to": {"extern fn f(mut a: bytes, n: int, mut b: bytes, m: int) -> int:\n    linux-arm64 = 3\n", "the system cannot take b"},
		"no number of bytes":  {"extern fn f(mut a: bytes, b: bytes) -> int:\n    linux-arm64 = 3\n", "after a stands an int"},
		"a bool":              {"extern fn f(a: bool) -> int:\n    linux-arm64 = 3\n", "the system cannot take a"},
		"a list as a result":  {"extern fn f() -> bytes:\n    linux-arm64 = 3\n", "the result of f has to be an int"},
		"types":               {"extern fn f[T](a: int) -> int:\n    linux-arm64 = 3\n", "the system, which knows no types"},
		"a library on Linux":  {"extern fn f() -> int:\n    linux-arm64 = \"f\" in \"/lib/f.so\"\n", "a program for linux-arm64 uses no dynamic library"},
		"a short path":        {"extern fn f() -> int:\n    macos-arm64 = \"f\" in \"f.dylib\"\n", "after in stands the path"},
		"no path":             {"extern fn f() -> int:\n    macos-arm64 = \"f\" in f\n", "after in stands the path"},
		"nine numbers":        {"extern fn f(a: int, b: int, c: int, d: int, e: int, g: int, h: int, i: int, j: int, x: f64):\n    macos-arm64 = \"f\" in \"/f\"\n", "passes 1 f64 and 9 other values"},
		"a text of a library": {"extern fn f() -> bytes:\n    macos-arm64 = \"f\" in \"/f\"\n", "f gives a number, an f64, a bool, a record of up to four f64 or nothing"},
		"to add to a library": {"extern fn f(mut a: bytes, n: int):\n    macos-arm64 = \"f\" in \"/f\"\n", "a library cannot take a"},
		"another constant":    {"extern const windows\n", "linux, x86, channels, guards, libraries are the only constants"},
		"the constant twice":  {"extern const linux\nextern const linux\n", "linux, x86, channels, guards, libraries are the only constants"},
	} {
		_, d := load(c.source + use)
		if d == nil || !strings.Contains(d.Error(), c.want) {
			t.Errorf("%s: %v", name, d)
		}
	}

	// What a system lacks is found when a program is built for it, and only if
	// the program can get there.
	const lacks = "extern const linux\nextern fn sysOnly() -> int:\n    macos-arm64 = 20\n"
	for name, c := range map[string]struct {
		source string
		fails  bool
	}{
		"used":            {lacks + "impl main(n: int) -> int:\n    return sysOnly()\n", true},
		"unused":          {lacks + use, false},
		"on the other":    {lacks + "impl main(n: int) -> int:\n    return n if linux else sysOnly()\n", false},
		"after returning": {lacks + "impl main(n: int) -> int:\n    if linux:\n        return n\n    return sysOnly()\n", false},
		"after a choice":  {lacks + "impl main(n: int) -> int:\n    if linux:\n        return n if n > 0 else 1\n    return sysOnly()\n", false},
		"on this one":     {lacks + "impl main(n: int) -> int:\n    if linux:\n        return sysOnly()\n    return n\n", true},
	} {
		prog, d := load(c.source)
		if d != nil {
			t.Fatal(name, d)
		}
		if _, err := executable(prog, prog.Fn("main"), native.Options{Target: Linux}); (err != nil) != c.fails || err != nil && !strings.Contains(err.Error(), "says nothing of that system") {
			t.Errorf("%s: %v", name, err)
		}
		if _, err := executable(prog, prog.Fn("main"), native.Options{Target: MacOS}); err != nil && name != "on this one" {
			t.Errorf("%s: %v", name, err)
		}
	}

	// Both answers of the constant are proved.
	for name, body := range map[string]string{"linux": "1 if linux else 2", "macOS": "2 if linux else 1"} {
		files := map[string]string{"a.sa": "extern const linux\nfn f() -> int:\n    ensure result == 2\n    return " + body + "\n", "spec.sa": "fn main(n: int) -> int:\n    ensure true\n", "b.sa": use}
		prog, d := frontend.Load(&frontend.Package{Std: true, Path: "std/odd", Files: files}, std.Module)
		if d != nil {
			t.Fatal(d)
		}
		if checked(prog) {
			t.Errorf("what is wrong on %s alone is proved", name)
		}
	}

	// The packages of users reach nothing of it.
	for name, source := range map[string]string{
		"a function": "extern fn f() -> int:\n    linux-arm64 = 3\n",
		"a slow one": "extern slow fn f() -> int:\n    linux-arm64 = 3\n",
		"a constant": "extern const linux\n",
	} {
		_, d := frontend.Load(&frontend.Package{Files: map[string]string{"a.sa": source + use, "spec.sa": "fn main(n: int) -> int:\n    ensure true\n"}}, std.Module)
		if d == nil || d.Code != "extern" || !strings.Contains(d.Error(), "only the standard library reaches the operating system") {
			t.Errorf("%s: %v", name, d)
		}
	}
}

// checked says whether all of f is proved.
func checked(prog *core.Program) bool {
	for _, o := range verify.Obligations(prog, true) {
		if o.Fn == "f" && prover.Prove(o.Env, o.Sequent) == nil {
			return false
		}
	}
	return true
}
