package toolchain

import (
	_ "embed"
	"os/exec"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/pkg/prover"
	"github.com/saru-lang/saru/pkg/verify"
	"github.com/saru-lang/saru/std"
)

const channelHead = `
type Job(id: int, share: int):
    invariant 0 <= self.share <= 100
type Ask(n: int, reply: Sender[int])
type Both(out: Sender[int], n: int)
fn feed(out: Sender[Job], n: int):
    for i in range(n):
        if out.send(Job(i, i % 101)) is Err:
            return
fn tally(inbox: Receiver[Job]) -> int:
    ensure 0 <= result <= 100
    mut most = 0
    for job in inbox:
        invariant 0 <= most <= 100
        if job.share > most:
            most = job.share
    return most
fn give(out: Sender[int]):
    r = out.send(1)
fn keep(take out: Sender[int]):
    r = out.send(1)
fn first(inbox: Receiver[int]) -> int:
    match inbox.receive():
        case Some(x):
            return x
        case None:
            return 0
`

// What channels can do, and what a receiver knows of the messages.
func TestRightChannelsAreProved(t *testing.T) {
	for name, code := range map[string]string{
		"a promise of the type": `
fn f(inbox: Receiver[Job]) -> int:
    ensure 0 <= result <= 100
    match inbox.receive():
        case Some(job):
            return job.share
        case None:
            return 0`,
		"a promise after a time": `
fn f(inbox: Receiver[Job], ms: int) -> int:
    require ms >= 0
    ensure 0 <= result <= 100
    match inbox.receive(ms):
        case Ok(job):
            return job.share
        case Err(why):
            return 1 if why is TimedOut else 2`,
		"workers": `
fn f(n: int) -> int:
    ensure 0 <= result <= 100
    out, inbox = channel[Job](16)
    a = start tally(inbox)
    b = start tally(inbox)
    feed(out, n)
    out.close()
    x = a.wait()
    y = b.wait()
    return x if x > y else y`,
		"an owner gives an end away": `
fn f():
    out, inbox = channel[int](0)
    t = start keep(out)
    x = first(inbox)`,
		"an answer": `
fn f(asks: Sender[Ask]) -> int:
    reply, answer = channel[int](1)
    if asks.send(Ask(3, reply)) is Err:
        return 0
    return first(answer)`,
		"ends in lists": `
fn f():
    mut outs: List[Sender[int]] = []
    for i in range(3):
        out, inbox = channel[int](1)
        outs.push(out)
    for i in range(len(outs)):
        give(outs[i])`,
	} {
		t.Run(name, func(t *testing.T) {
			if r := check(t, map[string]string{"a.sa": channelHead + code[1:] + "\n"}); !r.OK {
				t.Error(r.Diagnostics)
			}
		})
	}
}

func TestWrongChannelsAreRejected(t *testing.T) {
	for _, c := range []struct{ name, code, kind, says string }{
		{"a message that breaks the promise", `fn f(out: Sender[Job], n: int):
    r = out.send(Job(1, n)) #!`, "unproved", ""},
		{"a claim beyond the promise", `fn f(inbox: Receiver[Job]):
    for job in inbox:
        assert job.share < 100 #!`, "unproved", ""},
		{"no room", `fn f(n: int):
    out, inbox = channel[int](n) #!`, "unproved", "the room for messages is not negative"},
		{"a negative time", `fn f(inbox: Receiver[int], n: int):
    r = inbox.receive(n) #!`, "unproved", "the time to wait is not negative"},
		{"a negative time to send", `fn f(out: Sender[int], n: int):
    r = out.send(1, n) #!`, "unproved", "the time to wait is not negative"},
		{"a view as a message", `fn f(out: Sender[view List[int]]): #!
    pass`, "channel", "looks into memory"},
		{"a view in a message", `type Look(xs: view List[int])
fn f(out: Sender[Look]): #!
    pass`, "channel", "looks into memory"},
		{"a task as a message", `fn f(out: Sender[Task[int]]): #!
    pass`, "channel", "a task cannot be sent"},
		{"a receiver as a message", `fn f(out: Sender[Receiver[int]]): #!
    pass`, "channel", "a Receiver cannot be sent"},
		{"a receiver in a message", `type Box(r: Receiver[int])
fn f():
    out, inbox = channel[Box](1) #!`, "channel", "a Receiver cannot be sent"},
		{"a receiver in a list in a message", `type Box(rs: List[Receiver[int]])
fn f(out: Sender[Option[Box]]): #!
    pass`, "channel", "a Receiver cannot be sent"},
		{"another type", `fn f(out: Sender[int]):
    r = out.send("a") #!`, "type", ""},
		{"a method of the other end", `fn f(out: Sender[int]):
    r = out.receive() #!`, "unknown-name", "a Sender[int] has no method receive"},
		{"to close what is lent", `fn f(out: Sender[int]):
    out.close() #!`, "channel", "only lent"},
		{"to close a part", `fn f(take b: Both):
    b.out.close() #!`, "channel", "a part of something"},
		{"to send after close", `fn f():
    out, inbox = channel[int](1)
    out.close()
    r = out.send(1) #!`, "moved", ""},
		{"to close twice", `fn f():
    out, inbox = channel[int](1)
    out.close()
    out.close() #!`, "moved", ""},
		{"to close in one branch", `fn f(b: bool):
    out, inbox = channel[int](1)
    if b:
        out.close()
    r = out.send(1) #!`, "moved", ""},
		{"to use what was given away", `fn f():
    out, inbox = channel[int](1)
    keep(out)
    r = out.send(1) #!`, "moved", ""},
		{"to use a message after it was sent", `fn f(out: Sender[List[int]]) -> int:
    xs = [1, 2]
    r = out.send(xs)
    return len(xs) #!`, "moved", ""},
		{"to send what is lent", `fn f(out: Sender[List[int]], xs: List[int]):
    r = out.send(xs) #!`, "type", ""},
		{"a copy", `fn f(b: Both):
    c = b.clone() #!`, "channel", ""},
		{"to compare", `fn f(a: Sender[int], b: Sender[int]):
    c = a == b #!`, "channel", ""},
		{"an end as a result", `fn made() -> Receiver[int]:
    out, inbox = channel[int](1)
    return inbox
fn f():
    t = start made() #!`, "task", "make the channel here and pass an end"},
		{"a function without a name", `fn apply(g: fn(int) -> int) -> int:
    return g(1)
fn f(inbox: Receiver[int]) -> int:
    return apply(fn(x) = x + first(inbox)) #!`, "channel", ""},
		{"a loop that says when it ends", `fn f(inbox: Receiver[int]):
    for x in inbox: #!
        decreases 3
        pass`, "syntax", "no decreases line"},
		{"one name", `fn f():
    out = channel[int](1) #!`, "unknown-name", "no fn named channel"},
		{"no type", `fn f():
    out, inbox = channel(1) #!`, "syntax", "the type of its messages"},
	} {
		t.Run(c.name, func(t *testing.T) {
			code := channelHead + c.code + "\n"
			ds := check(t, map[string]string{"a.sa": code}).Diagnostics
			if len(ds) == 0 {
				t.Fatal("accepted")
			}
			line := 0
			for i, l := range strings.Split(code, "\n") {
				if strings.HasSuffix(l, "#!") {
					line = i + 1
				}
			}
			if d := ds[0]; d.Code != c.kind || !strings.Contains(d.Message, c.says) || d.Pos.Line != line {
				t.Errorf("got %v, not %s: %s at line %d", ds, c.kind, c.says, line)
			}
		})
	}
}

// Promises say nothing of channels.
func TestNoChannelsInPromises(t *testing.T) {
	for name, spec := range map[string]string{
		"a parameter": "fn f(out: Sender[int]):\n    ensure true",
		"a type":      "type Box(r: Receiver[int])",
	} {
		if check(t, map[string]string{"spec.sa": spec + "\n"}).OK {
			t.Errorf("%s: accepted", name)
		}
	}
}

// Nobody can make a Never, so whoever has one may conclude anything. But all
// that waits for one may wait for ever, or hear that there is none.
func TestChannelsProveNothing(t *testing.T) {
	const head = `
extern fn stops() -> int:
    ensure 1 == 2
    linux-arm64 = 1
type Never(n: int):
    invariant 1 == 2
type Fine(n: int):
    invariant self.n > 0
fn come(inbox: Receiver[Never]) -> Never:
    match inbox.receive():
        case Some(x):
            return x
        case None:
            return Never(stops())
fn rest(inbox: Receiver[Never]) -> int:
    ensure 1 == 2
    x = come(inbox)
    return x.n
fn hang(inbox: Receiver[Never]) -> int:
    ensure 1 == 2
    for i in range(9223372036854775807):
        match inbox.receive():
            case Some(x):
                return x.n
            case None:
                pass
    return 0
fn hear(inbox: Receiver[Never]) -> int:
    ensure result == 0
    for x in inbox:
        assert 1 == 2
    return 0
`
	prove := func(body string) bool {
		p := &frontend.Package{Std: true, Path: "std/odd", Files: map[string]string{"a.sa": head + "fn f(b: bool):\n    " + strings.ReplaceAll(body, "\n", "\n    ") + "\n"}}
		prog, d := frontend.Load(p, std.Module)
		if d != nil {
			t.Fatal(body, d)
		}
		for _, o := range verify.Obligations(prog, true) {
			if o.Fn == "f" && prover.Prove(o.Env, o.Sequent) == nil {
				return false
			}
		}
		return true
	}
	const opened = "out, inbox = channel[Never](1)\n"
	for _, body := range []string{
		opened + "assert 1 == 2",
		opened + "r = inbox.receive()\nassert 1 == 2",
		opened + "r = inbox.receive()\nassert r is Some",
		opened + "r = inbox.receive()\nassert r is None",
		opened + "r = inbox.receive(5)\nassert 1 == 2",
		opened + "r = inbox.receive(5)\nassert r is Ok",
		opened + "t = start hear(inbox)\nassert 1 == 2",
		opened + "t = start alone hear(inbox)\nassert 1 == 2",
		opened + "x = hear(inbox)\nassert 1 == 2",
		opened + "for x in inbox:\n    pass\nassert 1 == 2",
		opened + "r = inbox.receive()\nout.close()\ns = inbox.receive()\nassert r == s",
		"out, inbox = channel[int](1)\nr = out.send(5)\nassert r is Ok",
		"out, inbox = channel[int](1)\nr = out.send(5)\ns = inbox.receive()\nassert s is Some",
		"out, inbox = channel[int](1)\nother, last = channel[int](1)\nr = inbox.receive()\ns = last.receive()\nassert r == s",
		"out, inbox = channel[Fine](1)\nr = inbox.receive()\nassert r is Some",
	} {
		if prove(body) {
			t.Errorf("this is proved:\n%s", body)
		}
	}
	// hang is proved, for its loop is one that ends. A task for it says so only
	// when it was waited for.
	for _, body := range []string{
		opened + "t = start hang(inbox)\nassert 1 == 2",
		opened + "t = start alone hang(inbox)\nassert 1 == 2",
		opened + "mut ts = [start hang(inbox)]\nassert len(ts) == 1 and 1 == 2",
	} {
		if prove(body) {
			t.Errorf("a task that talks tells this before it ends:\n%s", body)
		}
	}
	if !prove("out, inbox = channel[Fine](1)\nmatch inbox.receive():\n    case Some(x):\n        assert x.n > 0\n    case None:\n        pass") {
		t.Error("a message keeps no promise")
	}
}

// chatter has channels of every shape. Kinds 0 to 2 have many at both ends, 3
// and 4 leave messages and senders behind, 5 and 6 are pipelines, 7 answers
// through channels in the messages, 8 and 9 have times that end at about the
// time at which a message comes, and 10 has ends in lists.
//
//go:embed testdata/chatter.sa
var chatter string

const chatterSpec = "fn talks(kind: int, n: int) -> int:\n    ensure true\n"

func program(t *testing.T, code, spec, fn string) string {
	t.Helper()
	target := tested(t)
	exe := filepath.Join(t.TempDir(), fn)
	for _, each := range Targets {
		if made := tasked(t, code, spec, fn, each); each == target {
			if err := writeProgram(exe, made); err != nil {
				t.Fatal(err)
			}
		}
	}
	return exe
}

// Races show seldom, so the same program runs many times.
func TestChatter(t *testing.T) {
	exe := program(t, chatter, chatterSpec, "talks")
	for _, c := range []struct{ kind, n, want string }{
		{"0", "20", "140"}, {"1", "20", "140"}, {"2", "101", "707"},
		{"3", "20", "1"}, {"4", "20", "1"},
		{"5", "20", "20"}, {"6", "20", "3"}, {"7", "20", "51"},
		{"8", "20", "1"}, {"9", "50", "1"}, {"10", "20", "6"}, {"10", "21", "5"},
	} {
		t.Run(c.kind+" "+c.n, func(t *testing.T) {
			for range 200 {
				if got, err := output(t, exe, c.kind, c.n); err != nil || strings.TrimSpace(got) != c.want {
					t.Fatalf("got %s, %v, not %s", got, err, c.want)
				}
			}
		})
	}
}

const silence = `
use std.time
fn sit(inbox: Receiver[int]) -> int:
    mut n = 0
    for x in inbox:
        n = x
    return n
fn late(out: Sender[int], ms: int) -> int:
    if ms > 0:
        z = time.sleep(ms)
    return 1 if out.send(7) is Ok else 0
fn busy(out: Sender[int]) -> int:
    mut n = 1
    for i in range(30000000):
        n = (n * 31 + i) % 1000003
    return 1 if out.send(7) is Ok else n
fn get(inbox: Receiver[int]) -> int:
    match inbox.receive():
        case Some(x):
            return x
        case None:
            return 0
impl silence(kind: int) -> int:
    out, inbox = channel[int](0)
    if kind == 0:
        return get(inbox)
    if kind == 1:
        return late(out, 0)
    if kind == 2:
        t = start sit(inbox)
        return t.wait()
    if kind == 3:
        t = start alone sit(inbox)
        return t.wait()
    if kind == 4:
        a = start sit(inbox)
        b = start sit(inbox)
        r = inbox.receive(20)
        return get(inbox)
    if kind == 5:
        t = start late(out, 30)
        return get(inbox)
    if kind == 6:
        t = start alone late(out, 30)
        return get(inbox)
    if kind == 7:
        t = start busy(out)
        return get(inbox)
    if kind == 8:
        t = start alone busy(out)
        return get(inbox)
    if kind == 9:
        return 7 if inbox.receive(30) is Err else 0
    if kind == 10:
        t = start alone get(inbox)
        return 7 if out.send(1) is Ok else 0
    if kind == 11:
        t = start late(out, 0)
        u = start alone late(out, 0)
        return get(inbox)
    t = start sit(inbox)
    z = time.sleep(30)
    out.close()
    return 7 + t.wait()
`

// A program in which every task waits says so and ends. One that a time, a
// thread or a computation will go on with does not.
func TestSilence(t *testing.T) {
	exe := program(t, silence, "fn silence(kind: int) -> int:\n    ensure true\n", "silence")
	for kind := range 13 {
		for range 40 {
			got, err := output(t, exe, strconv.Itoa(kind))
			if kind < 5 {
				if e, ok := err.(*exec.ExitError); !ok || e.ExitCode() != 7 || got != "every task waits, and nothing can wake one\n" {
					t.Fatalf("%d gives %q, %v", kind, got, err)
				}
			} else if err != nil || got != "7\n" {
				t.Fatalf("%d gives %q, %v", kind, got, err)
			}
		}
	}
}

const lonely = `
type Letter(back: Sender[List[int]], text: Bytes)

fn told(inbox: Receiver[List[int]]) -> int:
    match inbox.receive(1):
        case Ok(xs):
            return len(xs)
        case Err(why):
            return 0

impl lonely(n: int) -> int:
    out, inbox = channel[Letter](5)
    mut sum = 0
    for i in range(n):
        reply, back = channel[List[int]](1)
        first = reply.send([i, i, i], 0)
        sent = out.send(Letter(reply, "never read".own()), 0)
        got = told(back)
        none = told(back)
        if 0 <= sum <= 1000000 and 0 <= got <= 3 and none == 0:
            sum += got
    return sum
`

// A channel in a program that starts no task. Waiting with a limit may still
// bring in another thread, and what nobody receives is freed.
func TestChannelsWithoutTasks(t *testing.T) {
	exe := program(t, lonely, "fn lonely(n: int) -> int:\n    ensure true\n", "lonely")
	for range 100 {
		if got, err := output(t, exe, "20"); err != nil || got != "60\n" {
			t.Fatalf("got %q, %v", got, err)
		}
	}
}

// A channel is closed when all twins of an end are given up, and not before.
func TestTwins(t *testing.T) {
	const code = `
fn told(r: Result[Nothing, errors.Problem]) -> int:
    return 1 if r is Ok else 2

fn next(inbox: Receiver[int]) -> int:
    match inbox.receive():
        case Some(x):
            return x
        case None:
            return 3

impl twins(n: int) -> int:
    out, inbox = channel[int](4)
    other = out.twin()
    out.close()
    a = told(other.send(n))
    late = inbox.twin()
    inbox.close()
    b = next(late)
    other.close()
    c = next(late)
    more, last = channel[int](4)
    copy = last.twin()
    last.close()
    d = told(more.send(n))
    copy.close()
    e = told(more.send(n))
    if 0 <= b < 10:
        return a * 10000 + b * 1000 + c * 100 + d * 10 + e
    return 0
`
	exe := program(t, "use std.errors\n"+code, "fn twins(n: int) -> int:\n    ensure true\n", "twins")
	if got, err := output(t, exe, "7"); err != nil || got != "17312\n" {
		t.Fatalf("got %q, %v", got, err)
	}
}

// Only a program that makes a channel has any of their code.
func TestNoChannelNoCode(t *testing.T) {
	const quiet = "fn half(n: int) -> int:\n    return n // 2\nimpl run(n: int) -> int:\n    t = start half(n)\n    return t.wait()\n"
	const loud = quiet + "fn unused():\n    out, inbox = channel[int](1)\n    r = out.send(1)\n"
	const spec = "fn run(n: int) -> int:\n    ensure true\n"
	for _, each := range Targets {
		if string(tasked(t, quiet, spec, "run", each)) != string(tasked(t, loud, spec, "run", each)) {
			t.Errorf("a channel that nobody makes is in the program for %s", each)
		}
	}
}

// Which worker finds a weak key first changes from run to run, and nothing else.
func TestKeys(t *testing.T) {
	prog, d := frontend.Load(&frontend.Package{Files: load(t, "../../examples/keys")}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	target := tested(t)
	code, err := executable(prog, prog.Fn("audit"), native.Options{CheckMemory: true, Target: target})
	if err != nil {
		t.Fatal(err)
	}
	exe := filepath.Join(t.TempDir(), "keys")
	if err := writeProgram(exe, code); err != nil {
		t.Fatal(err)
	}
	for range 100 {
		got, err := output(t, exe, "1000", "3", "1009", "35", "97", "1000001", "999999999986", "1018081")
		lines := strings.Split(strings.TrimSpace(got), "\n")
		slices.Sort(lines)
		if err != nil || strings.Join(lines, "; ") != "1000001 = 101 * 9901; 35 = 5 * 7; 999999999986 = 2 * 499999999993" {
			t.Fatalf("got %q, %v", got, err)
		}
	}
}
