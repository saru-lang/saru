package toolchain

import (
	"bytes"
	"math/rand"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// others starts programs that each Unix has. It gives 0, or the number of the
// first check that fails.
const others = `use std::errors
use std::fs
use std::io
use std::os::process
use std::time

fn shell(line: bytes, input: bytes) -> Result[process.Output, errors.Problem]:
    c = process.command("sh", ["-c", line.clone(), "sh", "two words", ""])
    return c.run(input)

fn code(out: Result[process.Output, errors.Problem]) -> int:
    match out:
        case Err(_):
            return -1
        case Ok(o):
            match o.status:
                case Code(n):
                    return n
                case Signal(n):
                    return 1000 + n

fn says(out: Result[process.Output, errors.Problem], end: int, data: bytes, problems: bytes) -> bool:
    if out is Err:
        return false
    return code(out) == end and out.value.stdout == data and out.value.stderr == problems

fn many() -> int:
    out = shell("cat; exit 3", "some text")
    return code(out)

fn talks() -> Result[int, errors.Problem]:
    pCommand = process.command("cat", [])
    mut p = try pCommand.start(process.Pipe, process.Pipe, process.Inherit)
    first = try p.poll()
    if first is Some or p.stdin is None or p.stdout is None:
        return Ok(1)
    try p.stdin.value.write("one ")
    try p.stdin.value.write("two")
    p.closeStdin()
    match p.takeStdout():
        case None:
            return Ok(1)
        case Some(out):
            mut from = out
            got = try io.readAll(mut from, 100)
            if got != "one two":
                return Ok(2)
    end = try p.wait()
    again = try p.wait()
    if end != process.Code(0) or again != end:
        return Ok(3)
    try p.signal(9)
    sleeperCommand = process.command("sleep", ["60"])
    mut sleeper = try sleeperCommand.start(process.Null, process.Null, process.Null)
    try sleeper.signal(15)
    killed = try sleeper.wait()
    if killed != process.Signal(15):
        return Ok(4)
    file = try fs.create("out")
    writerCommand = process.command("echo", ["hello"])
    mut writer = try writerCommand.start(process.Null, process.File(file.id), process.Inherit)
    _ = try writer.wait()
    mut back = try fs.open("out")
    told = try io.readAll(mut back, 100)
    if told != "hello\n":
        return Ok(5)
    return Ok(0)

# A program that has time, one that talks too long, one that closes its pipes and
# goes on, and one that takes no input.
fn limits() -> bool:
    ensure true
    quick = process.command("cat", []).run("some text", Some(10 * time.second))
    if not says(quick, 0, "some text", ""):
        return false
    for line in ["sleep 60", "exec >&- 2>&-; sleep 60", "while true; do echo; done"]:
        begun = time.monotonic()
        late = process.command("sh", ["-c", line.clone()]).run("text", Some(100 * time.millisecond))
        took = time.monotonic() - begun
        if late is Ok or late.why is not TimedOut or not 90 * time.millisecond <= took < 5 * time.second:
            return false
    none = process.command("sleep", ["60"]).run("", Some(time.zero))
    return none is Err and none.why is TimedOut

impl f(s: bytes) -> int:
    cat = process.command("cat", [])
    whole = cat.run(s)
    if not says(whole, 0, s, ""):
        return 1
    both = shell("cat >&2; echo \"$1:$2:$#\"; exit 7", s)
    if not says(both, 7, "two words::2\n", s):
        return 2
    killed = shell("kill -9 $$", "")
    if not says(killed, 1009, "", ""):
        return 3
    # A program may end without reading what it is given.
    quick = shell("exit 0", s)
    if not says(quick, 0, "", ""):
        return 4
    unknown = process.command("no such program", [])
    none = unknown.run()
    if none is Ok or none.why != errors.NotFound:
        return 5
    halves = process.command("echo", ["a\0b"])
    odd = halves.run()
    if odd is Ok or odd.why != errors.Invalid:
        return 6
    place = process.Command("sh", ["-c", "pwd; echo $WORD; echo $HOME"], "/", Some(["WORD=a b"]))
    there = place.run()
    if not says(there, 0, "/\na b\n\n", ""):
        return 7
    given = shell("echo $SARU_WORD", "")
    if not says(given, 0, "given\n", ""):
        return 8
    known = process.find("sh")
    directory = process.find("/")
    nameless = process.find("")
    if known is None or directory is Some or nameless is Some:
        return 9
    linked = process.command("./linked", ["-c", "exit 6"]).run()
    if code(linked) != 6:
        return 40
    match talks():
        case Err(_):
            return 10
        case Ok(n):
            if n > 0:
                return 10 + n
    mut jobs: List[Coroutine[int]] = []
    for _ in range(30):
        jobs.push(spawn many())
    while len(jobs) > 0:
        decreases len(jobs)
        n = jobs.pop().wait()
        if n != 3:
            return 20
    if not limits():
        return 30
    # Each program and each end of a pipe was given back.
    for _ in range(400):
        if many() != 3:
            return 21
    return 0
`

func TestOtherPrograms(t *testing.T) {
	data := make([]byte, 3_000_000)
	rand.New(rand.NewSource(1)).Read(data)
	exe := program(t, others, "fn f(s: bytes) -> int:\n    ensure true\n", "f")
	t.Chdir(t.TempDir())
	t.Setenv("SARU_WORD", "given")
	if err := os.Symlink("/bin/sh", "linked"); err != nil {
		t.Fatal(err)
	}
	for _, given := range [][]byte{bytes.Repeat([]byte("x"), 10), data} {
		file := filepath.Join(t.TempDir(), "in")
		if err := os.WriteFile(file, given, 0o644); err != nil {
			t.Fatal(err)
		}
		// With so few files, none can be left open.
		if out, err := output(t, "sh", "-c", `ulimit -n 250; exec "$0" "$1"`, exe, file); err != nil || strings.TrimSpace(out) != "0" {
			t.Fatalf("%d bytes: check %s fails, %v", len(given), out, err)
		}
	}
}
