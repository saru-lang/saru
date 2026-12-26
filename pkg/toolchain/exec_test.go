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
use std::io
use std::os
use std::os::exec
use std::strings
use std::time

fn shell(line: bytes, input: bytes) -> Result[exec.Output, errors.Problem]:
    c = exec.command("sh", ["-c", line.clone(), "sh", "two words", ""])
    return exec.run(c, input)

fn code(out: Result[exec.Output, errors.Problem]) -> int:
    match out:
        case Err(_):
            return -1
        case Ok(o):
            match o.end:
                case Code(n):
                    return n
                case Signal(n):
                    return 1000 + n

fn says(out: Result[exec.Output, errors.Problem], end: int, data: bytes, problems: bytes) -> bool:
    if out is Err:
        return false
    return code(out) == end and out.value.data == data and out.value.problems == problems

fn many() -> int:
    out = shell("cat; exit 3", "some text")
    return code(out)

fn talks() -> Result[int, errors.Problem]:
    pCommand = exec.command("cat", [])
    mut p = try exec.start(pCommand, exec.Pipe, exec.Pipe, exec.Same)
    first = try p.look()
    if first is Some or p.input is None or p.output is None:
        return Ok(1)
    try p.input.value.write("one ")
    try p.input.value.write("two")
    p.closeInput()
    match p.takeOutput():
        case None:
            return Ok(1)
        case Some(out):
            mut from = out
            got = try io.readAll(mut from, 100)
            if got != "one two":
                return Ok(2)
    end = try p.wait()
    again = try p.wait()
    if end != exec.Code(0) or again != end:
        return Ok(3)
    try p.signal(9)
    sleeperCommand = exec.command("sleep", ["60"])
    mut sleeper = try exec.start(sleeperCommand, exec.Nowhere, exec.Nowhere, exec.Nowhere)
    try sleeper.signal(15)
    killed = try sleeper.wait()
    if killed != exec.Signal(15):
        return Ok(4)
    file = try os.create("out")
    writerCommand = exec.command("echo", ["hello"])
    mut writer = try exec.start(writerCommand, exec.Nowhere, exec.To(file.id), exec.Same)
    _ = try writer.wait()
    mut back = try os.open("out")
    told = try io.readAll(mut back, 100)
    if told != "hello\n":
        return Ok(5)
    return Ok(0)

# A program that has time, one that talks too long, one that closes its pipes and
# goes on, and one that takes no input.
fn limits() -> bool:
    ensure true
    quick = exec.runWithin(exec.command("cat", []), "some text", 10 * time.second)
    if not says(quick, 0, "some text", ""):
        return false
    for line in ["sleep 60", "exec >&- 2>&-; sleep 60", "while true; do echo; done"]:
        begun = time.ticks()
        late = exec.runWithin(exec.command("sh", ["-c", line.clone()]), "text", 100 * time.millisecond)
        took = time.ticks() - begun
        if late is Ok or late.why is not TimedOut or not 90 * time.millisecond <= took < 5 * time.second:
            return false
    none = exec.runWithin(exec.command("sleep", ["60"]), "", time.zero)
    return none is Err and none.why is TimedOut

impl f(s: bytes) -> int:
    cat = exec.command("cat", [])
    whole = exec.run(cat, s)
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
    unknown = exec.command("no such program", [])
    none = exec.run(unknown, "")
    if none is Ok or none.why != errors.NotFound:
        return 5
    halves = exec.command("echo", ["a\0b"])
    odd = exec.run(halves, "")
    if odd is Ok or odd.why != errors.Invalid:
        return 6
    place = exec.Command("sh", ["-c", "pwd; echo $WORD; echo $HOME"], "/", Some(["WORD=a b"]))
    there = exec.run(place, "")
    if not says(there, 0, "/\na b\n\n", ""):
        return 7
    given = shell("echo $SARU_WORD", "")
    if not says(given, 0, "given\n", ""):
        return 8
    known = exec.find("sh")
    directory = exec.find("/")
    nameless = exec.find("")
    if known is None or directory is Some or nameless is Some:
        return 9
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
