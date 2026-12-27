package toolchain

import (
	"os/exec"
	"strings"
	"testing"
)

// Locks of parts of files, between two Files of one program and against SQLite.
const locks = `use std::errors
use std::fs
use std::os::process
use std::time

fn code(r: Result[int, errors.Problem]) -> int:
    match r:
        case Ok(n):
            return n
        case Err(_):
            return 100

fn timedOut(r: Result[Void, errors.Problem]) -> bool:
    return r is Err and r.why is errors.TimedOut

fn basic() -> Result[int, errors.Problem]:
    a = try fs.openToEdit("a")
    b = try fs.openToEdit("a")
    if a.lock(0, 10, fs.Shared, time.zero) is Err:
        return Ok(1)
    if b.lock(0, 10, fs.Shared, time.zero) is Err:
        return Ok(2)
    started0 = time.monotonic()
    r0 = b.lock(0, 10, fs.Exclusive, time.zero)
    elapsed0 = time.monotonic() - started0
    if not timedOut(r0):
        return Ok(3)
    if elapsed0 > 100 * time.millisecond:
        return Ok(4)
    started1 = time.monotonic()
    r1 = b.lock(0, 10, fs.Exclusive, 200 * time.millisecond)
    elapsed1 = time.monotonic() - started1
    if not timedOut(r1):
        return Ok(5)
    if elapsed1 < 200 * time.millisecond or elapsed1 > 5 * time.second:
        return Ok(6)
    if a.lock(20, 10, fs.Exclusive, time.zero) is Err:
        return Ok(7)
    if not timedOut(b.lock(20, 10, fs.Exclusive, time.zero)):
        return Ok(8)
    if b.lock(30, 10, fs.Exclusive, time.zero) is Err:
        return Ok(9)
    if a.unlock(20, 10) is Err:
        return Ok(10)
    if b.lock(20, 10, fs.Exclusive, time.zero) is Err:
        return Ok(11)
    c = try fs.openToEdit("c")
    if c.lock(0, 10, fs.Shared, time.zero) is Err:
        return Ok(12)
    if c.lock(0, 10, fs.Exclusive, time.zero) is Err:
        return Ok(13)
    s1 = try fs.openToEdit("s")
    s2 = try fs.openToEdit("s")
    if s1.lock(0, 10, fs.Shared, time.zero) is Err:
        return Ok(14)
    if s2.lock(0, 10, fs.Shared, time.zero) is Err:
        return Ok(15)
    if not timedOut(s1.lock(0, 10, fs.Exclusive, time.zero)):
        return Ok(16)
    if s2.unlock(0, 10) is Err:
        return Ok(17)
    if s1.lock(0, 10, fs.Exclusive, time.zero) is Err:
        return Ok(18)
    e = try fs.openToEdit("e")
    if e.lock(100, 5, fs.Exclusive, time.zero) is Err:
        return Ok(19)
    f = try fs.openToEdit("e")
    if not timedOut(f.lock(100, 5, fs.Exclusive, time.zero)):
        return Ok(20)
    if f.lock(105, 5, fs.Exclusive, time.zero) is Err:
        return Ok(21)
    if e.unlock(101, 2) is Err:
        return Ok(22)
    if f.lock(101, 2, fs.Exclusive, time.zero) is Err:
        return Ok(23)
    if not timedOut(f.lock(100, 1, fs.Exclusive, time.zero)):
        return Ok(24)
    return Ok(0)

fn release(move f: fs.File, ms: int) -> int:
    _ = time.sleep(ms * time.millisecond)
    _ = f.unlock(0, 10)
    return 0

fn handoff() -> Result[int, errors.Problem]:
    a = try fs.openToEdit("h")
    b = try fs.openToEdit("h")
    if a.lock(0, 10, fs.Exclusive, time.zero) is Err:
        return Ok(1)
    t = spawn release(a, 50)
    started = time.monotonic()
    r = b.lock(0, 10, fs.Exclusive, time.second)
    elapsed = time.monotonic() - started
    _ = t.wait()
    if r is Err:
        return Ok(2)
    if elapsed < 20 * time.millisecond or elapsed >= time.second:
        return Ok(3)
    return Ok(0)

fn lockAndLeave(path: bytes, start: int, count: int) -> Result[Void, errors.Problem]:
    f = try fs.openToEdit(path)
    return f.lock(start, count, fs.Exclusive, time.zero)

fn lifetime() -> Result[int, errors.Problem]:
    if lockAndLeave("d", 0, 10) is Err:
        return Ok(1)
    g = try fs.openToEdit("d")
    if g.lock(0, 10, fs.Exclusive, time.zero) is Err:
        return Ok(2)
    h = try fs.openToEdit("g")
    if h.lock(0, 10, fs.Exclusive, time.zero) is Err:
        return Ok(3)
    if lockAndLeave("g", 20, 10) is Err:
        return Ok(4)
    probe = try fs.openToEdit("g")
    if not timedOut(probe.lock(0, 10, fs.Exclusive, time.zero)):
        return Ok(5)
    if probe.lock(20, 10, fs.Exclusive, time.zero) is Err:
        return Ok(6)
    return Ok(0)

fn failed(out: process.Output) -> bool:
    match out.end:
        case Code(n):
            return n != 0
        case Signal(_):
            return true

fn says(out: process.Output, text: bytes) -> bool:
    return out.data.contains(text) or out.errorOutput.contains(text)

fn writerBlocks() -> Result[int, errors.Problem]:
    f = try fs.openToEdit("db")
    if f.lock(0x40000000, 1, fs.Exclusive, time.zero) is Err:
        return Ok(1)
    if f.lock(0x40000001, 1, fs.Exclusive, time.zero) is Err:
        return Ok(2)
    if f.lock(0x40000002, 510, fs.Exclusive, time.zero) is Err:
        return Ok(3)
    read = try process.command("sqlite3", ["db", "SELECT * FROM t"]).run("")
    if not failed(read) or not says(read, "database is locked"):
        return Ok(4)
    return Ok(0)

fn sharedAllowsRead() -> Result[int, errors.Problem]:
    f = try fs.openToEdit("db")
    if f.lock(0x40000002, 510, fs.Shared, time.zero) is Err:
        return Ok(1)
    read = try process.command("sqlite3", ["db", "SELECT * FROM t"]).run("")
    if failed(read) or not says(read, "1"):
        return Ok(2)
    write = try process.command("sqlite3", ["db", "INSERT INTO t VALUES (2)"]).run("")
    if not failed(write) or not says(write, "locked"):
        return Ok(3)
    return Ok(0)

fn sqliteBlocks() -> Result[int, errors.Problem]:
    mut p = try process.command("sqlite3", ["db"]).start(process.Pipe, process.Pipe, process.Nowhere)
    if p.input is None or p.output is None:
        return Ok(1)
    try p.input.value.write("BEGIN EXCLUSIVE;\nSELECT 1;\n")
    mut answer: bytes = []
    n = try p.output.value.read(mut answer, 100)
    if n <= 0 or not answer.contains("1"):
        return Ok(2)
    f = try fs.openToEdit("db")
    if not timedOut(f.lock(0x40000002, 510, fs.Shared, time.zero)):
        return Ok(3)
    try p.input.value.write("COMMIT;\n")
    p.closeInput()
    end = try p.wait()
    if end != process.Code(0):
        return Ok(4)
    if f.lock(0x40000002, 510, fs.Shared, time.zero) is Err:
        return Ok(5)
    return Ok(0)

fn sqlite() -> Result[int, errors.Problem]:
    a = try writerBlocks()
    if a != 0:
        return Ok(10 + a)
    b = try sharedAllowsRead()
    if b != 0:
        return Ok(20 + b)
    c = try sqliteBlocks()
    if c != 0:
        return Ok(30 + c)
    return Ok(0)

impl f(kind: int) -> int:
    if kind == 0:
        return code(basic())
    if kind == 1:
        return code(handoff())
    if kind == 2:
        return code(lifetime())
    return code(sqlite())
`

func TestFileLocks(t *testing.T) {
	exe := program(t, locks, "fn f(kind: int) -> int:\n    ensure true\n", "f")
	t.Run("two files", func(t *testing.T) {
		t.Chdir(t.TempDir())
		if out, err := output(t, exe, "0"); err != nil || strings.TrimSpace(out) != "0" {
			t.Fatalf("check %s, %v", out, err)
		}
	})
	t.Run("handoff", func(t *testing.T) {
		t.Chdir(t.TempDir())
		for range 20 {
			if out, err := output(t, exe, "1"); err != nil || strings.TrimSpace(out) != "0" {
				t.Fatalf("check %s, %v", out, err)
			}
		}
	})
	t.Run("lifetime", func(t *testing.T) {
		t.Chdir(t.TempDir())
		if out, err := output(t, exe, "2"); err != nil || strings.TrimSpace(out) != "0" {
			t.Fatalf("check %s, %v", out, err)
		}
	})
	t.Run("sqlite", func(t *testing.T) {
		if _, err := exec.LookPath("sqlite3"); err != nil {
			t.Skip("there is no sqlite3 to test locks against")
		}
		t.Chdir(t.TempDir())
		cmd := exec.Command("sqlite3", "db", "CREATE TABLE t(x); INSERT INTO t VALUES (1);")
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("making the database: %s, %v", out, err)
		}
		if out, err := output(t, exe, "3"); err != nil || strings.TrimSpace(out) != "0" {
			t.Fatalf("check %s, %v", out, err)
		}
	})
}
