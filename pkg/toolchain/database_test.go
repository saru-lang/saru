package toolchain

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// A driver whose database is nothing but the number of commands that a
// connection has had, so that the answers tell which connection was used.
const fakeDriver = `
use std::database::sql
use std::database::sql::driver
use std::errors
use std::strconv
use std::time

type Fake(count: int, open: bool, left: int, ghost said: List[driver.Step]) implements driver.Connection:
    fn steps(self) -> List[driver.Step]:
        return self.said

impl Fake:
    count: int
    open: bool
    left: int
    ghost said: List[driver.Step]

    fn connect(address: bytes, limit: time.Duration) -> Result[Fake, driver.Problem]:
        if address != "here":
            return Err(driver.Lost(errors.UnknownHost, None))
        return Ok(Fake(0, false, 0, []))

    fn query(mut self, command: string, args: List[driver.Value]) -> Result[List[bytes], driver.Problem]:
        self.left = len(args)
        mut names: List[bytes] = []
        names.push(command.clone().intoBytes())
        proof:
            self.said = self.said + [driver.Queried(command, args, Ok(names))]
        return Ok(names)

    fn next(mut self, mut row: List[driver.Value]) -> Result[bool, driver.Problem]:
        row.clear()
        if self.left <= 0:
            proof:
                self.said = self.said + [driver.Stepped(row, Ok(false))]
            return Ok(false)
        row.push(driver.Integer(self.left))
        self.left -= 1
        proof:
            self.said = self.said + [driver.Stepped(row, Ok(true))]
        return Ok(true)

    fn finish(mut self) -> Result[Void, driver.Problem]:
        self.left = 0
        proof:
            self.said = self.said + [driver.Finished(Ok)]
        return Ok

    fn exec(mut self, command: string, args: List[driver.Value]) -> Result[driver.Changes, driver.Problem]:
        done = self.ran(command)
        proof:
            self.said = self.said + [driver.Executed(command, args, done)]
        return done

    fn ran(mut self, command: string) -> Result[driver.Changes, driver.Problem]:
        ensure (result is Ok or result.why.isPossible()) and self.said == old(self).said
        if command == "break":
            return Err(driver.Lost(errors.Closed, None))
        if command == "wrong":
            return Err(driver.Rejected("42601", "no such word"))
        if command == "deep":
            _ = time.sleep(deep(1000000000) * time.millisecond)
        if command == "slow":
            _ = time.sleep(20 * time.millisecond)
        if self.count < 1000000:
            self.count += 1
        return Ok(driver.Changes(self.count, Some(1) if self.open else None))

    fn begin(mut self, level: driver.Level, readOnly: bool) -> Result[Void, driver.Problem]:
        self.open = true
        proof:
            self.said = self.said + [driver.Began(level, readOnly, Ok)]
        return Ok

    fn commit(mut self) -> Result[Void, driver.Problem]:
        self.open = false
        proof:
            self.said = self.said + [driver.Committed(Ok)]
        return Ok

    fn rollback(mut self) -> Result[Void, driver.Problem]:
        self.open = false
        proof:
            self.said = self.said + [driver.RolledBack(Ok)]
        return Ok

    fn reset(mut self) -> bool:
        self.left = 0
        return true

    fn isAlive(mut self) -> bool:
        return true

    fn close(mut self):
        self.left = 0

fn deep(n: int) -> int:
    ensure 0 <= result <= 1000000
    decreases n
    if n <= 0:
        return 0
    text = strconv.formatInt(n, 10)
    r = deep(n - 1)
    return r + 1 if text.countBytes() > 3 and r < 1000 else r

fn told(r: Result[driver.Changes, driver.Problem]) -> bytes:
    ensure true
    match r:
        case Ok(d):
            mut out = strconv.formatInt(d.rows, 10)
            if d.key is Some:
                out.push('t')
            out.push(' ')
            return out
        case Err(why):
            match why:
                case driver.Busy:
                    return "busy "
                case driver.Rejected(code, _):
                    mut out = code.clone()
                    out.push(' ')
                    return out
                case driver.Lost(_, _):
                    return "lost "

fn left(p: sql.Pool[Fake]) -> bytes:
    ensure true
    match take p.session():
        case Ok(session):
            mut s = session
            _ = s.begin(driver.Serializable, false)
            r = s.exec("in", [])
            return told(r)
        case Err(_):
            return "none "

fn one(p: sql.Pool[Fake], command: string) -> int:
    ensure true
    match p.exec(command, []):
        case Ok(d):
            return d.rows
        case Err(_):
            return 0

impl f(s: bytes) -> bytes:
    p: sql.Pool[Fake] = sql.Pool.new(s, sql.Limits(3, 300 * time.millisecond, 300 * time.millisecond, time.minute, time.minute))
    mut out: bytes = []
    out.append(told(p.exec("a", [])))
    out.append(told(p.exec("b", [])))
    out.append(told(p.exec("wrong", [])))
    out.append(told(p.exec("c", [])))
    out.append(told(p.exec("break", [])))
    out.append(told(p.exec("d", [])))
    out.append(left(p))
    out.append(told(p.exec("e", [])))
    match p.rows("q", [driver.Null, driver.Null, driver.Null], 2):
        case Ok(rows):
            out.append(strconv.formatInt(len(rows), 10))
        case Err(_):
            pass
    match p.firstRow("q", []):
        case Ok(row):
            out.append(" none " if row is None else " some ")
        case Err(_):
            pass
    # 12 coroutines share 3 connections.
    mut ts: List[Coroutine[int]] = []
    for _ in range(12):
        ts.push(spawn one(p, "slow"))
    mut fresh = 0
    mut done = 0
    while len(ts) > 0:
        decreases len(ts)
        n = ts.pop().wait()
        if n == 1 and fresh < 100:
            fresh += 1
        if n > 0 and done < 100:
            done += 1
    out.append(strconv.formatInt(fresh, 10))
    out.push('/')
    out.append(strconv.formatInt(done, 10))
    out.push(' ')
    # Coroutines that fail in the middle of a command leave their places to
    # others.
    for _ in range(7):
        t = spawn one(p, "deep")
        match t.result():
            case Ok(_):
                out.push('?')
            case Err(_):
                out.push('!')
    out.append(told(p.exec("y", [])))
    _ = p.session()
    _ = p.session()
    _ = p.session()
    out.append(told(p.exec("x", [])))
    return out
`

func TestDatabases(t *testing.T) {
	t.Parallel()
	exe := program(t, fakeDriver, "fn f(s: bytes) -> bytes:\n    ensure true\n", "f")
	for address, want := range map[string]string{
		// Of the three connections one was there before the coroutines.
		"here":  "1 2 42601 3 lost 1 2t 3 2 none 2/12 !!!!!!!1 busy ",
		"there": "lost lost lost lost lost lost none lost 0/0 ???????lost lost ",
	} {
		file := filepath.Join(t.TempDir(), "in")
		if err := os.WriteFile(file, []byte(address), 0o644); err != nil {
			t.Fatal(err)
		}
		if got, err := output(t, exe, file); err != nil || strings.TrimSuffix(got, "\n") != want {
			t.Errorf("%s: got %q, %v", address, got, err)
		}
	}
}

// A driver that writes what it is asked, whose database does what the commands
// say: it refuses a command after so many rows, closes the connection, or does not
// commit.
const wordyDriver = `
use std::database::sql
use std::database::sql::driver
use std::errors
use std::os
use std::time

type Wordy(rows: int, wrong: bool, gone: bool, open: bool, ghost said: List[driver.Step]) implements driver.Connection:
    fn steps(self) -> List[driver.Step]:
        return self.said

impl Wordy:
    rows: int
    wrong: bool
    gone: bool
    open: bool
    ghost said: List[driver.Step]

    fn connect(address: bytes, limit: time.Duration) -> Result[Wordy, driver.Problem]:
        say(f"connect({limit.text()})")
        return Ok(Wordy(0, false, false, false, []))

    fn query(mut self, command: string, args: List[driver.Value]) -> Result[List[bytes], driver.Problem]:
        say(command)
        self.rows = 2
        self.wrong = command == "refused"
        r: Result[List[bytes], driver.Problem] = Ok([])
        proof:
            self.said = self.said + [driver.Queried(command, args, r)]
        return r

    fn next(mut self, mut row: List[driver.Value]) -> Result[bool, driver.Problem]:
        row.clear()
        r = self.following()
        proof:
            self.said = self.said + [driver.Stepped(row, r)]
        return r

    fn following(mut self) -> Result[bool, driver.Problem]:
        ensure (result is Ok or result.why.isPossible()) and self.said == old(self).said
        if self.rows > 0:
            self.rows -= 1
            return Ok(true)
        try self.ended()
        return Ok(false)

    fn ended(mut self) -> Result[Void, driver.Problem]:
        ensure (result is Ok or result.why.isPossible()) and self.said == old(self).said
        self.rows = 0
        if self.wrong:
            self.wrong = false
            return Err(driver.Rejected("23503", "no such row"))
        return Ok

    fn finish(mut self) -> Result[Void, driver.Problem]:
        say("finish")
        r = self.ended()
        proof:
            self.said = self.said + [driver.Finished(r)]
        return r

    fn exec(mut self, command: string, args: List[driver.Value]) -> Result[driver.Changes, driver.Problem]:
        say(command)
        self.gone = self.gone or command == "leave"
        r: Result[driver.Changes, driver.Problem] = Ok(driver.Changes(0, None))
        proof:
            self.said = self.said + [driver.Executed(command, args, r)]
        return r

    fn begin(mut self, level: driver.Level, readOnly: bool) -> Result[Void, driver.Problem]:
        self.open = true
        r: Result[Void, driver.Problem] = Ok
        proof:
            self.said = self.said + [driver.Began(level, readOnly, r)]
        return r

    fn commit(mut self) -> Result[Void, driver.Problem]:
        say("commit")
        self.open = false
        r: Result[Void, driver.Problem] = Err(driver.Rejected("40001", "try again"))
        proof:
            self.said = self.said + [driver.Committed(r)]
        return r

    # The first one leaves the transaction open.
    fn rollback(mut self) -> Result[Void, driver.Problem]:
        say("rollback")
        r: Result[Void, driver.Problem] = Err(driver.Rejected("XX000", "not now"))
        proof:
            self.said = self.said + [driver.RolledBack(r)]
        return r

    fn reset(mut self) -> bool:
        say("reset")
        return not self.open

    fn isAlive(mut self) -> bool:
        say("alive?")
        return not self.gone

    fn close(mut self):
        say("close")

fn say(text: bytes):
    _ = os.output().write(f"{text} ")

fn code[T](r: Result[T, driver.Problem]) -> bytes:
    match r:
        case Ok(_):
            return "ok"
        case Err(driver.Rejected(code, _)):
            return code.clone()
        case Err(driver.Lost(_, _)):
            return "lost"
        case Err(driver.Busy):
            return "busy"

fn part(name: bytes):
    say(f"\n{name}:")

impl f(s: bytes) -> bytes:
    p: sql.Pool[Wordy] = sql.Pool.new(s, sql.Limits(1, 20 * time.millisecond, 7 * time.second, time.minute, time.minute))
    part("ok")
    say(code(p.firstRow("good", [])))
    say(code(p.rows("good", [], 9)))
    part("refused")
    say(code(p.firstRow("refused", [])))
    say(code(p.rows("refused", [], 1)))
    say(code(p.rows("refused", [], 2)))
    say(code(p.rows("refused", [], 3)))
    say(code(p.rows("refused", [], 0)))
    part("records")
    records(p)
    part("commit")
    transaction(p, true)
    part("gone")
    say(code(p.exec("leave", [])))
    say(code(p.exec("again", [])))
    part("rollback")
    transaction(p, false)
    part("busy")
    held = p.session()
    say(code(p.exec("never", [])))
    say(code(held))
    part("end")
    return ""

type One(n: int) implements sql.Coded

fn records(p: sql.Pool[Wordy]):
    match take p.session():
        case Ok(session):
            mut s = session
            found = s.records[Wordy, One]("refused", [], 0)
            match found:
                case Err(sql.Failed(driver.Rejected(code, _))):
                    say(code)
                case _:
                    say("another answer")
        case Err(_):
            say("no session")

fn transaction(p: sql.Pool[Wordy], keep: bool):
    match take p.session():
        case Ok(session):
            mut s = session
            _ = s.begin(driver.Default, false)
            if keep:
                done = s.commit()
                say(code(done))
        case Err(why):
            r: Result[Void, driver.Problem] = Err(why)
            say(code(r))
`

// An answer counts as a success only if the database has said so at its end, a
// connection is used again as long as it is good, and each one hears goodbye.
func TestWhatADriverIsAsked(t *testing.T) {
	t.Parallel()
	exe := program(t, wordyDriver, "fn f(s: bytes) -> bytes:\n    ensure true\n", "f")
	file := filepath.Join(t.TempDir(), "in")
	if err := os.WriteFile(file, nil, 0o644); err != nil {
		t.Fatal(err)
	}
	got, err := output(t, exe, file)
	want := `
ok: connect(7s) good finish reset ok alive? good reset ok
refused: alive? refused finish reset 23503 alive? refused finish reset 23503 alive? refused finish reset 23503 alive? refused reset 23503 alive? refused finish reset 23503
records: alive? refused finish 23503 reset
commit: alive? commit 40001 reset
gone: alive? leave reset ok alive? close connect(7s) again reset ok
rollback: alive? rollback reset close
busy: connect(7s) busy ok
end: reset close`
	if got = strings.TrimSpace(strings.ReplaceAll(got, " \n", "\n")); err != nil || got != strings.TrimSpace(want) {
		t.Errorf("got %s\n%v", got, err)
	}
}
