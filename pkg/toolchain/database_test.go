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
use std.database.sql
use std.database.sql.driver
use std.errors
use std.strconv
use std.time

type Fake(count: int, open: bool, left: int, proof said: List[driver.Step]):
    fn steps(self) -> List[driver.Step]:
        return self.said

struct Fake implements driver.Conn:
    count: int
    open: bool
    left: int
    proof said: List[driver.Step]

    fn connect(address: Bytes, ms: int) -> Result[Fake, driver.Problem]:
        if address != "here":
            return Err(driver.Lost(errors.UnknownHost))
        return Ok(Fake(0, false, 0, []))

    fn query(mut self, command: Bytes, args: List[driver.Value]) -> Result[List[Bytes], driver.Problem]:
        self.left = len(args)
        mut names: List[Bytes] = []
        names.push(command.own())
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

    fn exec(mut self, command: Bytes, args: List[driver.Value]) -> Result[driver.Done, driver.Problem]:
        done = self.ran(command)
        proof:
            self.said = self.said + [driver.Executed(command, args, done)]
        return done

    fn ran(mut self, command: Bytes) -> Result[driver.Done, driver.Problem]:
        ensure (result is Ok or driver.possible(result.why)) and self.said == old(self).said
        if command == "break":
            return Err(driver.Lost(errors.Closed))
        if command == "wrong":
            return Err(driver.Rejected("42601", "no such word"))
        if command == "deep":
            slept = time.sleep(deep(1000000000))
        if command == "slow":
            slept = time.sleep(20)
        if self.count < 1000000:
            self.count += 1
        return Ok(driver.Done(self.count, Some(1) if self.open else None))

    fn begin(mut self, level: driver.Level, readOnly: bool) -> Result[Nothing, driver.Problem]:
        self.open = true
        proof:
            self.said = self.said + [driver.Began(level, readOnly, Ok)]
        return Ok

    fn commit(mut self) -> Result[Nothing, driver.Problem]:
        self.open = false
        proof:
            self.said = self.said + [driver.Committed(Ok)]
        return Ok

    fn rollback(mut self) -> Result[Nothing, driver.Problem]:
        self.open = false
        proof:
            self.said = self.said + [driver.RolledBack(Ok)]
        return Ok

    fn reset(mut self) -> bool:
        self.left = 0
        return true

fn deep(n: int) -> int:
    ensure 0 <= result <= 1000000
    decreases n
    if n <= 0:
        return 0
    text = strconv.formatInt(n, 10)
    r = deep(n - 1)
    return r + 1 if len(text) > 3 and r < 1000 else r

fn told(r: Result[driver.Done, driver.Problem]) -> Bytes:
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
                    mut out = code.own()
                    out.push(' ')
                    return out
                case driver.Lost(_):
                    return "lost "

fn left(p: sql.Pool[Fake]) -> Bytes:
    ensure true
    match take p.session():
        case Ok(session):
            mut s = session
            begun = s.begin(driver.Serializable, false)
            r = s.exec("in", [])
            return told(r)
        case Err(_):
            return "none "

fn one(p: sql.Pool[Fake], command: Bytes) -> int:
    ensure true
    match p.exec(command, []):
        case Ok(d):
            return d.rows
        case Err(_):
            return 0

impl f(s: Bytes) -> Bytes:
    p: sql.Pool[Fake] = sql.Pool.new(s, sql.Limits(3, 300, 60000, 60000))
    mut out: Bytes = []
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
    match p.first("q", []):
        case Ok(row):
            out.append(" none " if row is None else " some ")
        case Err(_):
            pass
    # 12 coroutines share 3 connections.
    mut ts: List[Coroutine[int]] = []
    for i in range(12):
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
    for i in range(7):
        t = spawn one(p, "deep")
        match t.result():
            case Ok(_):
                out.push('?')
            case Err(_):
                out.push('!')
    out.append(told(p.exec("y", [])))
    a = p.session()
    b = p.session()
    c = p.session()
    out.append(told(p.exec("x", [])))
    return out
`

func TestDatabases(t *testing.T) {
	exe := program(t, fakeDriver, "fn f(s: Bytes) -> Bytes:\n    ensure true\n", "f")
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
