package toolchain

import (
	"path/filepath"
	"testing"
)

// A driver for a database and a number, which are stored in another way than
// their types say.
const (
	fakeSpec = `use std::database::sql::driver

type Fake(ghost said: List[driver.Step]) implements driver.Conn:
    pub fn steps(self) -> List[driver.Step]:
        return self.said
`
	fakeImpl = `use std::database::sql::driver
use std::time

pub impl Fake:
    left: int
    ghost said: List[driver.Step]

    represents Fake(self.said)

    pub impl connect(address: bytes, limit: time.Duration) -> Result[Fake, driver.Problem]:
        return Ok(Fake(0, []))

    pub impl query(mut self, command: bytes, args: List[driver.Value]) -> Result[List[bytes], driver.Problem]:
        r: Result[List[bytes], driver.Problem] = Ok([])
        proof:
            self.said = self.said + [driver.Queried(command, args, r)]
        return r

    pub impl next(mut self, mut row: List[driver.Value]) -> Result[bool, driver.Problem]:
        row.clear()
        r: Result[bool, driver.Problem] = Ok(false)
        proof:
            self.said = self.said + [driver.Stepped(row, r)]
        return r

    pub impl finish(mut self) -> Result[Void, driver.Problem]:
        r: Result[Void, driver.Problem] = Ok
        proof:
            self.said = self.said + [driver.Finished(r)]
        return r

    pub impl exec(mut self, command: bytes, args: List[driver.Value]) -> Result[driver.Done, driver.Problem]:
        r: Result[driver.Done, driver.Problem] = Ok(driver.Done(1, None))
        proof:
            self.said = self.said + [driver.Executed(command, args, r)]
        return r

    pub impl begin(mut self, level: driver.Level, readOnly: bool) -> Result[Void, driver.Problem]:
        r: Result[Void, driver.Problem] = Ok
        proof:
            self.said = self.said + [driver.Began(level, readOnly, r)]
        return r

    pub impl commit(mut self) -> Result[Void, driver.Problem]:
        r: Result[Void, driver.Problem] = Ok
        proof:
            self.said = self.said + [driver.Committed(r)]
        return r

    pub impl rollback(mut self) -> Result[Void, driver.Problem]:
        r: Result[Void, driver.Problem] = Ok
        proof:
            self.said = self.said + [driver.RolledBack(r)]
        return r

    pub impl reset(mut self) -> bool:
        return true

    pub impl isAlive(mut self) -> bool:
        return self.left == 0

    pub impl close(mut self):
        self.left = 1
`
	rankSpec = `use std::cmp

# Stands for a number, and is stored as two.
type Rank(n: int) implements cmp.Ordered:
    invariant 0 <= self.n < 1000

    fn of(n: int) -> Rank:
        require 0 <= n < 1000
        ensure result == Rank(n)

    fn before(self, b: Rank) -> bool:
        return self.n < b.n

    fn number(self) -> int:
        return self.n
`
	rankImpl = `pub impl Rank:
    tens: int
    ones: int

    represents Rank(self.tens * 10 + self.ones)
    invariant 0 <= self.tens < 100 and 0 <= self.ones < 10

    pub impl of(n: int) -> Rank:
        return Rank(n // 10, n % 10)

    pub impl before(self, b: Rank) -> bool:
        return self.tens * 10 + self.ones < b.tens * 10 + b.ones

    pub impl number(self) -> int:
        return self.tens * 10 + self.ones

    proof oneWay(self, b: Rank):
        pass

    proof leadsOn(self, b: Rank, c: Rank):
        pass

    proof decides(self, b: Rank):
        pass
`
)

const usesFake = `use fake
use std::database::sql

fn main(args: List[bytes]) -> int:
    db = sql.Pool[fake.Fake].new("x", sql.usual())
    r = db.exec("a", [])
    return 0 if r is Ok else 1
`

// Every type of the library that takes one of another package. Whatever is
// stored in another way than its type says can stand in all of them.
const usesRanks = `use std::archive::tar
use std::archive::zip
use std::bufio
use std::compress::gzip
use std::container::heap
use std::container::list
use std::container::set
use std::container::tree
use std::encoding::json::jsontext
use std::errors
use std::io
use std::io::fs
use std::map
use std::slices
use things

type Box[T](one: T, more: Option[List[T]])

fn main(args: List[bytes]) -> int:
    return len(args)

fn readers():
    mut a = bufio.Reader.new(io.Buffer.of("x"))
    mut line: bytes = []
    _ = a.readLine(mut line, 10)
    mut b = gzip.Unpacking.new(io.Buffer.of("x"))
    _ = b.read(mut line, 10)
    mut c = io.Joined.new(io.Buffer.of("x"), bufio.Reader.new(io.Buffer.of("x")))
    _ = c.read(mut line, 10)
    mut d = io.Tee.new(io.Buffer.of("x"), io.Buffer.new())
    _ = d.read(mut line, 10)
    mut e = tar.Unpacking.new(gzip.Unpacking.new(io.Buffer.of("x")))
    _ = e.next()
    mut g = jsontext.Decoder.new(io.Buffer.of("x"), 100)
    _ = g.readValue()
    _ = io.readAll(mut d, 10)

fn writers():
    mut a = bufio.Writer.new(io.Buffer.new())
    _ = a.flush()
    mut b = gzip.Packing.new(bufio.Writer.new(io.Buffer.new()))
    _ = b.finish()
    mut c = io.Both.new(io.Buffer.new(), io.Buffer.new())
    _ = c.write("x")
    mut d = zip.Packing.new(io.Buffer.new())
    _ = d.finish()
    mut e = tar.Packing.new(io.Buffer.new())
    _ = e.finish()
    mut g = jsontext.Encoder.new(io.Buffer.new())
    _ = g.flush()

fn trees():
    match take tar.open(io.Buffer.of("x")):
        case Ok(t):
            _ = t.list("")
            mut w = fs.walk(t, ".")
            _ = w.receive()
        case Err(_):
            pass
    match take zip.open(io.Buffer.of("x")):
        case Ok(t):
            _ = t.info("")
        case Err(_):
            pass

fn heaps():
    mut h: heap.Heap[things.Rank] = heap.Heap[things.Rank].new()
    h.push(things.Rank.of(3))
    r = h.pop()
    assert r.n == 3

fn inOrder():
    mut t: tree.Tree[things.Rank, things.Rank] = tree.Tree[things.Rank, things.Rank].new()
    t.put(things.Rank.of(3), things.Rank.of(4))
    assert len(t) == 1

fn queues():
    mut q: list.Deque[things.Rank] = list.Deque[things.Rank].new()
    q.pushBack(things.Rank.of(3))
    r = q.popFront()
    assert r.n == 3

fn maps():
    mut m: map.Map[bytes, things.Rank] = map.Map[bytes, things.Rank].new()
    m.put("x", things.Rank.of(3))
    assert len(m) == 1

fn mapsOfMaps():
    mut mm: map.Map[int, map.Map[int, things.Rank]] = map.Map[int, map.Map[int, things.Rank]].new()
    mm.put(2, map.Map[int, things.Rank].new())
    assert len(mm) == 1

fn single() -> int:
    ensure result == 9
    b = boxed(things.Rank.of(4))
    ranks = [things.Rank.of(3), things.Rank.of(5)]
    _ = slices.max(ranks)
    return b.one.number() + ranks[1].number()

fn boxed(take r: things.Rank) -> Box[things.Rank]:
    ensure result.one == r
    return Box(r, Some([]))

fn filled(b: Box[things.Rank]) -> int:
    ensure 0 <= result < 1000
    return b.one.number()

fn kept(take r: Box[Box[things.Rank]]) -> Result[Option[Box[Box[things.Rank]]], errors.Problem]:
    ensure result is Ok
    return Ok(Some(r))
`

func TestTypesOfOtherPackagesInThoseOfTheLibrary(t *testing.T) {
	dir := t.TempDir()
	put(t, dir, map[string]string{
		"fake/spec.sa": fakeSpec, "fake/fake.sa": fakeImpl,
		"things/spec.sa": rankSpec, "things/things.sa": rankImpl,
		"asks/saru.toml": "[dependencies]\nfake = \"../fake\"\n", "asks/main.sa": usesFake,
		"holds/saru.toml": "[dependencies]\nthings = \"../things\"\n", "holds/main.sa": usesRanks,
	})
	accept(t, filepath.Join(dir, "asks"))
	accept(t, filepath.Join(dir, "holds"))
}
