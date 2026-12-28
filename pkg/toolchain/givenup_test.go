package toolchain

import (
	"fmt"
	"os/exec"
	"strings"
	"testing"
)

// What a value does when it is given up stands in effects where that happens, and where nobody
// knows what it does, no promise about effects is proved.
func TestEffectsOfValuesGivenUp(t *testing.T) {
	t.Parallel()
	const uses = "use std::crypto::tls\nuse std::errors\nuse std::fs\nuse std::fs::disk\nuse std::log\nuse std::net\nuse std::net::http\n\n"
	const closed = "effects.FileAccessed(disk.Closed(%s))"
	of := func(ids ...string) string {
		var out []string
		for _, id := range ids {
			out = append(out, strings.ReplaceAll(closed, "%s", id))
		}
		return "effects == [" + strings.Join(out, ", ") + "]"
	}
	const pair = "type Pair(left: fs.File, right: Option[fs.File])\n\n"
	const holder = "interface Holder:\n    fn drop(self):\n        ensure %s\n\ntype OnDisk(file: fs.File) implements Holder\n\n"
	const rooms = "type Room(line: Option[net.Connection], next: Option[Hall]) implements net.Closing\n\ntype Hall(more: %s, back: Option[Room]) implements net.Closing\n\n"
	quiet := strings.ReplaceAll(holder, "%s", "effects.connectCount() == 0")
	for name, c := range map[string]struct {
		code  string
		holds bool
	}{
		"at the end":                {"fn f(move file: fs.File):\n    require file.id > 2\n    ensure " + of("file.id") + "\n    pass\n", true},
		"and nothing else":          {"fn f(move file: fs.File):\n    require file.id > 2\n    ensure effects == []\n    pass\n", false},
		"a standard stream":         {"fn f(move file: fs.File):\n    require file.id <= 2\n    ensure effects == []\n    pass\n", true},
		"only lent":                 {"fn f(file: fs.File) -> int:\n    ensure effects == []\n    return file.id\n", true},
		"handed on":                 {"fn f(move file: fs.File) -> fs.File:\n    ensure effects == [] and result == file\n    return file\n", true},
		"on an early way":           {"fn f(move file: fs.File, stops: bool) -> int:\n    require file.id > 2\n    ensure " + of("file.id") + "\n    if stops:\n        return 0\n    return 1\n", true},
		"replaced":                  {"fn f(move first: fs.File, move second: fs.File) -> fs.File:\n    require first.id > 2\n    ensure " + of("first.id") + "\n    mut file = first\n    file = second\n    return file\n", true},
		"parts in their order":      {pair + "fn f(move pair: Pair):\n    require pair.left.id > 2 and pair.right is Some and pair.right.value.id > 2\n    ensure " + of("pair.left.id", "pair.right.value.id") + "\n    pass\n", true},
		"parts in another order":    {pair + "fn f(move pair: Pair):\n    require pair.left.id > 2 and pair.right is Some and pair.right.value.id > 2\n    ensure " + of("pair.right.value.id", "pair.left.id") + "\n    pass\n", false},
		"the part that is left":     {pair + "fn f(move pair: Pair) -> fs.File:\n    require pair.left.id > 2 and pair.right is None\n    ensure effects == []\n    return pair.left\n", true},
		"in each round":             {"fn f(paths: List[bytes]) -> int:\n    ensure effects.areFileAccesses()\n    mut n = 0\n    for path in paths:\n        invariant 0 <= n <= 1 and effects.areFileAccesses()\n        n = 1 if fs.open(path) is Ok else 0\n    return n\n", true},
		"rounds that are not told":  {"fn f(paths: List[bytes]) -> int:\n    ensure effects == []\n    mut n = 0\n    for path in paths:\n        invariant 0 <= n <= 1\n        n = 1 if fs.open(path) is Ok else 0\n    return n\n", false},
		"taken by a coroutine":      {"fn worker(move file: fs.File) -> int:\n    return 1\n\nfn f(move file: fs.File) -> int:\n    ensure effects == [effects.CoroutineStarted]\n    running = spawn worker(file)\n    return running.wait()\n", true},
		"a list":                    {"fn f(move files: List[fs.File]) -> int:\n    ensure effects.connectCount() == 0\n    return len(files)\n", false},
		"a list that is emptied":    {"fn f(mut files: List[fs.File]):\n    ensure effects.connectCount() == 0\n    files.clear()\n", false},
		"the end of a list":         {"fn f(mut files: List[fs.File]):\n    require len(files) > 0\n    ensure effects.connectCount() == 0\n    files.truncate(0)\n", false},
		"a message nobody takes":    {"fn f(move file: fs.File, out: Sender[fs.File]):\n    ensure effects.connectCount() == 0\n    _ = out.send(file)\n", true},
		"a message that may stay":   {"fn f(move file: fs.File, out: Sender[fs.File]):\n    ensure effects == []\n    _ = out.send(file)\n", false},
		"a message that comes":      {"fn f(inbox: Receiver[fs.File]) -> Option[fs.File]:\n    ensure effects == []\n    return inbox.receive()\n", true},
		"the end of a Sender":       {"fn f(move out: Sender[fs.File]):\n    ensure effects == []\n    out.close()\n", true},
		"the end of a Receiver":     {"fn f(move inbox: Receiver[fs.File]):\n    ensure effects.connectCount() == 0\n    inbox.close()\n", false},
		"a connection":              {"fn f(move line: net.Connection):\n    ensure effects == [effects.ConnectionClosed(line.to.address)]\n    pass\n", true},
		"a connection with TLS":     {"fn f(move line: net.TlsConnection):\n    ensure effects == [effects.ConnectionClosed(line.to.address)]\n    pass\n", true},
		"a connection not told":     {"fn f(move line: net.Connection):\n    ensure effects == []\n    pass\n", false},
		"TLS takes it over":         {"fn f(move line: net.Connection, by: tls.Config) -> bool:\n    require by.isValid()\n    ensure effects == [effects.TlsStarted(line.to.address, \"\", true)] + ([] if result else [effects.ConnectionFailed(effects.secret(line.to.address, \"\", \"\"))]) + [effects.ConnectionClosed(line.to.address)]\n    return line.acceptTls(by) is Ok\n", true},
		"an attempt that may fail":  {"fn f(place: bytes) -> bool:\n    ensure effects == effects.connecting(effects.plain(place), not result) + ([effects.ConnectionClosed(place)] if result else [])\n    return net.connect(place) is Ok\n", true},
		"a listener":                {"fn f(move door: net.Listener):\n    ensure effects == [effects.Unspecified(\"close listener\")]\n    pass\n", true},
		"a datagram socket":         {"fn f(move socket: net.DatagramSocket):\n    ensure effects == [effects.Unspecified(\"close datagram socket\")]\n    pass\n", true},
		"an HTTP client":            {"fn f(move client: http.Client):\n    ensure effects.connectCount() == 0 and effects.sent() == [] and effects.hasNoFileAccesses()\n    pass\n", true},
		"two that hold each other":  {strings.ReplaceAll(rooms, "%s", "net.Connection") + "fn f(move room: Room):\n    ensure effects.connectCount() == 0\n    pass\n", true},
		"one of them does more":     {strings.ReplaceAll(rooms, "%s", "fs.File") + "fn f() -> int:\n    return 1\n", false},
		"an empty list":             {"fn f(move files: List[fs.File]) -> int:\n    require files == []\n    ensure effects == []\n    return 1\n", true},
		"a Map":                     {"fn f(move files: Map[int, fs.File]) -> int:\n    ensure effects.connectCount() == 0\n    return len(files)\n", false},
		"a Map that is empty":       {"fn f(move files: Map[int, fs.File]):\n    require len(files) == 0\n    ensure effects == []\n    pass\n", true},
		"a Map of connections":      {"fn f(move lines: Map[string, net.Connection]):\n    ensure effects.connectCount() == 0\n    pass\n", false},
		"one that is empty":         {"fn f(move lines: Map[string, net.Connection]):\n    require len(lines) == 0\n    ensure effects == []\n    pass\n", true},
		"a connection beside a Map": {"type Held(line: net.Connection, names: Map[int, bytes])\n\nfn f(move held: Held):\n    ensure effects == [effects.ConnectionClosed(held.line.to.address)]\n    pass\n", true},
		"and one before a Map":      {"type Held(line: net.Connection, more: Map[int, net.Connection])\n\nfn f(move held: Held):\n    ensure effects == [effects.ConnectionClosed(held.line.to.address)]\n    pass\n", false},
		"a Map in a value":          {"type Held(n: int, files: Map[int, fs.File])\n\nfn f(move held: Held):\n    ensure effects == []\n    pass\n", false},
		"a Map beside a file":       {"type Held(file: fs.File, names: Map[int, bytes])\n\nfn f(move held: Held):\n    require held.file.id > 2\n    ensure " + of("held.file.id") + "\n    pass\n", true},
		"a Map after a file":        {"type Held(file: fs.File, files: Map[int, fs.File])\n\nfn f(move held: Held):\n    require held.file.id > 2\n    ensure len(effects) > 0 and effects[0] == " + strings.ReplaceAll(closed, "%s", "held.file.id") + "\n    pass\n", true},
		"what a Map gives back":     {"fn f(mut files: Map[int, fs.File]) -> int:\n    ensure effects == []\n    was = files.remove(1)\n    return 1 if was else 0\n", false},
		"a Map without files":       {"fn f(move names: Map[int, bytes]):\n    ensure effects == []\n    pass\n", true},
		"a Map of Maps":             {"fn f(move files: Map[int, Map[int, fs.File]]):\n    ensure effects.connectCount() == 0\n    pass\n", false},
		"a logger":                  {"fn f(move logger: log.Logger):\n    ensure effects == []\n    pass\n", false},
		"a value of any type":       {"fn f[T](move held: T):\n    ensure effects.connectCount() == 0\n    pass\n", false},
		"a caller of such code":     {"fn g[T](move held: T) -> int:\n    return 1\n\nfn f(move file: fs.File) -> int:\n    ensure effects == []\n    return g(file)\n", false},
		"where it holds no file":    {"fn g[T](move held: T) -> int:\n    return 1\n\nfn f(names: List[bytes]) -> int:\n    ensure effects == []\n    return g(names.clone())\n", true},
		"as an interface promises":  {quiet + "fn f(move held: Holder):\n    ensure effects.connectCount() == 0\n    pass\n", true},
		"for all that implement it": {quiet + "fn f[T: Holder](move held: T):\n    ensure effects.connectCount() == 0\n    pass\n", true},
		"more than it promises":     {quiet + "fn f(move held: Holder):\n    ensure effects == []\n    pass\n", false},
		"less than it promises":     {strings.ReplaceAll(holder, "%s", "effects == []") + "fn f() -> int:\n    return 1\n", false},
		"an interface without drop": {"interface Holder:\n    fn count(self) -> int\n\ntype One(n: int) implements Holder:\n    fn count(self) -> int:\n        return self.n\n\nfn f(move held: Holder):\n    ensure effects.connectCount() == 0\n    pass\n", false},
		"some of a file is read":    {"fn f(path: bytes) -> Result[bytes, errors.Problem]:\n    ensure result is Ok implies effects.hasOnlyRead(path, result.value)\n    file = try fs.open(path)\n    mut data: bytes = []\n    _ = try file.read(mut data, 100)\n    return Ok(data)\n", true},
		"a file is written":         {"fn f(path: bytes, data: bytes) -> Result[Void, errors.Problem]:\n    ensure result is Ok implies effects.hasOnlyWritten(path, disk.CreateOrTruncate(0o666), data)\n    file = try fs.create(path)\n    return file.write(data)\n", true},
		"a file is read in a loop":  {"fn f(path: bytes) -> Result[bytes, errors.Problem]:\n    ensure effects.areFileAccesses()\n    file = try fs.open(path)\n    mut data: bytes = []\n    for _ in range(1000):\n        invariant effects.areFileAccesses()\n        got = try file.read(mut data, 4096)\n        if got == 0:\n            break\n    return Ok(data)\n", true},
		"a file is written twice":   {"fn f(path: bytes, data: bytes) -> Result[Void, errors.Problem]:\n    ensure result is Ok implies effects.hasOnlyWritten(path, disk.CreateOrTruncate(0o666), data)\n    file = try fs.create(path)\n    try file.write(data)\n    return file.write(data)\n", false},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			r := check(t, map[string]string{"a.sa": uses + c.code})
			if r.OK != c.holds {
				t.Errorf("proved %v, not %v: %v", r.OK, c.holds, r.Diagnostics)
			}
			if !c.holds && len(r.Diagnostics) > 0 && r.Diagnostics[0].Code != "unproved" {
				t.Errorf("refused for %v", r.Diagnostics)
			}
		})
	}
}

func TestWhatDropOfAnInterfaceMaySay(t *testing.T) {
	t.Parallel()
	for name, c := range map[string]string{
		"nothing":           "fn drop(self)",
		"a result":          "fn drop(self) -> int:\n        ensure result == 1",
		"a value it alters": "fn drop(mut self):\n        ensure effects == []",
		"a condition":       "fn drop(self):\n        require 1 == 1\n        ensure effects == []",
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			r := check(t, map[string]string{"a.sa": "interface Holder:\n    " + c + "\n"})
			if r.OK || len(r.Diagnostics) == 0 || r.Diagnostics[0].Code != "signature" {
				t.Errorf("not refused: %v", r.Diagnostics)
			}
		})
	}
}

// Whoever implements net.Stream may hold more than the connection. All that is in it has to do
// what the interface promises of drop, and the message names what does not.
func TestAStreamThatHoldsMore(t *testing.T) {
	t.Parallel()
	const stream = `
use std::errors
use std::fs
use std::net
use std::time

type Wrapped(line: net.Connection%s) implements net.Stream:
    fn read(mut self, mut into: bytes, most: int) -> Result[int, errors.Problem]:
        return self.line.read(mut into, most)

    fn readUnlessStopped(
        mut self, mut into: bytes, most: int, listener: net.Listener
    ) -> Result[int, errors.Problem]:
        return self.line.readUnlessStopped(mut into, most, listener)

    fn readAvailable(mut self, mut into: bytes) -> bool:
        return self.line.readAvailable(mut into)

    fn write(mut self, data: bytes) -> Result[Void, errors.Problem]:
        return self.line.write(data)

    fn setTimeout(mut self, limit: time.Duration):
        self.line.setTimeout(limit)

    fn closeWriting(mut self) -> Result[Void, errors.Problem]:
        return self.line.closeWriting()

    fn closeNotify(mut self):
        self.line.closeNotify()

    fn underlying(self) -> Result[net.Connection, errors.Problem]:
        return self.line.underlying()

    fn feed(mut self, came: bytes, mut into: bytes) -> Result[bool, errors.Problem]:
        return self.line.feed(came, mut into)

fn end(move line: net.Stream):
    ensure effects.connectCount() == 0 and effects.hasNoFileAccesses()
    pass

fn read(place: bytes) -> Result[fs.File, errors.Problem]:
    return fs.open(place)
`
	for more, says := range map[string]string{
		"":                               "",
		", other: net.Connection":        "",
		", others: List[fs.File]":        "others: List[fs.File]",
		", file: fs.File":                "file: fs.File",
		", log: Option[Shared[fs.File]]": "log: Option[Shared[fs.File]]",
	} {
		t.Run(more, func(t *testing.T) {
			t.Parallel()
			r := check(t, map[string]string{"a.sa": strings.TrimPrefix(fmt.Sprintf(stream, more), "\n")})
			if says == "" {
				if !r.OK {
					t.Errorf("refused: %v", r.Diagnostics)
				}
				return
			}
			if r.OK || r.Diagnostics[0].Code != "unproved" || !strings.Contains(r.Diagnostics[0].Message, says) || !strings.Contains(r.Diagnostics[0].Message, "Wrapped") {
				t.Errorf("want %q, got %v", says, r.Diagnostics)
			}
		})
	}
}

func TestNoTypeWritesADropForAnInterface(t *testing.T) {
	t.Parallel()
	r := check(t, map[string]string{"a.sa": "interface Holder:\n    fn drop(self):\n        ensure effects == []\n\ntype One(n: int) implements Holder:\n    fn drop(self):\n        ensure effects == []\n        pass\n"})
	if r.OK || !strings.Contains(r.Diagnostics[0].Message, "never runs") {
		t.Errorf("not refused: %v", r.Diagnostics)
	}
}

// A program may be started without its standard streams. What it opens then does not take
// their numbers, or it would never be closed, and os.stdin would read from it.
func TestAFileIsNoStandardStream(t *testing.T) {
	t.Parallel()
	exe := program(t, "use std::fs\n\nimpl number(n: int) -> int:\n    match fs.open(\"/dev/null\"):\n        case Ok(file):\n            return file.id\n        case Err(_):\n            return 0\n", "fn number(n: int) -> int:\n    ensure result == 0 or 2 < result\n", "number")
	for _, streams := range []string{"", "<&-", "<&- 2>&-"} {
		out, err := exec.Command("/bin/sh", "-c", exe+" 1 "+streams).Output()
		if got := strings.TrimSpace(string(out)); err != nil || got == "0" || got == "1" || got == "2" || got == "" {
			t.Errorf("%q: got %q, %v", streams, got, err)
		}
	}
}
