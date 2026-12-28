package toolchain

import (
	"bufio"
	"bytes"
	"context"
	"errors"
	"fmt"
	"io"
	"math/rand"
	"net"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
	"sync"
	"syscall"
	"testing"
	"time"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/std"
)

// openFiles is for programs that look whether they leave a file open.
const openFiles = `
# How many files are open. It sleeps first, so that those are there which the scheduler opens
# once, and asks no library, which may open some and keep them.
fn openFiles() -> int:
    _ = time.sleep(time.millisecond)
    mut n = 0
    for file in range(1024):
        copy = syscall.duplicate(file)
        if copy >= 0:
            _ = syscall.close(copy)
            n += 1
    return n
`

// sockets has servers and clients. A server says its port first, sends back
// what comes, and stops taking connections when a client sends "quit". It gives
// how many connections it had, or -1000 if it left a file open.
const sockets = `
use std::errors
use std::internal::syscall
use std::net
use std::net::ip
use std::time
fn say(text: bytes):
    _ = syscall.put(1, text)
fn sayPort(l: net.Listener):
    a = l.address()
    mut out: bytes = []
    int.appendTo(mut out, a.port)
    out.push('\n')
    say(out)
fn server(limit: int, rest: int) -> int:
    match net.listen("127.0.0.1:0"):
        case Ok(l):
            sayPort(l)
            if rest > 0:
                _ = time.sleep(rest * time.millisecond)
            return serve(l, limit)
        case Err(why):
            say(why.text())
            return -1
fn serve(l: net.Listener, limit: int) -> int:
    quit, asked = Channel[int].new(1)
    spawn closer(l, asked)
    asked.close()
    mut n = 0
    for c in l:
        n += 1
        spawn talk(c, limit, quit)
    quit.close()
    return n
fn closer(l: net.Listener, asked: Receiver[int]):
    for _ in asked:
        l.stop()
fn talk(move given: net.Connection, limit: int, quit: Sender[int]):
    mut c = given
    if limit > 0:
        c.setTimeout(limit * time.millisecond)
    for data in c:
        if data == "quit":
            _ = quit.send(1)
        match c.write(data):
            case Ok:
                pass
            case Err(_):
                return
# A server without coroutines.
fn plain(n: int) -> int:
    match net.listen("127.0.0.1:0"):
        case Ok(l):
            sayPort(l)
            for _ in range(n):
                match l.accept():
                    case Ok(c):
                        for data in c:
                            _ = c.write(data)
                    case Err(_):
                        return -2
            l.stop()
            again = l.accept()
            return n if again is Err else -3
        case Err(_):
            return -1
# Sends and receives at once over one connection.
fn both(address: bytes, size: int) -> int:
    match net.connect(address):
        case Ok(c):
            t = spawn pour(c, size)
            mut n = 0
            for data in c:
                for i in range(len(data)):
                    if data[i] != (n + i) % 251:
                        return -5
                n += len(data)
            return n if t.wait() == 0 else -6
        case Err(why):
            say(why.text())
            return -4
fn pour(c: net.Connection, size: int) -> int:
    mut data: bytes = []
    for i in range(size):
        data.push(i % 251)
    match c.write(data):
        case Ok:
            pass
        case Err(_):
            return -1
    match c.closeWriting():
        case Ok:
            return 0
        case Err(_):
            return -2
fn versionOf(address: net.Address) -> int:
    match address.ip:
        case Some(number):
            return 4 if len(number.octets) == 4 else 6
        case None:
            return 0
fn textOf(a: net.Address) -> bytes:
    return a.text()
# All kinds of address, with a server and a client in one program.
fn kinds(path: bytes) -> int:
    before = openFiles()
    n = opened(path)
    if openFiles() != before:
        return -1000
    return n + echoed("localhost:0")
fn echoed(host: bytes) -> int:
    match net.listen(host):
        case Ok(l):
            t = spawn serveOne(l)
            n = both(textOf(l.address()), 100000)
            return n + t.wait()
        case Err(_):
            return -10
# Listens at [::] with a port that nobody has at 127.0.0.1. macOS gives one of [::] also if
# somebody has it there, and then who connects to 127.0.0.1 comes to them.
fn listenToBoth() -> Result[net.Listener, errors.Problem]:
    for _ in range(20):
        port = try freePort()
        made = net.listen(f"[::]:{port}")
        if made is Ok:
            return made
    return Err(errors.InUse)
fn freePort() -> Result[int, errors.Problem]:
    l = try net.listen("127.0.0.1:0")
    return Ok(l.address().port)
fn opened(path: bytes) -> int:
    mut n = echoed("127.0.0.1:0") + echoed("[::1]:0")
    match listenToBoth():
        case Ok(l):
            port = l.address().port
            t = spawn serveOne(l)
            mut to: bytes = "127.0.0.1:"
            int.appendTo(mut to, port)
            n += both(to, 5)
            n += t.wait()
            u = spawn serveOne(l)
            mut six: bytes = "[::1]:"
            int.appendTo(mut six, port)
            n += both(six, 5)
            n += u.wait()
        case Err(_):
            return -11
    match net.listenUnix(path):
        case Ok(l):
            t = spawn serveOne(l)
            match net.connectUnix(path):
                case Ok(c):
                    _ = c.write("abc")
                    match c.receive():
                        case Some(data):
                            n += len(data)
                        case None:
                            return -12
                case Err(_):
                    return -13
            n += t.wait()
        case Err(_):
            return -14
    match net.connectUnix(path):
        case Ok(_):
            return -15
        case Err(why):
            if not why is NotFound:
                return -16
    return n + datagrams("127.0.0.1:0") + datagrams("[::1]:0") + datagrams("0.0.0.0:0") + posts("127.0.0.1:0") + posts("[::1]:0")
fn serveOne(l: net.Listener) -> int:
    match l.accept():
        case Ok(c):
            if versionOf(c.remoteAddress()) != versionOf(c.localAddress()):
                return -100000
            for data in c:
                match c.write(data):
                    case Ok:
                        pass
                    case Err(why):
                        say(why.text())
                        return -500000
            return 1
        case Err(_):
            return -200000
fn datagrams(address: bytes) -> int:
    match net.openDatagramSocket(address):
        case Ok(given):
            mut a = given
            match net.openDatagramSocket(address):
                case Ok(b):
                    t = spawn back(b)
                    mut to = b.localAddress()
                    if address == "0.0.0.0:0":
                        to = net.Address(Some(ip.Address([127, 0, 0, 1])), to.port)
                    mut got: bytes = []
                    a.setReadDeadline(time.now() + 5 * time.second)
                    match a.sendTo("hello", to):
                        case Ok:
                            pass
                        case Err(why):
                            say(why.text())
                            return -300001
                    match a.receive(mut got):
                        case Ok(who):
                            if got != "hello" or who.port != to.port:
                                return -300000
                        case Err(why):
                            say(why.text())
                            return -300002
                    a.setReadDeadline(time.now() + 20 * time.millisecond)
                    late = a.receive(mut got)
                    return t.wait() if late is Err else -300003
                case Err(_):
                    return -300004
        case Err(_):
            return -300005
# Datagrams to one address, which answers.
fn posts(address: bytes) -> int:
    match net.openDatagramSocket(address):
        case Ok(b):
            to = textOf(b.localAddress())
            t = spawn back(b)
            match net.connectDatagramSocket(to):
                case Ok(given):
                    mut a = given
                    a.setReadDeadline(time.now() + 5 * time.second)
                    sent = a.send("hello")
                    mut got: bytes = []
                    who = a.receive(mut got)
                    return t.wait() if sent is Ok and who is Ok and got == "hello" else -600000
                case Err(why):
                    say(why.text())
                    return -600001
        case Err(_):
            return -600002
fn back(b: net.DatagramSocket) -> int:
    mut data: bytes = []
    match b.receive(mut data):
        case Ok(who):
            _ = b.sendTo(data, who)
            return 1
        case Err(_):
            return -400000
# Shuts a listener down that just gave a connection and was not asked again.
fn shutBetween(ms: int) -> int:
    match net.listen("127.0.0.1:0"):
        case Ok(l):
            address = textOf(l.address())
            t = spawn asks(address, 1, 1)
            mut n = 0
            for given in l:
                l.stop()
                mut c = given
                c.setTimeout(ms * time.millisecond)
                for data in c:
                    _ = c.write(data)
                    if n < 100:
                        n += 1
            _ = t.wait()
            match l.accept():
                case Ok(_):
                    return -1
                case Err(why):
                    return n if why is Closed else -2
        case Err(_):
            return -3
# Many clients that this program has itself.
fn crowd(n: int, rounds: int) -> int:
    match net.listen("127.0.0.1:0"):
        case Ok(l):
            address = textOf(l.address())
            t = spawn serve(l, 0)
            mut ts: List[Coroutine[int]] = []
            for i in range(n):
                ts.push(spawn asks(address, i, rounds))
            mut sum = 0
            for _ in range(n):
                x = ts.pop().wait()
                sum += x
            l.stop()
            served = t.wait()
            return sum + served
        case Err(_):
            return -1
fn asks(address: bytes, i: int, rounds: int) -> int:
    match net.connect(address):
        case Ok(c):
            mut sum = 0
            for r in range(rounds):
                mut data: bytes = []
                int.appendTo(mut data, i * 1000 + r)
                _ = c.write(data)
                match c.receive():
                    case Some(got):
                        if got == data:
                            sum += 1
                    case None:
                        return 0
            return sum
        case Err(why):
            say(why.text())
            return -1
impl sockets(kind: int, a: int, b: int, path: bytes) -> int:
    if kind == 0:
        before = openFiles()
        n = server(a, b)
        return n if openFiles() == before else -1000
    if kind == 1:
        return plain(a)
    if kind == 2:
        return kinds(path)
    if kind == 4:
        return shutBetween(a)
    return crowd(a, b)
`

const socketsSpec = "fn sockets(kind: int, a: int, b: int, path: bytes) -> int:\n    ensure true\n"

// socketed makes the program, which also looks for memory that is left.
func socketed(t *testing.T) string {
	target := tested(t)
	files := map[string]string{"a.sa": sockets + openFiles, "spec.sa": socketsSpec}
	exe := filepath.Join(t.TempDir(), "sockets")
	prog, d := frontend.Load(&frontend.Package{Files: files, Std: true, Shown: true}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	for _, each := range targets(t) {
		code, err := executable(prog, prog.Fn("sockets"), native.Options{CheckMemory: true, Target: each})
		if err != nil {
			t.Fatal(err)
		}
		if each == target {
			if err := writeProgram(exe, code); err != nil {
				t.Fatal(err)
			}
		}
	}
	return exe
}

// running is a server and what it says at its end.
type running struct {
	t       *testing.T
	address string
	cmd     *exec.Cmd
	out     *bufio.Reader
	errs    bytes.Buffer
}

// serving starts one, with a limit of open files if that is not 0.
func serving(t *testing.T, exe string, files int, args ...string) *running {
	ctx, stop := context.WithTimeout(context.Background(), 50*time.Second)
	t.Cleanup(stop)
	path := filepath.Join(t.TempDir(), "path")
	if err := os.WriteFile(path, nil, 0o600); err != nil {
		t.Fatal(err)
	}
	args = append(args, path)
	r := &running{t: t, cmd: exec.CommandContext(ctx, exe, args...)}
	if files > 0 {
		r.cmd = exec.CommandContext(ctx, "sh", append([]string{"-c", fmt.Sprintf(`ulimit -n %d; exec "$0" "$@"`, files), exe}, args...)...)
	}
	r.cmd.Stderr = &r.errs
	out, err := r.cmd.StdoutPipe()
	if err != nil {
		t.Fatal(err)
	}
	if err := r.cmd.Start(); err != nil {
		t.Fatal(err)
	}
	r.out = bufio.NewReader(out)
	port, err := r.out.ReadString('\n')
	if err != nil {
		t.Fatal(port, err)
	}
	r.address = "127.0.0.1:" + strings.TrimSpace(port)
	return r
}

// dial connects, and tries again for a while if the queue of the system is full.
func (r *running) dial() *net.TCPConn {
	var err error
	for range 200 {
		var c net.Conn
		if c, err = net.DialTimeout("tcp", r.address, 10*time.Second); err == nil {
			c.SetDeadline(time.Now().Add(30 * time.Second))
			return c.(*net.TCPConn)
		}
		time.Sleep(10 * time.Millisecond)
	}
	r.t.Error("dial:", err)
	runtime.Goexit()
	return nil
}

// ends waits for the end of the server and wants a result.
func (r *running) ends(want int) {
	r.t.Helper()
	if n := r.served(); n != want {
		r.t.Errorf("the server gave %d, not %d", n, want)
	}
}

// served waits for the end of the server and gives its result.
func (r *running) served() int {
	r.t.Helper()
	rest, _ := io.ReadAll(r.out)
	n, bad := strconv.Atoi(strings.TrimSpace(string(rest)))
	if err := r.cmd.Wait(); err != nil || bad != nil {
		r.t.Errorf("the server gave %q %s and %v", rest, r.errs.String(), err)
	}
	return n
}

func (r *running) quit() {
	c := r.dial()
	defer c.Close()
	back(r.t, c, []byte("quit"))
}

// back sends data and wants it back.
func back(t *testing.T, c net.Conn, data []byte) {
	t.Helper()
	go c.Write(data)
	got := make([]byte, len(data))
	if n, err := io.ReadFull(c, got); err != nil || !bytes.Equal(got, data) {
		t.Errorf("%d of %d bytes came back, %v", n, len(data), err)
	}
}

// This runs alone. Tests that send much at once can use up the network buffers of
// macOS, and then a connection over IPv6 may stand still for many seconds.
func TestSockets(t *testing.T) {
	exe := socketed(t)
	// These come first: macOS lets connections stand still for seconds after
	// the many below have used up its room.
	path := filepath.Join(t.TempDir(), "path")
	if err := os.WriteFile(path, []byte(filepath.Join(t.TempDir(), "s")), 0o600); err != nil {
		t.Fatal(err)
	}
	for name, c := range map[string]struct {
		kind, a, b string
		want       string
	}{
		"kinds": {"2", "0", "0", "300024\n"},
		"crowd": {"3", "100", "50", "5100\n"},
		"shut":  {"4", "5000", "0", "1\n"},
		"long":  {"4", "2000000000", "0", "1\n"}, // more milliseconds than the system waits
	} {
		t.Run(name, func(t *testing.T) {
			if out, err := output(t, exe, c.kind, c.a, c.b, path); out != c.want || err != nil {
				t.Errorf("got %q, %v", out, err)
			}
		})
	}
	t.Run("many", func(t *testing.T) {
		r := serving(t, exe, 0, "0", "0", "0")
		var all sync.WaitGroup
		for i := range 400 {
			all.Go(func() {
				c := r.dial()
				defer c.Close()
				for round := range 5 {
					data := make([]byte, 1+rand.Intn([]int{10, 1000, 100000}[round%3]))
					for k := range data {
						data[k] = byte(i + k*k)
					}
					back(t, c, data)
				}
			})
		}
		all.Wait()
		r.quit()
		r.ends(401)
	})
	t.Run("broken", func(t *testing.T) {
		// On macOS some of the broken ones stand still for 5 seconds, whoever serves
		// them. The others may be slow meanwhile, and are not to be closed for it.
		r := serving(t, exe, 0, "0", "6000", "0")
		var all sync.WaitGroup
		for i := range 300 {
			all.Go(func() {
				c := r.dial()
				defer c.Close()
				switch i % 3 {
				case 0: // goes away with what it sent still under way
					c.Write(make([]byte, 1<<20))
					c.SetLinger(0)
				case 1: // reads nothing, and then goes away
					c.SetWriteDeadline(time.Now().Add(200 * time.Millisecond))
					c.Write(make([]byte, 20<<20))
				case 2:
					back(t, c, []byte("fine"))
					c.CloseWrite()
					if n, err := c.Read(make([]byte, 1)); n != 0 || !errors.Is(err, io.EOF) {
						t.Error("no end:", n, err)
					}
				}
			})
		}
		all.Wait()
		r.quit()
		r.ends(301)
	})
	t.Run("silent", func(t *testing.T) {
		r := serving(t, exe, 0, "0", "300", "0")
		var all sync.WaitGroup
		for range 100 {
			all.Go(func() {
				start := time.Now() // the server may take the connection before dial returns
				c := r.dial()
				defer c.Close()
				back(t, c, []byte("a"))
				if n, err := c.Read(make([]byte, 1)); n != 0 || !errors.Is(err, io.EOF) {
					t.Error("not closed:", n, err)
				}
				if took := time.Since(start); took < 250*time.Millisecond || took > 5*time.Second {
					t.Error("closed after", took)
				}
			})
		}
		all.Wait()
		r.quit()
		r.ends(101)
	})
	t.Run("few files", func(t *testing.T) {
		r := serving(t, exe, 30, "0", "0", "0")
		var all sync.WaitGroup
		for range 100 {
			all.Go(func() {
				for {
					c := r.dial()
					defer c.Close()
					c.Write([]byte("waited"))
					n, err := io.ReadFull(c, make([]byte, 6))
					if runtime.GOOS == "darwin" && (errors.Is(err, syscall.ECONNRESET) || errors.Is(err, io.EOF)) {
						continue // macOS drops a connection for which there is no file
					}
					if n != 6 {
						t.Error(err)
					}
					time.Sleep(20 * time.Millisecond)
					return
				}
			})
		}
		all.Wait()
		r.quit()
		if n := r.served(); n != 101 && (runtime.GOOS != "darwin" || n < 100) {
			t.Errorf("the server had %d connections", n)
		}
	})
	t.Run("full queue", func(t *testing.T) {
		r := serving(t, exe, 0, "0", "0", "500")
		var all sync.WaitGroup
		for range 300 {
			all.Go(func() {
				c := r.dial()
				defer c.Close()
				back(t, c, []byte("late"))
			})
		}
		all.Wait()
		c := r.dial()
		back(t, c, []byte("quit"))
		c.Close()
		// The system may have taken connections whose clients tried again.
		if n := r.served(); n < 301 {
			t.Errorf("the server had %d connections", n)
		}
	})
	t.Run("shutdown", func(t *testing.T) {
		r := serving(t, exe, 0, "0", "0", "0")
		open := make([]net.Conn, 50)
		for i := range open {
			open[i] = r.dial()
			back(t, open[i], []byte("before"))
		}
		r.quit()
		time.Sleep(100 * time.Millisecond)
		if c, err := net.Dial("tcp", r.address); !errors.Is(err, syscall.ECONNREFUSED) {
			t.Error("still taken:", c, err)
		}
		for _, c := range open {
			back(t, c, []byte("after"))
			c.Close()
		}
		r.ends(51)
	})
	t.Run("without coroutines", func(t *testing.T) {
		r := serving(t, exe, 0, "1", "3", "0")
		for range 3 {
			c := r.dial()
			back(t, c, make([]byte, 100000))
			c.Close()
		}
		r.ends(3)
	})
}
