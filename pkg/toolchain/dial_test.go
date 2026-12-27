package toolchain

import (
	"errors"
	"net"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"syscall"
	"testing"
	"time"
)

// fullListener gives the port of a listener that has no room for one more
// connection, so that whoever calls it hears nothing.
func fullListener(t *testing.T) int {
	t.Helper()
	fd, err := syscall.Socket(syscall.AF_INET, syscall.SOCK_STREAM, 0)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { syscall.Close(fd) })
	if err := errors.Join(syscall.Bind(fd, &syscall.SockaddrInet4{Addr: [4]byte{127, 0, 0, 1}}), syscall.Listen(fd, 1)); err != nil {
		t.Fatal(err)
	}
	here, err := syscall.Getsockname(fd)
	if err != nil {
		t.Fatal(err)
	}
	port := here.(*syscall.SockaddrInet4).Port
	for range 1000 {
		c, err := net.DialTimeout("tcp", net.JoinHostPort("127.0.0.1", strconv.Itoa(port)), 300*time.Millisecond)
		if err != nil {
			return port
		}
		t.Cleanup(func() { c.Close() })
	}
	t.Skip("the system takes every connection")
	return 0
}

// Who does not answer costs no more time than was given.
func TestDialsWithin(t *testing.T) {
	exe := program(t, `use std::errors
use std::net
use std::net::http
use std::net::http::cookie
use std::strconv
use std::time
impl f(port: int, ms: int, web: int) -> int:
    if ms <= 0 or ms > 60000:
        return -1
    mut address: bytes = "127.0.0.1:".clone()
    if web == 1:
        address = "http://127.0.0.1:".clone()
    strconv.appendInt(mut address, port)
    if web == 0:
        match net.connectWithin(address, ms * time.millisecond):
            case Ok(_):
                return 0
            case Err(why):
                return 1 if why is TimedOut else 2
    match http.newClientRequest("GET", address, "", ""):
        case Some(e):
            mut client = http.newClientWith(3, ms * time.millisecond, 1000, http.Direct, cookie.newJar())
            match client.send(e):
                case Ok(reply):
                    return reply.status
                case Err(why):
                    return 1 if why is TimedOut else 2
        case None:
            return -1
`, `fn f(port: int, ms: int, web: int) -> int:
    ensure true
`, "f")
	open, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	defer open.Close()
	full, free := fullListener(t), open.Addr().(*net.TCPAddr).Port
	for _, c := range []struct {
		port, ms int
		web      int
		want     string
		least    time.Duration
	}{
		{full, 400, 0, "1", 400 * time.Millisecond},
		{full, 400, 1, "1", 400 * time.Millisecond},
		{free, 5000, 0, "0", 0},
		{free, 400, 1, "1", 400 * time.Millisecond},
	} {
		began := time.Now()
		got, err := output(t, exe, strconv.Itoa(c.port), strconv.Itoa(c.ms), strconv.Itoa(c.web))
		if took := time.Since(began); err != nil || strings.TrimSpace(got) != c.want || took < c.least || took > c.least+4*time.Second {
			t.Errorf("%+v gives %q, %v after %v", c, got, err, took)
		}
	}
}

func TestDialsFromAnAddress(t *testing.T) {
	t.Parallel()
	exe := program(t, `use std::net
use std::strings
use std::time
impl f(s: bytes) -> bytes:
    lines = strings.split(s, '\n')
    if len(lines) != 2:
        return "?"
    match net.connectFrom(lines[0], lines[1], 5 * time.second):
        case Ok(_):
            return "yes"
        case Err(_):
            return "no"
`, bytesToBytes, "f")
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	defer l.Close()
	from := make(chan string, 9)
	go func() {
		for {
			c, err := l.Accept()
			if err != nil {
				return
			}
			from <- c.RemoteAddr().String()
			c.Close()
		}
	}()
	here := "127.0.0.1:" + freePort(t)
	for _, c := range []struct{ local, want string }{
		{here, "yes"}, {"127.0.0.1:0", "yes"}, {"203.0.113.7:0", "no"}, {"[::1]:0", "no"}, {"here", "no"},
	} {
		in := filepath.Join(t.TempDir(), "in")
		if err := os.WriteFile(in, []byte(c.local+"\n"+l.Addr().String()), 0o644); err != nil {
			t.Fatal(err)
		}
		if got, err := output(t, exe, in); err != nil || got != c.want {
			t.Errorf("%s: %q, not %q, %v", c.local, got, c.want, err)
		}
	}
	if got := <-from; got != here {
		t.Errorf("the connection comes from %s, not %s", got, here)
	}
}
