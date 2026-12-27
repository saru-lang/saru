package toolchain

import (
	"bufio"
	"net"
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
	"time"
)

const loggers = `use std::log::syslog
use std::net

fn sent(take w: Result[syslog.Writer, errors.Problem], text: string) -> bool:
    ensure true
    match take w:
        case Ok(given):
            mut to = given
            first = to.write(syslog.Notice, text)
            second = to.write(syslog.Error, "2")
            return first is Ok and second is Ok
        case Err(_):
            return false

# The lines of s are an address for datagrams, one for a connection, and the path
# of a socket.
impl f(s: bytes) -> bytes:
    lines = strings.split(s, '\n')
    if len(lines) < 3:
        return "too little"
    if not sent(syslog.dial(lines[0], syslog.Daemon, "saru"), "one\nline"):
        return "no datagrams"
    if not sent(syslog.dialStream(lines[1], syslog.Local(3), "saru"), "one\nline"):
        return "no connection"
    match net.connectUnixDatagramSocket(lines[2]):
        case Ok(c):
            return "fine" if c.send("to a file") is Ok else "not written"
        case Err(_):
            return "no file"
`

// Lines come as RFC 5424 has them, whichever way they go.
func TestSystemLog(t *testing.T) {
	packets, err := net.ListenPacket("udp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	defer packets.Close()
	stream, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	defer stream.Close()
	dir, err := os.MkdirTemp("", "log") // the path of a socket has to be short
	if err != nil {
		t.Fatal(err)
	}
	defer os.RemoveAll(dir)
	file, err := net.ListenPacket("unixgram", filepath.Join(dir, "s"))
	if err != nil {
		t.Fatal(err)
	}
	defer file.Close()
	in := filepath.Join(dir, "in")
	places := []string{packets.LocalAddr().String(), stream.Addr().String(), filepath.Join(dir, "s")}
	if err := os.WriteFile(in, []byte(strings.Join(places, "\n")), 0o644); err != nil {
		t.Fatal(err)
	}
	got := make(chan string, 2)
	go func() {
		c, err := stream.Accept()
		if err != nil {
			return
		}
		defer c.Close()
		for lines := bufio.NewScanner(c); lines.Scan(); {
			got <- lines.Text()
		}
	}()
	exe := program(t, "use std::errors\nuse std::strings\n"+loggers, "fn f(s: bytes) -> bytes:\n    ensure true\n", "f")
	if out, err := output(t, exe, in); err != nil || strings.TrimSpace(out) != "fine" {
		t.Fatalf("%q, %v", out, err)
	}
	read := func(c net.PacketConn) string {
		c.SetReadDeadline(time.Now().Add(5 * time.Second))
		data := make([]byte, 1000)
		n, _, err := c.ReadFrom(data)
		if err != nil {
			t.Fatal(err)
		}
		return string(data[:n])
	}
	line := func(got, priority, text string) {
		t.Helper()
		want := `^<` + priority + `>1 \d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(\.\d{3})?Z \S+ saru \d+ - - ` + text + `$`
		if !regexp.MustCompile(want).MatchString(got) {
			t.Errorf("got %q", got)
		}
	}
	line(read(packets), "29", "one line")
	line(read(packets), "27", "2")
	line(<-got, "157", "one line")
	line(<-got, "155", "2")
	if s := read(file); s != "to a file" {
		t.Errorf("got %q", s)
	}
}
