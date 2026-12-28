package toolchain

import (
	"bytes"
	"context"
	"fmt"
	"io"
	"math/rand"
	"net"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/std"
)

type server struct {
	t        *testing.T
	exe, log string
	port     int
	cmd      *exec.Cmd
	said     bytes.Buffer  // to its standard error
	ended    chan struct{} // closed when the process is gone
}

// run starts the program with a place to listen at.
func (s *server) run(place string) {
	s.t.Helper()
	s.said.Reset()
	s.cmd, s.ended = exec.Command(s.exe, place, s.log), make(chan struct{})
	s.cmd.Stderr = &s.said
	if err := s.cmd.Start(); err != nil {
		s.t.Fatal(err)
	}
	go func(cmd *exec.Cmd, ended chan struct{}) {
		cmd.Wait()
		close(ended)
	}(s.cmd, s.ended)
}

// start runs the server and waits until it takes connections. Before that it opens its
// log, and for a new one Linux writes out all that waits for the disk, which has taken
// three seconds in the CI. So only a server that has ended fails soon.
func (s *server) start() {
	s.t.Helper()
	s.run(s.address())
	for began := time.Now(); time.Since(began) < time.Minute; time.Sleep(10 * time.Millisecond) {
		if c, err := net.Dial("tcp", s.address()); err == nil {
			c.Close()
			return
		}
		select {
		case <-s.ended:
			s.t.Fatalf("the server ended before it took connections: %v, %s", s.cmd.ProcessState, &s.said)
		default:
		}
	}
	s.t.Fatal("the server takes no connections")
}

func (s *server) address() string { return fmt.Sprintf("127.0.0.1:%d", s.port) }

// kill ends the server as a crash would.
func (s *server) kill() {
	s.cmd.Process.Kill()
	<-s.ended
}

// talk sends pieces one by one and gives all that comes back until the server
// hangs up or falls silent.
func (s *server) talk(pieces ...string) string {
	s.t.Helper()
	return s.answer(0, pieces...)
}

// answer is talk for an answer of at least least bytes, which it waits for as
// long as a busy machine may take, so that only an answer that is lost is short.
func (s *server) answer(least int, pieces ...string) string {
	s.t.Helper()
	c, err := net.Dial("tcp", s.address())
	if err != nil {
		s.t.Fatal(err)
	}
	defer c.Close()
	for i, p := range pieces {
		if i > 0 {
			time.Sleep(20 * time.Millisecond)
		}
		if _, err := io.WriteString(c, p); err != nil {
			break
		}
	}
	// The answer may take a while on a busy machine; once it is there, a pause
	// of 300 ms ends it.
	var out []byte
	buf := make([]byte, 64<<10)
	for {
		wait := 10 * time.Second
		if len(out) > 0 && len(out) >= least {
			wait = 300 * time.Millisecond
		}
		c.SetReadDeadline(time.Now().Add(wait))
		n, err := c.Read(buf)
		out = append(out, buf[:n]...)
		if err != nil {
			break
		}
	}
	return string(out)
}

// changeServer makes the programs of a test with other limits of the server.
func changeServer(t *testing.T, words ...string) {
	t.Helper()
	lib := t.TempDir()
	if err := os.CopyFS(lib, os.DirFS("../../std")); err != nil {
		t.Fatal(err)
	}
	file := filepath.Join(lib, "net", "http", "serve.sa")
	source, err := os.ReadFile(file)
	if err != nil {
		t.Fatal(err)
	}
	quick := strings.NewReplacer(words...).Replace(string(source))
	if quick == string(source) {
		t.Fatal("the limits are written in another way")
	}
	if err := os.WriteFile(file, []byte(quick), 0o644); err != nil {
		t.Fatal(err)
	}
	t.Setenv("SARU_STD", lib)
}

// A place with an address is taken as it is, and idle connections end.
func TestServicePlacesAndIdleConnections(t *testing.T) {
	changeServer(t, "const idle = time.minute\n", "const idle = 600 * time.millisecond\n", "const pause = 5 * time.second\n", "const pause = 100 * time.millisecond\n")
	s := serveShop(t)
	c, err := net.Dial("tcp", s.address())
	if err != nil {
		t.Fatal(err)
	}
	defer c.Close()
	start := time.Now()
	for range 4 { // a connection in use stays
		time.Sleep(300 * time.Millisecond)
		io.WriteString(c, "GET /customer/1 HTTP/1.1\r\nHost: x\r\n\r\n")
		if n, err := c.Read(make([]byte, 4096)); n == 0 {
			t.Fatal("a busy connection ended: ", err)
		}
	}
	c.SetReadDeadline(time.Now().Add(5 * time.Second))
	if _, err := c.Read(make([]byte, 1)); err != io.EOF || time.Since(start) < 1700*time.Millisecond {
		t.Error("an idle connection:", err, "after", time.Since(start))
	}
	if got := s.talk("GET /customer/1 HTTP/1.1\r\nHost: x\r\n\r\n"); !strings.HasPrefix(got, "HTTP/1.1 404") {
		t.Errorf("after that, a new connection got %q", got)
	}
	s.kill()
	for place, fine := range map[string]bool{
		"127.0.0.1:%d": true, "0.0.0.0:%d": true, "8.8.8.8:%d": false, "x:%d": false, "::1:%d": false, "[::1]:%d": true, "[::]:%d": true, "[127.0.0.1]:%d": false, "localhost:%d": true,
		"70000": false, "": false, "-1": false, "%d": false, ":%d": false, "127.0.0.1": false, "127.0.0.1:70000": false,
	} {
		to := s.address()
		if strings.HasPrefix(place, "[::") {
			to = fmt.Sprintf("[::1]:%d", s.port)
		}
		if strings.HasPrefix(place, "localhost") {
			to = fmt.Sprintf("localhost:%d", s.port) // which may be the one of IPv6
		}
		if strings.Contains(place, "%d") {
			place = fmt.Sprintf(place, s.port)
		}
		s.run(place)
		taken := false
		wait := 500 * time.Millisecond
		if fine { // macOS may look at the program first where every network can reach it
			wait = 10 * time.Second
		}
		for begun := time.Now(); time.Since(begun) < wait && !taken; {
			if c, err := net.Dial("tcp", to); err == nil {
				taken = true
				c.Close()
			}
			time.Sleep(10 * time.Millisecond)
		}
		s.kill()
		if taken != fine {
			t.Errorf("at %q it takes connections: %v, and it says %q", place, taken, &s.said)
		}
		if at := strings.LastIndexByte(place, ':'); at <= 0 && !strings.Contains(s.said.String(), `"127.0.0.1:8080" is for this computer only, and "0.0.0.0:8080" for every network`) {
			t.Errorf("at %q it says %q", place, &s.said)
		}
	}
}

func post(body string) string {
	return fmt.Sprintf("POST / HTTP/1.1\r\nHost: x\r\ncontent-LENGTH:  %d \r\n\r\n%s", len(body), body)
}

func answer(status, body string) string {
	return fmt.Sprintf("HTTP/1.1 %s\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: %d\r\n\r\n%s", status, len(body), body)
}

func serveShop(t *testing.T) *server {
	t.Helper()
	return serveFiles(t, load(t, "../../examples/shop"))
}

// serveFiles runs a program that takes an address and the file of its log.
func serveFiles(t *testing.T, files map[string]string) *server {
	t.Helper()
	target := tested(t)
	prog, d := frontend.Load(&frontend.Package{Files: files, Shown: true}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	// Freed memory is spoiled, so that using it shows.
	code, err := executable(prog, prog.Main, native.Options{CheckMemory: true, Target: target})
	if err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	s := &server{t: t, exe: filepath.Join(dir, "online"), log: filepath.Join(dir, "log")}
	if err := writeProgram(s.exe, code); err != nil {
		t.Fatal(err)
	}
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	s.port = l.Addr().(*net.TCPAddr).Port
	l.Close()
	s.start()
	t.Cleanup(s.kill)
	return s
}

func TestServiceSpeaksHTTP(t *testing.T) {
	t.Parallel()
	s := serveShop(t)
	get := func(path string) string { return "GET " + path + " HTTP/1.1\r\nHost: x\r\n\r\n" }
	closing := func(status string) string {
		return strings.Replace(answer(status, status[4:]), "\r\n\r\n", "\r\nConnection: close\r\n\r\n", 1)
	}
	bad := closing("400 Bad Request")
	big := strings.Repeat("9", 1<<20)
	for _, c := range []struct {
		name string
		in   []string
		out  string
	}{
		{"one request", []string{post("customer,1,50")}, answer("200 OK", "welcome")},
		{"several at once", []string{post("product,2,3,9") + get("/customer/1") + get("/product/2")}, answer("200 OK", "stocked") + answer("200 OK", "50") + answer("200 OK", "9")},
		{"in pieces", []string{"PO", "ST / HTTP/1.1\r", "\nHost: x\r\nContent-Length: 1", "1\r\n\r\norder,", "1,2,4", get("/customer/1")}, answer("200 OK", "order 0 costs 12") + answer("200 OK", "38")},
		{"refused", []string{post("order,1,2,40")}, answer("409 Conflict", "refused: not enough in stock")},
		{"unknown path", []string{get("/customer/77")}, answer("404 Not Found", "not found")},
		{"only the head", []string{"HEAD /customer/1 HTTP/1.1\r\nHost: x\r\n\r\n"}, strings.TrimSuffix(answer("200 OK", "38"), "38")},
		{"no more requests", []string{"GET /customer/1 HTTP/1.1\r\nHost: x\r\nConnection: Close\r\n\r\n" + get("/customer/1")}, strings.Replace(answer("200 OK", "38"), "\r\n\r\n", "\r\nConnection: close\r\n\r\n", 1)},
		{"a large body", []string{post(big[:500000]), get("/customer/1")}, answer("409 Conflict", "refused: unreadable") + answer("200 OK", "38")},
		{"a body too large", []string{fmt.Sprintf("POST / HTTP/1.1\r\nHost: x\r\nContent-Length: %d\r\n\r\n", 1<<20+1)}, closing("413 Request Entity Too Large")},
		{"a head too large", []string{"GET / HTTP/1.1\r\nHost: x\r\nA: " + big[:17000]}, closing("431 Request Header Fields Too Large")},
		{"another version", []string{"GET / HTTP/2.0\r\n\r\n"}, closing("505 HTTP Version Not Supported")},
		{"chunks", []string{"POST / HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: Chunked\r\n\r\nC\r\nproduct,3,1,\r", "\n1;x=y\r\n5\r\n0\r\nA: b\r\n\r\n" + get("/product/3")}, answer("200 OK", "stocked") + answer("200 OK", "5")},
		{"chunks that do not end", []string{"POST / HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nabc\r\n0\r\n\r\n"}, bad},
		{"chunks and a length", []string{"POST / HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked\r\nContent-Length: 1\r\n\r\n0\r\n\r\n"}, bad},
		{"chunks too large", []string{"POST / HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked\r\n\r\nfffffff\r\n" + big}, closing("413 Request Entity Too Large")},
		{"another coding", []string{"POST / HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: gzip\r\n\r\n"}, closing("501 Not Implemented")},
		{"two lengths", []string{"POST / HTTP/1.1\r\nHost: x\r\nContent-Length: 1\r\nContent-Length: 1\r\n\r\nx"}, bad},
		{"a name with a blank", []string{"POST / HTTP/1.1\r\nHost: x\r\nContent-Length : 1\r\n\r\nx"}, bad},
		{"lines without a return", []string{"GET / HTTP/1.1\r\nHost: x\r\nA: b\nB: c\r\n\r\n"}, bad},
		{"a path that is no ASCII", []string{"GET /customer/\xc3\xa9 HTTP/1.1\r\nHost: x\r\n\r\n"}, bad},
		{"a path with a command to a terminal", []string{"GET /\x1b[2J HTTP/1.1\r\nHost: x\r\n\r\n"}, bad},
		{"a method that is no word", []string{"G\xff /customer/1 HTTP/1.1\r\nHost: x\r\n\r\n"}, bad},
		{"nonsense", []string{"\x00\x01\r\n\r\n"}, bad},
	} {
		if got := s.answer(len(c.out), c.in...); got != c.out {
			t.Errorf("%s: got %.300q, want %.300q", c.name, got, c.out)
		}
	}
}

// A server that is killed at any moment, and whose log may end in half a
// record, has after a restart all that it ever answered.
func TestServiceSurvivesCrashes(t *testing.T) {
	s := serveShop(t)
	r := rand.New(rand.NewSource(3))
	money, left := 1000000, 1000000
	if got := s.talk(post("customer,1,1000000") + post("product,7,2,1000000")); !strings.HasSuffix(got, "stocked") {
		t.Fatal(got)
	}
	for range 8 {
		c, err := net.Dial("tcp", s.address())
		if err != nil {
			t.Fatal(err)
		}
		n := 1 + r.Intn(400)
		io.WriteString(c, strings.Repeat(post("order,1,7,1"), n))
		// Take some answers and crash while the others are on their way.
		seen, buf, want := 0, make([]byte, 4096), r.Intn(n+1)
		c.SetReadDeadline(time.Now().Add(2 * time.Second))
		for text := ""; seen < want; {
			k, err := c.Read(buf)
			if err != nil {
				t.Fatal(err)
			}
			text += string(buf[:k])
			seen = strings.Count(text, " costs 2")
		}
		s.kill()
		c.Close()
		log, err := os.ReadFile(s.log)
		if err != nil {
			t.Fatal(err)
		}
		if torn := r.Intn(60); torn > 0 {
			os.WriteFile(s.log, append(log, log[:torn]...), 0o600)
		}
		s.start()
		var m, l int
		out := s.talk("GET /customer/1 HTTP/1.1\r\nHost: x\r\n\r\nGET /product/7 HTTP/1.1\r\nHost: x\r\nConnection: close\r\n\r\n")
		parts := strings.Split(out, "\r\n\r\n")
		if len(parts) != 3 {
			t.Fatalf("got %q", out)
		}
		fmt.Sscanf(parts[1], "%d", &m)
		fmt.Sscanf(parts[2], "%d", &l)
		done := left - l
		if done < seen || done > n || money-m != 2*done {
			t.Fatalf("%d orders were answered and %d sent, but money went from %d to %d and stock from %d to %d", seen, n, money, m, left, l)
		}
		money, left = m, l
	}
}

const notesSpec = `use std::encoding::binary
use std::net::http

type Notes(count: int, last: bytes)

fn look(n: Notes, request: http.Request) -> http.Response:
    return http.Response(200, http.Plain, [], n.count.decimal() + ":" + n.last)

fn act(n: Notes, request: http.Request) -> http.Step[Notes]:
    return http.Step(Notes(n.count + 1 if n.count < 1000000 else 0, request.body), http.Response(200, http.Plain, [], "noted"))

fn loaded(saved: bytes) -> Option[Notes]:
    if len(saved) < 4 or not 0 <= binary.readBig(saved, 0, 4) <= 1000000:
        return None
    return Some(Notes(binary.readBig(saved, 0, 4), saved[4:]))

fn after(first: Notes, log: List[http.Request]) -> Notes:
    decreases len(log)
    if len(log) == 0:
        return first
    return act(after(first, log[:len(log) - 1]), log[len(log) - 1]).state

type Notebook(notes: Notes) implements http.Server:
    fn isAfter(self, saved: bytes, log: List[http.Request]) -> bool:
        return self.notes == after(Notes(0, ""), log)
            if saved == ""
            else loaded(saved) is Some and self.notes == after(loaded(saved).value, log)

    fn shown(self, request: http.Request) -> http.Response:
        return look(self.notes, request)

    fn responseTo(self, request: http.Request) -> http.Response:
        return act(self.notes, request).response

    fn canFollow(self, was: Notebook, request: http.Request) -> bool:
        return self.notes == act(was.notes, request).state
`

const notesCode = `impl Notebook:
    count: int
    last: bytes

    represents Notebook(Notes(self.count, self.last))
    invariant 0 <= self.count <= 1000000

    fn empty() -> Notebook:
        ensure result.isAfter("", [])
        return Notebook(0, [])

    proof goesOn(self, was: Notebook, saved: bytes, log: List[http.Request], request: http.Request):
        assert (log + [request])[:len(log)] == log

    fn look(self, request: http.Request) -> http.Response:
        mut body: bytes = []
        int.appendTo(mut body, self.count)
        body.append(":")
        body.append(self.last)
        return http.Response(200, http.Plain, [], body)

    fn act(mut self, request: http.Request) -> http.Response:
        self.count = self.count + 1 if self.count < 1000000 else 0
        self.last = request.body.clone()
        return http.Response(200, http.Plain, [], "noted")

    fn save(self) -> Option[bytes]:
        mut out = binary.toBig64(self.count, 4)
        proof:
            number = out
            binary.comesBack(self.count, 4)
            binary.bigSame(number + self.last, 0, number, 0, 4)
            assert (number + self.last)[4:] == self.last
        out.append(self.last)
        return Some(out)

    fn load(saved: bytes) -> Option[Notebook]:
        if len(saved) < 4:
            return None
        n = binary.readBig(saved, 0, 4)
        if n < 0 or n > 1000000:
            return None
        return Some(Notebook(n, saved[4:].clone()))
`

const notesMain = `use std::net::http
use std::os

fn main(args: List[bytes]) -> int:
    match http.serveLogged(args[0], args[1], Notebook.empty()):
        case Ok:
            return 0
        case Err(why):
            _ = os.stderr().write(f"{why.text()}\n")
            return 1
`

// logRecord is a request as the file of a server holds it.
func logRecord(request string) []byte {
	const at = 1_700_000_000_000
	sum := at % 2147483647
	for _, c := range []byte(request) {
		sum = (sum*16807 + int(c)) % 2147483647
	}
	var out []byte
	for _, n := range []int{len(request), at, sum} {
		for range 7 {
			out = append(out, byte(n))
			n >>= 8
		}
	}
	return append(out, request...)
}

// A record that was cut off ends the file. One that is whole and holds a request that is
// taken no more, as version 0.3.0 could write it, is no end: the server does not start,
// says where it is, and leaves the file as it is.
func TestServiceLosesNoRequestOfItsFile(t *testing.T) {
	t.Parallel()
	s := serveFiles(t, map[string]string{"spec.sa": notesSpec, "notes.sa": notesCode, "main.sa": notesMain})
	s.kill()
	note := func(path, body string) []byte {
		return logRecord(fmt.Sprintf("POST %s HTTP/1.1\r\nHost: x\r\nContent-Length: %d\r\n\r\n%s", path, len(body), body))
	}
	good, saved := append(note("/", "one"), note("/a?b", "two")...), append([]byte("saved:\n"), logRecord("\x00\x00\x00\x05five")...)
	for _, c := range []struct {
		name string
		log  []byte
		at   int // where it stops, or -1
		says string
	}{
		{"whole", good, -1, "2:two"},
		{"cut off", append(slices.Clone(good), note("/", "three")[:40]...), -1, "2:two"},
		{"cut off in the request that is taken no more", append(slices.Clone(good), note("/\xe9", "three")[:40]...), -1, "2:two"},
		{"saved", append(slices.Clone(saved), good...), -1, "7:two"},
		{"in the middle", slices.Concat(good, note("/\xe9", "x"), good), len(good), ""},
		{"at the end", slices.Concat(good, note("/\x1b[2J", "x")), len(good), ""},
		{"behind a saved state", slices.Concat(saved, good, note("/é", "x"), good), len(saved) + len(good), ""},
	} {
		if err := os.WriteFile(s.log, c.log, 0o600); err != nil {
			t.Fatal(err)
		}
		if c.at < 0 {
			s.start()
			if got := s.talk("GET / HTTP/1.1\r\nHost: x\r\nConnection: close\r\n\r\n"); !strings.HasSuffix(got, "\r\n\r\n"+c.says) {
				t.Errorf("%s: %q", c.name, got)
			}
			s.kill()
			continue
		}
		ctx, cancel := context.WithTimeout(t.Context(), 20*time.Second)
		out, err := exec.CommandContext(ctx, s.exe, s.address(), s.log).CombinedOutput()
		cancel()
		if want := fmt.Sprintf("the file of the server cannot be read from byte %d on, and stays as it is\n", c.at); err == nil || string(out) != want {
			t.Errorf("%s: %v, %q", c.name, err, out)
		}
		if now, err := os.ReadFile(s.log); err != nil || !bytes.Equal(now, c.log) {
			t.Errorf("%s: the file has changed, %v", c.name, err)
		}
	}
}

// The file of a server that saves its state stays short, and has all that was
// answered whenever the server is killed.
func TestServiceSavesItsState(t *testing.T) {
	changeServer(t, "const longest = 67108864", "const longest = 2000")
	s := serveFiles(t, map[string]string{"spec.sa": notesSpec, "notes.sa": notesCode, "main.sa": notesMain})
	r := rand.New(rand.NewSource(4))
	count, saved := 0, 0
	for range 12 {
		c, err := net.Dial("tcp", s.address())
		if err != nil {
			t.Fatal(err)
		}
		n, seen, want := 0, 0, 50+r.Intn(300)
		c.SetDeadline(time.Now().Add(10 * time.Second))
		for text, buf := "", make([]byte, 4096); seen < want; {
			if seen == n {
				for range 20 {
					n++
					io.WriteString(c, post(fmt.Sprint("note ", count+n)))
				}
			}
			k, err := c.Read(buf)
			if err != nil {
				t.Fatal(err)
			}
			text += string(buf[:k])
			seen = strings.Count(text, "noted")
		}
		s.kill()
		c.Close()
		log, err := os.ReadFile(s.log)
		if err != nil {
			t.Fatal(err)
		}
		if strings.HasPrefix(string(log), "saved:\n") {
			saved++
		}
		if most := 2000 + 2*20*100; len(log) > most {
			t.Errorf("the file has %d bytes", len(log))
		}
		if torn := r.Intn(60); torn > 0 {
			os.WriteFile(s.log, append(log, log[max(len(log)-torn, 0):]...), 0o600)
		}
		s.start()
		now, last := 0, 0
		if _, err := fmt.Sscanf(strings.SplitN(s.talk("GET / HTTP/1.1\r\nHost: x\r\nConnection: close\r\n\r\n")+"\r\n\r\n", "\r\n\r\n", 2)[1], "%d:note %d", &now, &last); err != nil && now > 0 {
			t.Fatal(err)
		}
		if now != last || now < count+seen || now > count+n {
			t.Fatalf("%d notes were there, %d more answered and %d sent, and now there are %d, and the last is %d", count, seen, n, now, last)
		}
		count = now
	}
	if saved < 6 {
		t.Errorf("only %d files had a saved state", saved)
	}
	s.kill()
	log, err := os.ReadFile(s.log)
	if err != nil {
		t.Fatal(err)
	}
	if !strings.HasPrefix(string(log), "saved:\n") {
		t.Skip("the last file has no saved state")
	}
	log[30] ^= 1 // what is damaged is not taken for a new beginning
	os.WriteFile(s.log, log, 0o600)
	if out, err := exec.Command(s.exe, s.address(), s.log).CombinedOutput(); err == nil || !strings.Contains(string(out), "cannot be read from byte 0 on") {
		t.Errorf("a damaged file: %v, %s", err, out)
	}
}
