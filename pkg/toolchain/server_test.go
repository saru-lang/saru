package toolchain

import (
	"bufio"
	"bytes"
	"fmt"
	"io"
	"net"
	"net/http"
	"path/filepath"
	"runtime"
	"strings"
	"sync"
	"sync/atomic"
	"syscall"
	"testing"
	"time"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/std"
)

// site has a server whose handler gives back what it gets, or takes its time.
// For some paths it needs more stack or memory than there is.
// It gives how many requests its handler answered, or -1000 if it left a file
// open.
const site = `
use std::net
use std::net::http
use std::strconv
use std::syscall
use std::time
fn deep(n: int) -> int:
    decreases n
    if n <= 0:
        return 0
    text = strconv.intText(n)
    r = deep(n - 1)
    return r + len(text) if r < 1000 else r
type Site(seen: Sender[int]) implements http.Handler
impl Site:
    seen: Sender[int]
    fn isRight(self, r: http.Request, a: http.Response) -> bool:
        return a.status == 200
    fn serve(self, r: http.Request, client: net.Address) -> http.Response:
        _ = self.seen.send(2 if r.target == "/quit" else 1)
        if r.target == "/slow":
            _ = time.sleep(400 * time.millisecond)
        mut body: bytes = []
        if r.target == "/large":
            for _ in range(1000000):
                body.push('x')
        if r.target == "/deep":
            strconv.appendInt(mut body, deep(1000000000))
        if r.target == "/huge":
            body.reserve(1 << 55)
        body.append(r.method)
        body.push(' ')
        body.append(r.target)
        body.push(' ')
        body.append(r.body)
        return http.Response(200, http.Plain, [], body)
fn total(seen: Receiver[int], l: net.Listener) -> int:
    mut n = 0
    for one in seen:
        if one == 2:
            l.stop()
        if n < 1000000000:
            n += 1
    return n
fn nextFile() -> int:
    file = syscall.openTo("/dev/null\0", 0, 0)
    _ = syscall.close(file)
    return file
fn run(idle: int, read: int, write: int) -> int:
    require idle > 0 and read > 0 and write > 0
    match net.listen("127.0.0.1:0"):
        case Ok(l):
            a = l.address()
            mut out: bytes = []
            strconv.appendInt(mut out, a.port)
            out.push('\n')
            _ = syscall.put(1, out)
            seen, all_ = channel[int](100)
            t = spawn total(all_, l)
            all_.close()
            http.serveWith(l, Site(seen), http.Limits(idle * time.millisecond, read * time.millisecond, write * time.millisecond))
            return t.wait()
        case Err(_):
            return -1
impl site(idle: int, read: int, write: int, path: bytes) -> int:
    first = nextFile()
    n = run(idle, read, write)
    return n if nextFile() <= first + 3 else -1000
`

const siteSpec = "fn site(idle: int, read: int, write: int, path: bytes) -> int:\n    require idle > 0 and read > 0 and write > 0\n    ensure true\n"

// says sends text over a new connection and gives all that comes back.
func (r *running) says(text string) string {
	r.t.Helper()
	c := r.dial()
	defer c.Close()
	go func() {
		io.WriteString(c, text)
	}()
	got, err := io.ReadAll(c)
	if err != nil {
		r.t.Error(err)
	}
	return string(got)
}

func ok(body string, more string) string {
	return fmt.Sprintf("HTTP/1.1 200 OK\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: %d\r\n%s\r\n%s", len(body), more, body)
}

// It runs alone, because TestSockets can fill all the memory that the system
// has for connections, and clients then fail to send.
func TestServer(t *testing.T) {
	target := tested(t)
	exe := filepath.Join(t.TempDir(), "site")
	prog, d := frontend.Load(&frontend.Package{Files: map[string]string{"a.sa": site, "spec.sa": siteSpec}, Std: true, Shown: true}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	code, err := executable(prog, prog.Fn("site"), native.Options{CheckMemory: true, Target: target})
	if err != nil {
		t.Fatal(err)
	}
	if err := writeProgram(exe, code); err != nil {
		t.Fatal(err)
	}

	t.Run("clients of Go", func(t *testing.T) {
		r := serving(t, exe, 0, "60000", "30000", "30000")
		client := &http.Client{Transport: &http.Transport{MaxIdleConnsPerHost: 50}, Timeout: 30 * time.Second}
		var all sync.WaitGroup
		for i := range 50 {
			all.Go(func() {
				for k := range 20 {
					body := strings.Repeat(fmt.Sprint(i, k), []int{0, 1, 30, 20000}[k%4])
					var from io.Reader = strings.NewReader(body)
					if k%8 > 3 {
						from = io.MultiReader(from) // of no known length, so it comes in chunks
					}
					a, err := client.Post(fmt.Sprintf("http://%s/%d/%d", r.address, i, k), "text/plain", from)
					if err != nil {
						t.Error(err)
						return
					}
					got, err := io.ReadAll(a.Body)
					a.Body.Close()
					if want := fmt.Sprintf("POST /%d/%d %s", i, k, body); err != nil || string(got) != want {
						t.Errorf("%d bytes, not %d, %v", len(got), len(want), err)
					}
				}
			})
		}
		all.Wait()
		client.CloseIdleConnections()
		r.says("GET /quit HTTP/1.0\r\n\r\n")
		r.ends(1001)
	})
	t.Run("those that need too much", func(t *testing.T) {
		r := serving(t, exe, 0, "60000", "30000", "30000")
		var all sync.WaitGroup
		for i := range 40 {
			all.Go(func() {
				path := []string{"/deep", "/a", "/huge", "/b"}[i%4]
				want := ""
				if i%2 == 1 {
					want = ok("GET "+path+" ", "Connection: close\r\n")
				}
				if got := r.says("GET " + path + " HTTP/1.0\r\n\r\n"); got != want {
					t.Errorf("%s gives %q", path, got)
				}
			})
		}
		all.Wait()
		r.says("GET /quit HTTP/1.0\r\n\r\n")
		r.ends(41)
	})
	t.Run("words", func(t *testing.T) {
		r := serving(t, exe, 0, "60000", "30000", "30000")
		const end = "Connection: close\r\n"
		var many, answers strings.Builder
		for i := range 5000 {
			fmt.Fprintf(&many, "GET /%d HTTP/1.1\r\n\r\n", i)
			answers.WriteString(ok(fmt.Sprintf("GET /%d ", i), ""))
		}
		long := strings.Repeat("a", 17000)
		for name, c := range map[string]struct{ says, status, want string }{
			"one":              {"GET /a HTTP/1.1\r\nConnection: close\r\n\r\n", "", ok("GET /a ", end)},
			"the old version":  {"GET /a HTTP/1.0\r\n\r\n", "", ok("GET /a ", end)},
			"a head only":      {"HEAD /a HTTP/1.0\r\n\r\n", "", strings.TrimSuffix(ok("HEAD /a ", end), "HEAD /a ")},
			"in order":         {many.String() + "GET /a HTTP/1.0\r\n\r\n", "", answers.String() + ok("GET /a ", end)},
			"nothing after":    {"GET /a HTTP/1.0\r\n\r\nGET /b HTTP/1.1\r\n\r\n", "", ok("GET /a ", end)},
			"no request":       {"hello\r\n\r\n", "400", ""},
			"after a good one": {"GET /a HTTP/1.1\r\n\r\nhello\r\n\r\n", "400", ok("GET /a ", "")},
			"a long head":      {"GET /a HTTP/1.1\r\nA: " + long + "\r\n\r\n", "431", ""},
			"a long body":      {"POST /a HTTP/1.1\r\nContent-Length: 1048577\r\n\r\n", "413", ""},
			"two lengths":      {"POST /a HTTP/1.1\r\nContent-Length: 1\r\nContent-Length: 2\r\n\r\nab", "400", ""},
			"another version":  {"GET /a HTTP/2.0\r\n\r\n", "505", ""},
		} {
			got := r.says(c.says)
			rest, good := strings.CutPrefix(got, c.want)
			if !good || c.status == "" && rest != "" || !strings.HasPrefix(rest, strings.TrimSpace("HTTP/1.1 "+c.status)) && c.status != "" {
				t.Errorf("%s: got %d bytes, %.200q", name, len(got), got)
			}
		}
		r.says("GET /quit HTTP/1.0\r\n\r\n")
		r.ends(5000 + 6 + 1)
	})
	t.Run("slow and silent", func(t *testing.T) {
		r := serving(t, exe, 0, "300", "600", "600")
		var all sync.WaitGroup
		for i := range 90 {
			all.Go(func() {
				start, least := time.Now(), 250*time.Millisecond // the server may take the connection before dial returns
				c := r.dial()
				defer c.Close()
				switch i % 3 {
				case 0: // says nothing
				case 1: // never comes to an end
					least = 500 * time.Millisecond
					go func() {
						for {
							if _, err := io.WriteString(c, "GET"); err != nil {
								return
							}
							time.Sleep(50 * time.Millisecond)
						}
					}()
				case 2: // falls silent after an answer
					io.WriteString(c, "GET /a HTTP/1.1\r\n\r\n")
					want := ok("GET /a ", "")
					if n, err := io.ReadFull(c, make([]byte, len(want))); err != nil {
						t.Error(n, err)
					}
				}
				n, err := c.Read(make([]byte, 1))
				if took := time.Since(start); n != 0 || err == nil || took < least || took > 5*time.Second {
					t.Errorf("client %d: %d, %v after %v", i, n, err, took)
				}
			})
		}
		all.Wait()
		r.says("GET /quit HTTP/1.0\r\n\r\n")
		r.ends(31)
	})
	t.Run("gone", func(t *testing.T) {
		r := serving(t, exe, 0, "2000", "1000", "1000")
		var all sync.WaitGroup
		for i := range 200 {
			all.Go(func() {
				c := r.dial()
				defer c.Close()
				switch i % 4 {
				case 0: // in the middle of a request
					io.WriteString(c, "POST /a HTTP/1.1\r\nContent-Length: 1000\r\n\r\nabc")
				case 1: // while the handler works
					io.WriteString(c, "GET /slow HTTP/1.1\r\n\r\n")
				case 2: // in the middle of a large answer, and roughly
					io.WriteString(c, strings.Repeat("GET /large HTTP/1.1\r\n\r\n", 20))
					io.ReadFull(c, make([]byte, 100000))
					c.SetLinger(0)
				case 3: // without reading any of it
					io.WriteString(c, strings.Repeat("GET /large HTTP/1.1\r\n\r\n", 20))
				}
				time.Sleep(20 * time.Millisecond)
			})
		}
		all.Wait()
		if got := r.says("GET /a HTTP/1.0\r\n\r\n"); got != ok("GET /a ", "Connection: close\r\n") {
			t.Errorf("got %q", got)
		}
		r.says("GET /quit HTTP/1.0\r\n\r\n")
		if n := r.served(); n < 52 {
			t.Errorf("the server gave %d", n)
		}
	})
	t.Run("shutdown", func(t *testing.T) {
		r := serving(t, exe, 0, "60000", "30000", "30000")
		var all sync.WaitGroup
		var ready sync.WaitGroup
		ready.Add(150)
		for i := range 150 {
			all.Go(func() {
				c := r.dial()
				defer c.Close()
				if i%3 == 0 { // open without a request
					io.WriteString(c, "GET /a HTTP/1.1\r\n\r\n")
					io.ReadFull(c, make([]byte, len(ok("GET /a ", ""))))
					ready.Done()
				} else { // asked before the end, answered after it
					io.WriteString(c, "GET /slow HTTP/1.1\r\n\r\n")
					ready.Done()
				}
				want := ""
				if i%3 != 0 {
					want = ok("GET /slow ", "")
				}
				if got, err := io.ReadAll(c); string(got) != want || err != nil {
					t.Errorf("got %q, %v", got, err)
				}
			})
		}
		ready.Wait()
		time.Sleep(150 * time.Millisecond)
		start := time.Now()
		r.says("GET /quit HTTP/1.0\r\n\r\n")
		all.Wait()
		r.ends(151)
		if took := time.Since(start); took > 5*time.Second {
			t.Error("the end took", took)
		}
		if c, err := net.Dial("tcp", r.address); err == nil {
			c.Close()
			t.Error("a connection after the end")
		}
	})
	t.Run("few files", func(t *testing.T) {
		r := serving(t, exe, 30, "60000", "30000", "30000")
		var all sync.WaitGroup
		var answered atomic.Int64
		for range 100 {
			all.Go(func() {
				for {
					c := r.dial()
					io.WriteString(c, "GET /a HTTP/1.0\r\n\r\n")
					got, err := io.ReadAll(c)
					c.Close()
					if string(got) == ok("GET /a ", "Connection: close\r\n") {
						answered.Add(1)
						return
					}
					// macOS drops a connection for which there is no file
					if runtime.GOOS != "darwin" || len(got) > 0 || err != nil && !strings.Contains(err.Error(), syscall.ECONNRESET.Error()) {
						t.Errorf("got %q, %v", got, err)
						return
					}
				}
			})
		}
		all.Wait()
		r.says("GET /quit HTTP/1.0\r\n\r\n")
		r.ends(int(answered.Load()) + 1)
	})
}

// The example counts every vote of many clients once.
func TestPoll(t *testing.T) {
	t.Parallel()
	prog, d := frontend.Load(&frontend.Package{Files: load(t, "../../examples/poll"), Shown: true}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	target := tested(t)
	code, err := executable(prog, prog.Fn("poll"), native.Options{CheckMemory: true, Target: target})
	if err != nil {
		t.Fatal(err)
	}
	exe := filepath.Join(t.TempDir(), "poll")
	if err := writeProgram(exe, code); err != nil {
		t.Fatal(err)
	}
	free, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	address := free.Addr().String()
	free.Close()
	type end struct {
		out string
		err error
	}
	ended := make(chan end, 1)
	go func() {
		out, err := output(t, exe, address[strings.LastIndex(address, ":")+1:])
		ended <- end{out, err}
	}()
	ask := func(method, path string) string {
		for range 100 {
			q, _ := http.NewRequest(method, "http://"+address+path, nil)
			a, err := http.DefaultClient.Do(q)
			if err != nil {
				time.Sleep(20 * time.Millisecond) // it may not listen yet
				continue
			}
			body, _ := io.ReadAll(bufio.NewReader(a.Body))
			a.Body.Close()
			return string(bytes.TrimSpace(body))
		}
		return "no answer"
	}
	if got := ask("GET", "/tea"); got != "0" {
		t.Fatalf("got %q", got)
	}
	var all sync.WaitGroup
	for i := range 40 {
		all.Go(func() {
			for range 25 {
				ask("POST", []string{"/tea", "/coffee", "/tea", "/water"}[i%4])
			}
		})
	}
	all.Wait()
	if got := ask("GET", "/tea"); got != "500" {
		t.Errorf("got %q", got)
	}
	ask("POST", "/close")
	if e := <-ended; e.err != nil || strings.TrimSpace(e.out) != "tea: 500\ncoffee: 250" {
		t.Errorf("got %q, %v", e.out, e.err)
	}
}
