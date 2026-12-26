package toolchain

import (
	"bufio"
	"context"
	"encoding/binary"
	"fmt"
	"io"
	"net"
	"net/http"
	"net/http/cgi"
	"net/http/fcgi"
	"net/http/httptest"
	"net/http/httputil"
	"net/textproto"
	"net/url"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"sync"
	"testing"
	"time"
)

// A copy of this program with this variable is a program of a web server.
const asScript = "SARU_TEST_SCRIPT"

func init() {
	if os.Getenv(asScript) == "" {
		return
	}
	if err := cgi.Serve(http.HandlerFunc(tells)); err != nil {
		os.Exit(1)
	}
	os.Exit(0)
}

// tells answers with what it knows of a request.
func tells(w http.ResponseWriter, r *http.Request) {
	body, _ := io.ReadAll(r.Body)
	w.Header().Set("X-Own", "a")
	w.Header().Add("X-Own", "b")
	w.Header().Set("Content-Type", "text/x-own")
	w.WriteHeader(201)
	client, _, _ := net.SplitHostPort(r.RemoteAddr)
	fmt.Fprintf(w, "%s %s %s %s %q %q %s", r.Method, r.URL.RequestURI(), r.Host, client, r.Header["X-Two"], r.Header["Cookie"], body)
}

const gateways = `use std::net
use std::net::http
use std::net::http::cgi
use std::net::http::fcgi
use std::net::http::httputil
use std::net::netip
use std::net::textproto
use std::net::url
use std::strings
use std::time

type Tells(own: bytes) implements http.Handler

impl Tells:
    own: bytes

    fn right(self, r: http.Request, a: http.Response) -> bool:
        return true

    fn serve(self, r: http.Request, client: net.Addr) -> http.Response:
        mut hs: List[textproto.Header] = []
        hs.push(textproto.Header("X-Own", "a"))
        hs.push(textproto.Header("X-Own", "b"))
        mut body: bytes = []
        body.append(r.method)
        body.push(' ')
        body.append(r.path)
        body.push(' ')
        match http.header(r, "Host"):
            case Some(host):
                body.append(host)
            case None:
                pass
        body.push(' ')
        if len(client.ip) == 4 or len(client.ip) == 16:
            body.append(netip.format(client.ip))
        body.push(' ')
        match http.header(r, "X-Two"):
            case Some(two):
                body.append(two)
            case None:
                pass
        body.push(' ')
        match http.header(r, "Cookie"):
            case Some(cookies):
                body.append(cookies)
            case None:
                pass
        body.push(' ')
        body.append(r.body)
        return http.Response(201, http.Other("text/x-own"), hs, body)

# "child" for a program of a web server, or the kind of server, its address, and
# what it needs, each in a line.
impl f(s: bytes):
    parts = strings.split(s, '\n')
    if s == "child":
        _ = cgi.serve(Tells("own"))
    if len(parts) < 3:
        return
    if parts[0] == "cgi":
        mut variables: List[bytes] = []
        variables.push("SARU_TEST_SCRIPT=1")
        mut args: List[bytes] = []
        if len(parts) > 3:
            args.push(parts[3].clone())
        _ = http.listenAndServe[cgi.Script](parts[1], cgi.Script(parts[2].clone(), args, "/base", "", variables, false))
        return
    if parts[0] == "fcgi":
        match net.listen(parts[1]):
            case Ok(l):
                fcgi.serve[Tells](l, Tells("own"))
            case Err(_):
                pass
        return
    match url.parse(parts[2]):
        case Some(to):
            if httputil.isTarget(to):
                _ = http.listenAndServe[httputil.Proxy](parts[1], httputil.proxyWith(to, parts[0] == "behind", false, 700 * time.millisecond, 3000000))
        case None:
            pass
`

// gateway starts one of the servers and gives its address.
func gateway(t *testing.T, exe, kind, more string) string {
	t.Helper()
	address := "127.0.0.1:" + freePort(t)
	file := filepath.Join(t.TempDir(), "in")
	if err := os.WriteFile(file, []byte(kind+"\n"+address+"\n"+more), 0o644); err != nil {
		t.Fatal(err)
	}
	ctx, stop := context.WithTimeout(t.Context(), 40*time.Second)
	cmd := exec.CommandContext(ctx, exe, file)
	if err := cmd.Start(); err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() {
		stop()
		cmd.Wait()
	})
	for range 200 {
		if c, err := net.Dial("tcp", address); err == nil {
			c.Close()
			return address
		}
		time.Sleep(10 * time.Millisecond)
	}
	t.Fatal("no server")
	return ""
}

// ask sends a request and gives the status, some headers and the body.
func ask(t *testing.T, method, address string, body string, headers ...string) string {
	t.Helper()
	r, err := http.NewRequest(method, address, strings.NewReader(body))
	if err != nil {
		t.Fatal(err)
	}
	for i := 0; i < len(headers); i += 2 {
		r.Header.Add(headers[i], headers[i+1])
	}
	r.Host = "example.org"
	client := http.Client{Transport: &http.Transport{DisableCompression: true}, Timeout: 20 * time.Second,
		CheckRedirect: func(*http.Request, []*http.Request) error { return http.ErrUseLastResponse }}
	defer client.CloseIdleConnections()
	a, err := client.Do(r)
	if err != nil {
		t.Fatal(err)
	}
	defer a.Body.Close()
	got, err := io.ReadAll(a.Body)
	if err != nil {
		t.Fatal(err)
	}
	return fmt.Sprintf("%d %q %q %q %s", a.StatusCode, a.Header["Content-Type"], a.Header["X-Own"], a.Header["Location"], got)
}

// Each server stands where one of Go's could, with the same programs or servers
// behind it, and answers the same.
func TestGateways(t *testing.T) {
	t.Parallel()
	exe := program(t, gateways, "fn f(s: bytes):\n    ensure true\n", "f")
	t.Run("scripts", func(t *testing.T) { scripts(t, exe) })
	t.Run("programs", func(t *testing.T) { programs(t, exe) })
	t.Run("proxy", func(t *testing.T) { proxies(t, exe) })
	t.Run("closing", func(t *testing.T) { closings(t, exe) })
}

// closings opens connections and closes them in every way ahead of each request, whose
// connection then gets the number that one of those had in the server. The server has
// nobody to hand the request to, and says so.
func closings(t *testing.T, exe string) {
	address := gateway(t, exe, "front", "http://127.0.0.1:"+freePort(t))
	var all sync.WaitGroup
	for range 8 {
		all.Go(func() {
			for i := range 40 {
				c, err := net.Dial("tcp", address)
				if err != nil {
					t.Error(err)
					return
				}
				switch i % 4 {
				case 1:
					c.(*net.TCPConn).SetLinger(0) // so that it is reset
				case 2:
					io.WriteString(c, "GET / HTTP/1.1\r\nHo")
				case 3:
					io.WriteString(c, "GET / HTTP/1.1\r\nHost: a\r\n\r\n")
				}
				c.Close()
				a, err := (&http.Transport{DisableKeepAlives: true}).RoundTrip(httptest.NewRequest("GET", "http://"+address+"/", nil))
				if err != nil {
					t.Error(err)
					return
				}
				if a.Body.Close(); a.StatusCode != 502 {
					t.Error(a.Status)
				}
			}
		})
	}
	all.Wait()
}

func scripts(t *testing.T, exe string) {
	child := filepath.Join(t.TempDir(), "child")
	if err := os.WriteFile(child, []byte("child"), 0o644); err != nil {
		t.Fatal(err)
	}
	self, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	asks := func(address string) []string {
		large := strings.Repeat("0123456789", 100000)
		var all []string
		for _, a := range []string{
			ask(t, "POST", address+"/base/a%20b?c=d&e", "body", "X-Two", "1", "X-Two", "2", "Cookie", "f=g", "Cookie", "h=i", "Proxy", "evil"),
			ask(t, "GET", address+"/base", ""),
			ask(t, "PUT", address+"/base/large", large),
		} {
			all = append(all, a)
		}
		return all
	}
	host := httptest.NewServer(&cgi.Handler{Path: self, Root: "/base", Env: []string{asScript + "=1"}})
	defer host.Close()
	want := asks(host.URL)
	if !strings.HasPrefix(want[0], `201 ["text/x-own"] ["a" "b"] [] POST /base/a%20b?c=d&e example.org 127.0.0.1 `) {
		t.Fatal(want[0])
	}
	if got := asks("http://" + gateway(t, exe, "cgi", self)); !slices.Equal(got, want) {
		t.Fatalf("a program of Go says\n%.300q, not\n%.300q", got, want)
	}
	plain := func(all []string) []string {
		for i := range all {
			all[i] = strings.NewReplacer(`["1, 2"]`, "1, 2", `["f=g; h=i"]`, "f=g; h=i", "127.0.0.1 [] []", "127.0.0.1  ").Replace(all[i])
		}
		return all
	}
	want = plain(want)
	ours := httptest.NewServer(&cgi.Handler{Path: exe, Args: []string{child}, Root: "/base"})
	defer ours.Close()
	if got := asks(ours.URL); !slices.Equal(got, want) {
		t.Fatalf("under Go, a program says\n%.300q, not\n%.300q", got, want)
	}
	if got := asks("http://" + gateway(t, exe, "cgi", exe+"\n"+child)); !slices.Equal(got, want) {
		t.Fatalf("a program says\n%.300q, not\n%.300q", got, want)
	}
	for _, wrong := range []string{"/usr/bin/true", "/nowhere"} {
		if got := ask(t, "GET", "http://"+gateway(t, exe, "cgi", wrong)+"/base", ""); !strings.HasPrefix(got, "50") {
			t.Fatalf("%s: %s", wrong, got)
		}
	}
}

// record is one of FastCGI.
func record(kind, id int, data string) string {
	fill := (8 - len(data)%8) % 8
	return string([]byte{1, byte(kind), byte(id >> 8), byte(id), byte(len(data) >> 8), byte(len(data)), byte(fill), 0}) + data + strings.Repeat("\x00", fill)
}

// asking has the records of a request.
func asking(id int, stays bool, body string, variables ...string) string {
	keep := "\x00"
	if stays {
		keep = "\x01"
	}
	var pairs strings.Builder
	for _, v := range variables {
		name, value, _ := strings.Cut(v, "=")
		for _, n := range []int{len(name), len(value)} {
			if n < 128 {
				pairs.WriteByte(byte(n))
			} else {
				pairs.Write(binary.BigEndian.AppendUint32(nil, uint32(n)|1<<31))
			}
		}
		pairs.WriteString(name + value)
	}
	all := record(1, id, "\x00\x01"+keep+"\x00\x00\x00\x00\x00")
	for kind, text := range []string{pairs.String(), body} {
		for len(text) > 0 {
			n := min(len(text), 60001)
			all += record(4+kind, id, text[:n])
			text = text[n:]
		}
		all += record(4+kind, id, "")
	}
	return all
}

// heard sends records and gives what each request got until n of them are over,
// and what is said of none. closes says that the connection has to end then.
func heard(t *testing.T, address, text string, n int, closes bool) map[int]string {
	t.Helper()
	c, err := net.Dial("tcp", address)
	if err != nil {
		t.Fatal(err)
	}
	defer c.Close()
	c.SetDeadline(time.Now().Add(20 * time.Second))
	go io.WriteString(c, text)
	outs, all := map[int]string{}, map[int]string{}
	in := bufio.NewReader(c)
	for len(all) < n {
		head := make([]byte, 8)
		if _, err := io.ReadFull(in, head); err != nil {
			t.Fatal(err, all)
		}
		data := make([]byte, int(head[4])<<8+int(head[5])+int(head[6]))
		if _, err := io.ReadFull(in, data); err != nil {
			t.Fatal(err)
		}
		id, data := int(head[2])<<8+int(head[3]), data[:len(data)-int(head[6])]
		switch head[1] {
		case 6:
			outs[id] += string(data)
		case 3:
			all[id] = fmt.Sprintf("%v ", data[:5])
			if outs[id] != "" {
				r := textproto.NewReader(bufio.NewReader(strings.NewReader(outs[id])))
				h, err := r.ReadMIMEHeader()
				if err != nil {
					t.Fatal(err)
				}
				body, _ := io.ReadAll(r.R)
				all[id] += fmt.Sprintf("%.3s %q %q %s", h.Get("Status"), h["Content-Type"], h["X-Own"], body)
			}
		default:
			all[id] = fmt.Sprintf("%d %q", head[1], data)
		}
	}
	if closes {
		if b, err := in.ReadByte(); err != io.EOF {
			t.Errorf("the connection goes on with %d, %v", b, err)
		}
	}
	return all
}

func programs(t *testing.T, exe string) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	defer l.Close()
	go fcgi.Serve(l, http.HandlerFunc(tells))
	ours := gateway(t, exe, "fcgi", "")
	common := []string{"SERVER_PROTOCOL=HTTP/1.1", "HTTP_HOST=example.org", "REMOTE_ADDR=10.1.2.3", "REMOTE_PORT=80", "HTTP_X_TWO=1, 2", "HTTP_COOKIE=f=g; h=i"}
	with := func(more ...string) []string { return append(slices.Clone(common), more...) }
	large := strings.Repeat("0123456789", 100000)
	for name, c := range map[string]struct {
		text   string
		n      int
		closes bool
	}{
		"one": {asking(1, false, "body", with("REQUEST_METHOD=POST", "REQUEST_URI=/a%20b?c=d&e", "CONTENT_LENGTH=4")...), 1, true},
		"two": {asking(7, true, large, with("REQUEST_METHOD=PUT", "REQUEST_URI=/large", "CONTENT_LENGTH=1000000")...) +
			asking(300, true, "", with("REQUEST_METHOD=GET", "REQUEST_URI=/"+large[:3000])...), 2, false},
	} {
		want, got := heard(t, l.Addr().String(), c.text, c.n, c.closes), heard(t, ours, c.text, c.n, c.closes)
		for id, a := range want {
			a = strings.NewReplacer(`["1, 2"]`, "1, 2", `["f=g; h=i"]`, "f=g; h=i").Replace(a)
			if !strings.Contains(a, "[0 0 0 0 0] 201 ") || got[id] != a {
				t.Errorf("%s, %d: %.300q, not %.300q", name, id, got[id], a)
			}
		}
	}
	// Requests between each other's records, one that the server gives up, one
	// for another role, and what the server asks about the program.
	a, b := asking(1, true, "", with("REQUEST_METHOD=GET", "REQUEST_URI=/1")...), asking(2, true, "", with("REQUEST_METHOD=GET", "REQUEST_URI=/2")...)
	got := heard(t, ours, a[:16]+b[:16]+asking(3, true, "")[:16]+record(2, 3, "")+record(1, 4, "\x00\x02\x01\x00\x00\x00\x00\x00")+
		record(9, 0, "\x0f\x00FCGI_MPXS_CONNS")+a[16:]+b[16:], 5, false)
	for id, want := range []string{`10 "\x0f\x01FCGI_MPXS_CONNS1"`, "GET /1 example.org 10.1.2.3 1, 2 f=g; h=i ", "GET /2 example.org", "[0 0 0 0 0] ", "[0 0 0 0 3] "} {
		if !strings.Contains(got[id], want) {
			t.Errorf("%d: %q, not %q", id, got[id], want)
		}
	}
	if got := heard(t, ours, asking(1, false, "", "REQUEST_METHOD=GET"), 1, true); !strings.HasPrefix(got[1], "[0 0 0 0 0] 400 ") {
		t.Error(got)
	}
}

func proxies(t *testing.T, exe string) {
	behind := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		body, _ := io.ReadAll(r.Body)
		w.Header().Add("Set-Cookie", "own=1; Path=/")
		w.Header().Add("X-Own", "a")
		w.Header().Add("X-Own", "b")
		w.Header().Set("Connection", "X-Gone")
		w.Header().Set("X-Gone", "1")
		switch r.URL.Path {
		case "/in/moved":
			http.Redirect(w, r, "/elsewhere", http.StatusFound)
		case "/in/slow":
			time.Sleep(1500 * time.Millisecond)
		case "/in/large":
			w.Write(make([]byte, 4000000))
		default:
			w.Header().Set("Content-Type", "text/x-own")
			w.WriteHeader(201)
			var hs []string
			for name, values := range r.Header {
				if name != "User-Agent" && name != "Accept-Encoding" {
					hs = append(hs, fmt.Sprintf("%s: %q", name, values))
				}
			}
			slices.Sort(hs)
			fmt.Fprintf(w, "%s %s %s %s %s", r.Method, r.RequestURI, r.Host, strings.Join(hs, "\n"), body)
		}
	}))
	defer behind.Close()
	to, err := url.Parse(behind.URL + "/in/")
	if err != nil {
		t.Fatal(err)
	}
	// The proxy of Go has a transport of its own, as the tests of the process
	// that close their servers close the idle connections of the shared one.
	forGo := func(trusts bool) string {
		own := &http.Transport{}
		s := httptest.NewServer(&httputil.ReverseProxy{Transport: own, Rewrite: func(r *httputil.ProxyRequest) {
			if trusts {
				r.Out.Header["X-Forwarded-For"] = r.In.Header["X-Forwarded-For"]
			}
			r.SetURL(to)
			r.SetXForwarded()
		}})
		t.Cleanup(func() {
			s.Close()
			own.CloseIdleConnections()
		})
		return s.URL
	}
	for _, kind := range []string{"front", "behind"} {
		address := "http://" + gateway(t, exe, kind, to.String())
		forGo := forGo(kind == "behind")
		for _, a := range []struct {
			method, target, body string
			headers              []string
		}{
			{"GET", "/a%20b?c=d&e", "", nil},
			{"POST", "/x", "body", []string{"Cookie", "f=g", "X-Two", "1", "X-Two", "2", "X-Forwarded-For", "10.1.2.3"}},
			{"GET", "/x", "", []string{"Connection", "X-Hop, close", "X-Hop", "1", "Keep-Alive", "5", "Te", "gzip", "Proxy-Authorization", "x"}},
			{"GET", "/moved", "", nil},
			{"PUT", "/x", strings.Repeat("0123456789", 100000), nil},
		} {
			got, want := ask(t, a.method, address+a.target, a.body, a.headers...), ask(t, a.method, forGo+a.target, a.body, a.headers...)
			if got != want {
				t.Fatalf("%s, %s:\n%.600q, not\n%.600q", kind, a.target, got, want)
			}
		}
		for target, status := range map[string]string{"/slow": "504 ", "/large": "502 ", "/a/../b": "400 ", "/%2e%2e/b": "400 "} {
			if got := ask(t, "GET", address+target, ""); !strings.HasPrefix(got, status) {
				t.Fatalf("%s: %.100s", target, got)
			}
		}
	}
	if got := ask(t, "GET", "http://"+gateway(t, exe, "front", "http://127.0.0.1:"+freePort(t)), ""); !strings.HasPrefix(got, "502 ") {
		t.Fatal(got)
	}
}
