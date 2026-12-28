package toolchain

import (
	"bytes"
	"compress/gzip"
	"context"
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/rand"
	"crypto/tls"
	"crypto/x509"
	"fmt"
	"io"
	"net"
	"net/http"
	"net/http/httptest"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"sync/atomic"
	"testing"
	"time"
)

// pages serves at the port in s.
const pages = `use std::net
use std::net::http
use std::net::http::cookie
use std::net::header
use std::time

type Pages(name: bytes) implements http.Handler

impl Pages:
    name: bytes

    fn isRight(self, request: http.Request, response: http.Response) -> bool:
        return true

    fn serve(self, request: http.Request, client: net.Address) -> http.Response:
        mut hs: List[header.Header] = []
        if request.target == "/empty":
            return http.Response(204, http.Plain, [], [])
        if request.target == "/new":
            now = time.fromUnix(1766577600, time.second)
            crumb = cookie.Cookie("crumb", self.name.clone(), "", "/", true, false, true, Some(cookie.Strict), Some(now + time.minute))
            hs.push(header.Header("Set-Cookie", crumb.encode(now)))
            hs.push(header.Header("X-Own", "one, two"))
            return http.Response(201, http.Other("image/x-own"), hs, "made")
        mut body: bytes = []
        match request.cookie("crumb"):
            case Some(value):
                body.append(value)
            case None:
                body.append("none")
        body.append(" ")
        body.append(request.body)
        return http.Response(200, http.Html, [], body)

impl f(s: bytes) -> bytes:
    mut at: bytes = "127.0.0.1:"
    at.append(s)
    _ = http.serveAt(at, Pages("baked"))
    return []
`

const bytesToBytes = "fn f(s: bytes) -> bytes:\n    ensure true\n"

func TestAnswersOfAServer(t *testing.T) {
	exe, port := program(t, pages, bytesToBytes, "f"), freePort(t)
	file := filepath.Join(t.TempDir(), "in")
	if err := os.WriteFile(file, []byte(port), 0o644); err != nil {
		t.Fatal(err)
	}
	ctx, stop := context.WithTimeout(t.Context(), 30*time.Second)
	cmd := exec.CommandContext(ctx, exe, file)
	if err := cmd.Start(); err != nil {
		t.Fatal(err)
	}
	defer cmd.Wait()
	defer stop()
	at := "http://127.0.0.1:" + port
	for range 100 {
		if c, err := net.Dial("tcp", at[7:]); err == nil {
			c.Close()
			break
		}
		time.Sleep(20 * time.Millisecond)
	}
	client := &http.Client{Transport: &http.Transport{ExpectContinueTimeout: 20 * time.Second}}
	ask := func(method, path, body string, headers ...string) (*http.Response, string) {
		t.Helper()
		r, _ := http.NewRequest(method, at+path, strings.NewReader(body))
		for i := 0; i < len(headers); i += 2 {
			r.Header.Set(headers[i], headers[i+1])
		}
		a, err := client.Do(r)
		if err != nil {
			t.Fatal(err)
		}
		defer a.Body.Close()
		b, err := io.ReadAll(a.Body)
		if err != nil {
			t.Fatal(err)
		}
		return a, string(b)
	}
	if a, b := ask("GET", "/empty", ""); a.StatusCode != 204 || b != "" || a.Header.Get("Content-Length") != "" {
		t.Error(a, b)
	}
	a, b := ask("GET", "/new", "")
	if a.StatusCode != 201 || b != "made" || a.Header.Get("X-Own") != "one, two" || a.Header.Get("Content-Type") != "image/x-own" {
		t.Error(a, b)
	}
	if cs := a.Cookies(); len(cs) != 1 || cs[0].Name != "crumb" || cs[0].Value != "baked" || cs[0].Path != "/" || cs[0].MaxAge != 60 {
		t.Error(cs)
	}
	begun := time.Now()
	if a, b := ask("POST", "/", "given", "Cookie", "a=b; crumb=mine", "Expect", "100-continue"); a.StatusCode != 200 || b != "mine given" {
		t.Error(a, b)
	}
	if took := time.Since(begun); took > 10*time.Second {
		t.Errorf("a client had to wait %v for the word to go on", took)
	}
}

// walker asks for what each line of s says, "METHOD ADDRESS BODY", with one
// client, and shows the replies.
const walker = `use std::errors
use std::net::http
use std::net::header
use std::time

fn note(mut out: bytes, r: Result[http.ClientResponse, errors.Problem]):
    ensure true
    match r:
        case Ok(response):
            int.appendTo(mut out, response.status)
            out.push(' ')
            match header.get(response.headers, "x-own"):
                case Some(value):
                    out.append(value)
                    out.push(' ')
                case None:
                    pass
            if len(response.body) > 1000:
                int.appendTo(mut out, len(response.body))
            else:
                out.append(response.body)
        case Err(why):
            out.append(why.text())
    out.push('\n')

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    mut c = http.newClient()
    lines = s.split("\n")
    for i in range(len(lines)):
        words = lines[i].splitAtMost(" ", 3)
        if len(words) == 3:
            method = string.from(words[0].clone())
            if method is Some and header.isName(method.value):
                match http.newClientRequest(method.value, words[1], "text/plain", words[2]):
                    case Some(e):
                        r = c.send(e)
                        note(mut out, r)
                    case None:
                        out.append("no address\n")
        else:
            _ = time.sleep(100 * time.millisecond)
    return out
`

func TestClientAgainstGo(t *testing.T) {
	key, err := ecdsa.GenerateKey(elliptic.P256(), rand.Reader)
	if err != nil {
		t.Fatal(err)
	}
	ca := issue(t, key, nil, authority)
	trust(t, ca)
	exe := program(t, walker, bytesToBytes, "f")

	var made atomic.Int32
	m := http.NewServeMux()
	m.HandleFunc("/a/first", func(w http.ResponseWriter, r *http.Request) {
		http.SetCookie(w, &http.Cookie{Name: "seen", Value: "yes", Path: "/"})
		w.Header().Set("Location", "../b/./x/../last?q=1#part")
		w.WriteHeader(http.StatusFound)
	})
	m.HandleFunc("/b/last", func(w http.ResponseWriter, r *http.Request) {
		c, err := r.Cookie("seen")
		if err != nil {
			c = &http.Cookie{}
		}
		b, _ := io.ReadAll(r.Body)
		fmt.Fprintf(w, "%s %s %s %q %q", r.Method, r.URL.RawQuery, c.Value, b, r.Header.Get("Content-Type"))
	})
	m.HandleFunc("/again", func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Location", "/b/last?same")
		w.WriteHeader(http.StatusTemporaryRedirect)
	})
	m.HandleFunc("/round", func(w http.ResponseWriter, r *http.Request) { http.Redirect(w, r, "/round", 301) })
	m.HandleFunc("/packed", func(w http.ResponseWriter, r *http.Request) {
		if r.Header.Get("Accept-Encoding") != "gzip" {
			t.Error("it did not say that it takes gzip")
		}
		w.Header().Set("Content-Encoding", "gzip")
		z := gzip.NewWriter(w)
		z.Write(bytes.Repeat([]byte("much "), 20000))
		z.Close()
	})
	m.HandleFunc("/pieces", func(w http.ResponseWriter, r *http.Request) {
		w.WriteHeader(http.StatusEarlyHints)
		w.Header().Set("X-Own", "early")
		for i := range 3 {
			fmt.Fprint(w, "piece ", i, ";")
			w.(http.Flusher).Flush()
		}
	})
	m.HandleFunc("/leaves", func(w http.ResponseWriter, r *http.Request) {
		c, _, _ := w.(http.Hijacker).Hijack()
		io.WriteString(c, "HTTP/1.1 200 OK\r\nContent-Length: 3\r\n\r\nbye")
		c.Close()
	})
	m.HandleFunc("/cut", func(w http.ResponseWriter, r *http.Request) {
		c, _, _ := w.(http.Hijacker).Hijack()
		io.WriteString(c, "HTTP/1.1 200 OK\r\nContent-Length: 30\r\n\r\nbye")
		c.Close()
	})
	start := func(secure bool) string {
		s := httptest.NewUnstartedServer(m)
		s.Config.ConnState = func(_ net.Conn, to http.ConnState) {
			if to == http.StateNew {
				made.Add(1)
			}
		}
		if secure {
			s.TLS = &tls.Config{Certificates: []tls.Certificate{issue(t, key, &ca, func(*x509.Certificate) {})}}
			s.StartTLS()
		} else {
			s.Start()
		}
		t.Cleanup(s.Close)
		_, port, _ := net.SplitHostPort(s.Listener.Addr().String())
		return "127.0.0.1:" + port
	}
	for _, scheme := range []string{"http://", "https://"} {
		at := scheme + start(scheme == "https://")
		made.Store(0)
		file := filepath.Join(t.TempDir(), "in")
		in := strings.ReplaceAll(`GET @/a/first ~
GET @/packed ~
GET @/pieces ~
POST @/a/first given
POST @/again given
GET @/round ~
GET @/missing ~
GET @/leaves ~

GET @/b/last?then ~
GET @/cut ~
GET ftp://x/ ~
`, "@", at)
		if err := os.WriteFile(file, []byte(strings.ReplaceAll(in, "~", "")), 0o644); err != nil {
			t.Fatal(err)
		}
		want := `200 GET q=1 yes "" "text/plain"
200 100000
200 early piece 0;piece 1;piece 2;
200 GET q=1 yes "" ""
200 POST same yes "given" "text/plain"
301 <a href="/round">Moved Permanently</a>.


404 404 page not found

200 bye
200 GET then yes "" "text/plain"
it ended too early
no address
`
		out, err := output(t, exe, file)
		if err != nil || strings.TrimRight(out, "\n") != strings.TrimRight(want, "\n") {
			t.Errorf("%s %v: got\n%s\nwanted\n%s", scheme, err, out, want)
		}
		// One is for the first call and all after it, and one for those after a server
		// that left.
		if n := made.Load(); n != 2 {
			t.Errorf("%s %d connections", scheme, n)
		}
	}
}
