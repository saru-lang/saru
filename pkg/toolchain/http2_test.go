package toolchain

import (
	"bufio"
	"bytes"
	"context"
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/rand"
	"crypto/tls"
	"crypto/x509"
	"encoding/pem"
	"fmt"
	"io"
	"net"
	"net/http"
	"net/http/httptest"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/std"
)

// both is a server that gives back what it gets: whole, or piece by piece.
const both = `use std::crypto::tls
use std::errors
use std::net
use std::net::http
use std::net::http::stream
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
type Whole(n: int) implements http.Handler:
    fn isRight(self, r: http.Request, a: http.Response) -> bool:
        return true

    fn serve(self, r: http.Request, client: net.Address) -> http.Response:
        if r.target == "/slow":
            _ = time.sleep(500 * time.millisecond)
        if r.target == "/deep":
            _ = time.sleep(deep(1000000000) * time.millisecond)
        if r.target == "/none":
            return http.Response(204, http.Plain, [], "")
        return http.Response(200, http.Plain, [], r.body.clone())
type Pieces(n: int) implements stream.Handler:
    fn serve(self, r: http.Request, client: net.Address, mut talk: stream.Talk) -> Result[Void, errors.Problem]:
        try talk.begin(http.Response(200, http.Plain, [], ""))
        if r.target == "/deep":
            _ = time.sleep(deep(1000000000) * time.millisecond)
        if r.target == "/broken":
            try talk.write("half")
            return Err(errors.Invalid)
        while true:
            mut piece: bytes = []
            n = try talk.read(mut piece, 5000)
            if n == 0:
                return Ok
            try talk.write(piece)
fn run(l: net.Listener, by: tls.Config, pieces: int):
    require by.isValid()
    limits = http.Limits(2 * time.second, 5 * time.second, time.second)
    place = Latest(Share(http.newServerTls(by)))
    if pieces == 1:
        stream.serveSecure(l, place, Pieces(1), limits)
    else:
        http.serveSecure(l, place, Whole(1), limits)
impl f(pieces: int, certificates: bytes, key: bytes) -> int:
    match tls.parseIdentity(certificates, key):
        case Some(id):
            by = tls.newConfig([id], [])
            l = net.listen("127.0.0.1:0")
            match l:
                case Ok(open):
                    mut out: bytes = []
                    strconv.appendInt(mut out, open.address().port)
                    out.push('\n')
                    _ = syscall.put(1, out)
                    run(open, by, pieces)
                case Err(_):
                    return 1
        case None:
            return 2
    return 0
`

// asker sends a call to each address of a file and says what came. It knows whom to
// trust, and uses the proxy of the environment.
const asker = `use std::crypto::x509
use std::net
use std::net::http
use std::strconv
use std::strings
impl f(addresses: bytes, trusted: bytes, body: bytes) -> bytes:
    mut out: bytes = []
    mut client = http.newClient()
    mut terms = net.newClientTls(["h2", "http/1.1"])
    terms.trusted = Some(x509.decodeAll(trusted))
    if not terms.isValid():
        return "unfit"
    client.setTls(terms)
    lines = strings.split(addresses, '\n')
    for i in range(len(lines)):
        words = strings.split(lines[i], ' ')
        if len(words) != 2:
            break
        mut sent = body.clone()
        mut method = "POST"
        if words[0] != "POST":
            method = "GET"
            sent = ""
        e = http.newClientRequest(method, words[1], "text/plain" if method == "POST" else "", sent)
        match e:
            case None:
                return "no address"
            case Some(asked):
                if words[0] == "PART":
                    match client.open(asked):
                        case Ok(reply):
                            strconv.appendInt(mut out, reply.status)
                            mut some: bytes = []
                            _ = client.read(mut some, 3)
                            out.append(" ")
                            out.append(some)
                        case Err(_):
                            out.append("failed")
                else:
                    match client.send(asked):
                        case Ok(reply):
                            strconv.appendInt(mut out, reply.status)
                            out.append(" ")
                            out.append(reply.body)
                        case Err(_):
                            out.append("failed")
        out.push('\n')
    return out
`

type siteFiles struct {
	pool              *x509.CertPool
	server            tls.Certificate
	roots, chain, key string
}

func filesFor(t *testing.T) siteFiles {
	t.Helper()
	own, err := ecdsa.GenerateKey(elliptic.P256(), rand.Reader)
	if err != nil {
		t.Fatal(err)
	}
	ca := issue(t, own, nil, func(c *x509.Certificate) {
		c.IsCA, c.KeyUsage, c.ExtKeyUsage = true, x509.KeyUsageCertSign, nil
	})
	a := siteFiles{pool: x509.NewCertPool(), server: issue(t, own, &ca, func(c *x509.Certificate) { c.DNSNames = append(c.DNSNames, "site.example") })}
	a.pool.AddCert(ca.Leaf)
	der, err := x509.MarshalPKCS8PrivateKey(own)
	if err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	for name, b := range map[*string]*pem.Block{
		&a.roots: {Type: "CERTIFICATE", Bytes: ca.Certificate[0]}, &a.chain: {Type: "CERTIFICATE", Bytes: a.server.Certificate[0]}, &a.key: {Type: "PRIVATE KEY", Bytes: der},
	} {
		f, err := os.CreateTemp(dir, "")
		if err != nil {
			t.Fatal(err)
		}
		if err := pem.Encode(f, b); err != nil {
			t.Fatal(err)
		}
		f.Close()
		*name = f.Name()
	}
	return a
}

// answersHead sends a request whose words net/http would not send, and says
// whether an answer comes and no reset of the stream.
func answersHead(t *testing.T, address string, pool *x509.CertPool, method, path, name string) bool {
	t.Helper()
	c, err := tls.Dial("tcp", strings.TrimPrefix(address, "https://"), &tls.Config{RootCAs: pool, ServerName: "localhost", NextProtos: []string{"h2"}})
	if err != nil {
		t.Fatal(err)
	}
	defer c.Close()
	c.SetDeadline(time.Now().Add(10 * time.Second))
	var block []byte
	for _, h := range [][2]string{{":method", method}, {":scheme", "https"}, {":authority", "localhost"}, {":path", path}, {name, "a"}} {
		block = append(append(block, 0, byte(len(h[0]))), h[0]...)
		block = append(append(block, byte(len(h[1]))), h[1]...)
	}
	const settings, headers, reset, ends = 4, 1, 3, 5 // ends: of the headers and of the request
	out := append([]byte("PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n"), 0, 0, 0, settings, 0, 0, 0, 0, 0)
	out = append(out, 0, 0, byte(len(block)), headers, ends, 0, 0, 0, 1)
	if _, err := c.Write(append(out, block...)); err != nil {
		t.Fatal(err)
	}
	for {
		var head [9]byte
		if _, err := io.ReadFull(c, head[:]); err != nil {
			t.Fatal(err)
		}
		if _, err := io.CopyN(io.Discard, c, int64(head[0])<<16|int64(head[1])<<8|int64(head[2])); err != nil {
			t.Fatal(err)
		}
		if head[3] == headers || head[3] == reset {
			return head[3] == headers
		}
	}
}

func TestHTTP2ForGo(t *testing.T) {
	prog, d := frontend.Load(&frontend.Package{Files: map[string]string{"a.sa": both, "spec.sa": "fn f(pieces: int, certificates: bytes, key: bytes) -> int:\n    ensure true\n"}, Std: true, Shown: true}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	code, err := executable(prog, prog.Fn("f"), native.Options{CheckMemory: true, Target: tested(t)})
	if err != nil {
		t.Fatal(err)
	}
	exe := filepath.Join(t.TempDir(), "server")
	if err := writeProgram(exe, code); err != nil {
		t.Fatal(err)
	}
	by := filesFor(t)
	for pieces, name := range []string{"whole", "in pieces"} {
		t.Run(name, func(t *testing.T) {
			cmd := exec.Command(exe, fmt.Sprint(pieces), by.chain, by.key)
			cmd.Stderr = os.Stderr
			out, err := cmd.StdoutPipe()
			if err != nil {
				t.Fatal(err)
			}
			if err := cmd.Start(); err != nil {
				t.Fatal(err)
			}
			defer func() { cmd.Process.Kill(); cmd.Wait() }()
			line, err := bufio.NewReader(out).ReadString('\n')
			if err != nil {
				t.Fatal(line, err)
			}
			address := "https://127.0.0.1:" + strings.TrimSpace(line)
			made := &http.Transport{TLSClientConfig: &tls.Config{RootCAs: by.pool, ServerName: "localhost"}, ForceAttemptHTTP2: true}
			defer made.CloseIdleConnections()
			client := &http.Client{Transport: made, Timeout: 30 * time.Second}
			ask := func(method, path string, body []byte) (int, []byte, error) {
				q, err := http.NewRequest(method, address+path, bytes.NewReader(body))
				if err != nil {
					return 0, nil, err
				}
				r, err := client.Do(q)
				if err != nil {
					return 0, nil, err
				}
				defer r.Body.Close()
				if r.ProtoMajor != 2 {
					return 0, nil, fmt.Errorf("it spoke %s", r.Proto)
				}
				got, err := io.ReadAll(r.Body)
				return r.StatusCode, got, err
			}

			large := make([]byte, 3_000_000)
			rand.Read(large)
			var all sync.WaitGroup
			for i := range 30 {
				all.Go(func() {
					want := large[:i*i*3000]
					if status, got, err := ask("POST", "/", want); status != 200 || err != nil || !bytes.Equal(got, want) {
						t.Errorf("%d: %d of %d bytes, %v", status, len(got), len(want), err)
					}
				})
			}
			all.Wait()
			if status, got, err := ask("HEAD", "/", nil); status != 200 || len(got) > 0 || err != nil {
				t.Errorf("HEAD: %d %q %v", status, got, err)
			}

			// A client that goes away in the middle harms no other.
			ctx, cancel := context.WithCancel(context.Background())
			reader, writer := io.Pipe()
			q, err := http.NewRequestWithContext(ctx, "POST", address+"/", reader)
			if err != nil {
				t.Fatal(err)
			}
			gone := make(chan error)
			go func() {
				r, err := client.Do(q)
				if err == nil {
					_, err = io.ReadAll(r.Body)
				}
				gone <- err
			}()
			writer.Write(large[:100000])
			cancel()
			writer.CloseWithError(context.Canceled) // net/http waits for the body if an answer has begun
			if err := <-gone; err == nil {
				t.Error("what was given up came to an end")
			}

			// One that needs more than there is ends alone, on a connection with others.
			var opened atomic.Int32
			made.DialContext = func(ctx context.Context, network, to string) (net.Conn, error) {
				opened.Add(1)
				return new(net.Dialer).DialContext(ctx, network, to)
			}
			for i := range 24 {
				all.Go(func() {
					if i%3 == 0 {
						if status, got, err := ask("GET", "/deep", nil); err == nil {
							t.Errorf("without end, and yet %d %q", status, got)
						}
					} else if _, got, err := ask("POST", "/", large[:i*1000]); err != nil || !bytes.Equal(got, large[:i*1000]) {
						t.Errorf("beside one without end: %d bytes, %v", len(got), err)
					}
				})
			}
			all.Wait()
			if opened.Load() > 0 {
				t.Errorf("%d connections more", opened.Load())
			}

			for _, c := range []struct {
				method, path, name string
				ok                 bool
			}{
				{"GET", "/", "x-own", true}, {"GET", "/", "X-Own", false}, {"GET", "/", "x own", false}, {"GET", "/", "x-\xff", false},
				{"GET", "/", "x-é", false}, {"GET", "/", "x\r\nhost", false}, {"GET", "/", "x:y", false}, {"GET", "/", "", false},
				{"GET", "/a?%C3%A9=/../~", "x-own", true}, {"GET", "/é", "x-own", false}, {"GET", "/\xff", "x-own", false},
				{"GET", "/a b", "x-own", false}, {"GET", "/\x1b[2J", "x-own", false}, {"GET", "/a\r\nx: y", "x-own", false}, {"GET", "", "x-own", false},
				{"OWN", "/", "x-own", true}, {"G T", "/", "x-own", false}, {"G\xc9T", "/", "x-own", false}, {"", "/", "x-own", false},
			} {
				if got := answersHead(t, address, by.pool, c.method, c.path, c.name); got != c.ok {
					t.Errorf("%q for %q with the header %q: answered is %v", c.method, c.path, c.name, got)
				}
			}

			if pieces == 0 {
				if status, _, err := ask("GET", "/none", nil); status != 204 || err != nil {
					t.Errorf("no content: %d, %v", status, err)
				}
				// A slow request does not hold up the others.
				slow := make(chan time.Time)
				go func() {
					ask("GET", "/slow", nil)
					slow <- time.Now()
				}()
				for range 20 {
					if _, _, err := ask("GET", "/", nil); err != nil {
						t.Error(err)
					}
				}
				if quick := time.Now(); !quick.Before(<-slow) {
					t.Error("the others had to wait")
				}
				return
			}
			if _, got, err := ask("GET", "/broken", nil); err == nil || string(got) != "half" {
				t.Errorf("a broken answer gives %q and %v", got, err)
			}
			// An answer that comes while the body is still being sent.
			reader, writer = io.Pipe()
			r, err := client.Post(address+"/", "text/plain", reader)
			if err != nil {
				t.Fatal(err)
			}
			defer r.Body.Close()
			for i := range 20 {
				word := fmt.Sprintf("word %2d", i)
				io.WriteString(writer, word)
				got := make([]byte, len(word))
				if _, err := io.ReadFull(r.Body, got); err != nil || string(got) != word {
					t.Fatalf("%q, not %q: %v", got, word, err)
				}
			}
			writer.Close()
			if rest, err := io.ReadAll(r.Body); len(rest) > 0 || err != nil {
				t.Errorf("at the end %q, %v", rest, err)
			}
		})
	}
}

// through is a proxy for connections that counts them. Behind SOCKS it wants a password.
func through(t *testing.T, socks bool, count *int, lock *sync.Mutex) string {
	t.Helper()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { l.Close() })
	pass := func(c net.Conn) error {
		defer c.Close()
		in := bufio.NewReader(c)
		var to string
		if socks {
			b := make([]byte, 600)
			if _, err := io.ReadFull(in, b[:2]); err != nil {
				return err
			}
			io.ReadFull(in, b[2:2+b[1]])
			c.Write([]byte{5, 2})
			want := "\x01\x03who\x06a:b c!"
			io.ReadFull(in, b[:len(want)])
			if string(b[:len(want)]) != want {
				c.Write([]byte{1, 1})
				return fmt.Errorf("the password is %q", b[:len(want)])
			}
			c.Write([]byte{1, 0})
			io.ReadFull(in, b[:5])
			if b[3] != 3 {
				return fmt.Errorf("the address is of kind %d", b[3])
			}
			n := int(b[4])
			io.ReadFull(in, b[:n+2])
			to = net.JoinHostPort(string(b[:n]), fmt.Sprint(int(b[n])<<8|int(b[n+1])))
			c.Write([]byte{5, 0, 0, 1, 0, 0, 0, 0, 0, 0})
		} else {
			q, err := http.ReadRequest(in)
			if err != nil {
				return err
			}
			if user, password, ok := (&http.Request{Header: http.Header{"Authorization": q.Header["Proxy-Authorization"]}}).BasicAuth(); q.Method != "CONNECT" || !ok || user != "who" || password != "a:b c!" {
				return fmt.Errorf("%s from %q with %q", q.Method, user, password)
			}
			to = q.Host
			io.WriteString(c, "HTTP/1.1 200 Connection established\r\nVia: us\r\n\r\n")
		}
		if !strings.HasPrefix(to, "site.example:") {
			return fmt.Errorf("the proxy is asked for %s", to)
		}
		on, err := net.Dial("tcp", strings.Replace(to, "site.example", "127.0.0.1", 1))
		if err != nil {
			return err
		}
		defer on.Close()
		lock.Lock()
		*count++
		lock.Unlock()
		go func() { io.Copy(on, in); on.Close() }()
		io.Copy(c, on)
		return nil
	}
	go func() {
		for {
			c, err := l.Accept()
			if err != nil {
				return
			}
			go func() {
				if err := pass(c); err != nil {
					t.Error(err)
				}
			}()
		}
	}()
	return l.Addr().String()
}

func TestHTTP2FromGo(t *testing.T) {
	exe := program(t, asker, "fn f(addresses: bytes, trusted: bytes, body: bytes) -> bytes:\n    ensure true\n", "f")
	by := filesFor(t)
	var lock sync.Mutex
	places := map[string]bool{}
	site := httptest.NewUnstartedServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		lock.Lock()
		places[r.RemoteAddr] = true
		lock.Unlock()
		if r.URL.Path == "/endless" {
			for r.Context().Err() == nil {
				io.WriteString(w, "again and ")
			}
			return
		}
		fmt.Fprintf(w, "HTTP/%d %s ", r.ProtoMajor, r.URL.Path)
		io.Copy(w, r.Body)
	}))
	site.EnableHTTP2 = true
	site.TLS = &tls.Config{Certificates: []tls.Certificate{by.server}}
	site.StartTLS()
	defer site.Close()
	_, port, _ := net.SplitHostPort(site.Listener.Addr().String())
	address := "https://localhost:" + port
	body := bytes.Repeat([]byte("0123456789"), 200_000)
	dir := t.TempDir()
	in, sent := filepath.Join(dir, "in"), filepath.Join(dir, "sent")
	calls := fmt.Sprintf("GET %s/a\nPART %[1]s/endless\nPOST %[1]s/b\nGET %[1]s/c\n", address)
	if err := os.WriteFile(sent, body, 0o600); err != nil {
		t.Fatal(err)
	}
	want := "200 HTTP/2 /a \n200 aga\n200 HTTP/2 /b " + string(body) + "\n200 HTTP/2 /c \n"
	for _, way := range []string{"", "http", "socks5"} {
		t.Run("by "+way, func(t *testing.T) {
			clear(places)
			used := 0
			if way != "" {
				t.Setenv("HTTPS_PROXY", way+"://who:a%3Ab%20c!@"+through(t, way == "socks5", &used, &lock))
				t.Setenv("NO_PROXY", "example.com")
				calls = strings.ReplaceAll(calls, "localhost", "site.example")
			}
			if err := os.WriteFile(in, []byte(calls), 0o600); err != nil {
				t.Fatal(err)
			}
			got, err := output(t, exe, in, by.roots, sent)
			if err != nil || got != want {
				t.Errorf("%d bytes came, not %d, %.60q: %v", len(got), len(want), got, err)
			}
			lock.Lock()
			defer lock.Unlock()
			if len(places) != 1 {
				t.Errorf("it took %d connections", len(places))
			}
			if way != "" && used != 1 {
				t.Errorf("the proxy was asked %d times", used)
			}
		})
	}
}
