package toolchain

import (
	"bufio"
	"crypto/tls"
	"crypto/x509"
	"fmt"
	"net/http"
	"net/http/httptrace"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/std"
)

// renewed is a server whose handler puts another certificate in place when a
// client asks for that.
const renewed = `use std::crypto::tls
use std::net
use std::net::http
use std::strconv
use std::syscall
use std::time
type Site(by: Share[Latest[http.ServerTls]], next: Share[http.ServerTls]) implements http.Handler:
    fn isRight(self, r: http.Request, a: http.Response) -> bool:
        return true

    fn serve(self, r: http.Request, client: net.Address) -> http.Response:
        if r.target == "/renew":
            self.by.value.set(self.next.clone())
        return http.Response(200, http.Plain, [], r.body.clone())
fn identity(certificates: bytes, key: bytes) -> Option[http.ServerTls]:
    id = try tls.parseIdentity(certificates, key)
    return Some(http.newServerTls(tls.newConfig([id], [])))
fn begin(first: http.ServerTls, next: http.ServerTls) -> int:
    match net.listen("127.0.0.1:0"):
        case Ok(l):
            mut out: bytes = []
            strconv.appendInt(mut out, l.address().port)
            out.push('\n')
            _ = syscall.put(1, out)
            by = Share(Latest(Share(first.clone())))
            http.serveSecure(l, by.value, Site(by.clone(), Share(next.clone())), http.Limits(5 * time.second, 5 * time.second, 5 * time.second))
            return 0
        case Err(_):
            return 1
impl f(chain: bytes, key: bytes, chain2: bytes, key2: bytes) -> int:
    match identity(chain, key):
        case Some(first):
            match identity(chain2, key2):
                case Some(next):
                    return begin(first, next)
                case None:
                    return 2
        case None:
            return 2
`

// A server shows another certificate to those who come later, and goes on with
// the connections that are open.
func TestCertificatesAreReplaced(t *testing.T) {
	t.Parallel()
	prog, d := frontend.Load(&frontend.Package{Files: map[string]string{"a.sa": renewed, "spec.sa": "fn f(chain: bytes, key: bytes, chain2: bytes, key2: bytes) -> int:\n    ensure true\n"}, Std: true, Shown: true}, std.Module)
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
	a, b := filesFor(t), filesFor(t)
	pool := x509.NewCertPool()
	for _, f := range []siteFiles{a, b} {
		pem, err := os.ReadFile(f.roots)
		if err != nil || !pool.AppendCertsFromPEM(pem) {
			t.Fatal(err)
		}
	}
	for _, version := range []string{"HTTP/1.1", "HTTP/2.0"} {
		t.Run(version, func(t *testing.T) {
			cmd := exec.Command(exe, a.chain, a.key, b.chain, b.key)
			cmd.Stderr = os.Stderr
			out, err := cmd.StdoutPipe()
			if err != nil {
				t.Fatal(err)
			}
			if err := cmd.Start(); err != nil {
				t.Fatal(err)
			}
			defer func() { cmd.Process.Kill(); cmd.Wait() }()
			port, err := bufio.NewReader(out).ReadString('\n')
			if err != nil {
				t.Fatal(err)
			}
			client := func() *http.Client {
				c := &http.Client{Timeout: 20 * time.Second, Transport: &http.Transport{
					TLSClientConfig: &tls.Config{RootCAs: pool, ServerName: "site.example"}, ForceAttemptHTTP2: version == "HTTP/2.0",
				}}
				t.Cleanup(c.CloseIdleConnections)
				return c
			}
			// ask gives which certificate the server showed on this connection, and
			// whether that is one from before.
			ask := func(c *http.Client, path string) (serial string, before bool) {
				t.Helper()
				r, err := http.NewRequest("POST", "https://127.0.0.1:"+strings.TrimSpace(port)+path, strings.NewReader("hello"))
				if err != nil {
					t.Fatal(err)
				}
				trace := &httptrace.ClientTrace{GotConn: func(i httptrace.GotConnInfo) { before = i.Reused }}
				answer, err := c.Do(r.WithContext(httptrace.WithClientTrace(t.Context(), trace)))
				if err != nil {
					t.Fatal(err)
				}
				defer answer.Body.Close()
				text := make([]byte, 5)
				if _, err := answer.Body.Read(text); string(text) != "hello" || answer.Proto != version {
					t.Fatalf("%q over %s, %v", text, answer.Proto, err)
				}
				for _, err = answer.Body.Read(text); err == nil; {
				}
				return fmt.Sprintf("%x", answer.TLS.PeerCertificates[0].Signature), before
			}
			first, second := fmt.Sprintf("%x", a.server.Leaf.Signature), fmt.Sprintf("%x", b.server.Leaf.Signature)
			old := client()
			for i, path := range []string{"/", "/renew", "/", "/"} {
				if shown, before := ask(old, path); shown != first || before != (i > 0) {
					t.Errorf("request %d of the first client: the right certificate %v, the same connection %v", i, shown == first, before)
				}
			}
			if shown, _ := ask(client(), "/"); shown != second {
				t.Error("a new client gets the certificate from before")
			}
		})
	}
}
