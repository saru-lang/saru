package toolchain

import (
	"bufio"
	"crypto/tls"
	"crypto/x509"
	"fmt"
	"net/http"
	"net/http/httptrace"
	"os"
	"strings"
	"testing"
	"time"
)

// renewed is a server whose handler puts another certificate in place when a
// client asks for that.
const renewed = `use std::crypto::tls
use std::internal::syscall
use std::net
use std::net::http
use std::time
type Renewed(by: Shared[Atomic[http.ServerTls]], chain: bytes, key: bytes) implements http.Handler:
    fn isRight(self, request: http.Request, response: http.Response) -> bool:
        return true

    fn serve(self, request: http.Request, client: net.Address) -> http.Response:
        if request.target == "/renew":
            match identity(self.chain, self.key):
                case Some(next):
                    self.by.value.set(next)
                case None:
                    pass
        return http.Response(200, http.Plain, [], request.body.clone())
fn identity(certificates: bytes, key: bytes) -> Option[http.ServerTls]:
    id = try tls.parseIdentity(certificates, key)
    return Some(http.newServerTls(tls.newConfig([id], [])))
fn begin(move first: http.ServerTls, chain: bytes, key: bytes) -> int:
    match net.listen("127.0.0.1:0"):
        case Ok(l):
            mut out: bytes = []
            int.appendTo(mut out, l.address().port)
            out.push('\n')
            _ = syscall.put(1, out)
            by = Shared.new(Atomic.new(first))
            http.serveTls(l, by.value, Renewed(by.clone(), chain.clone(), key.clone()), http.Limits(5 * time.second, 5 * time.second, 5 * time.second))
            return 0
        case Err(_):
            return 1
impl renewed(chain: bytes, key: bytes, chain2: bytes, key2: bytes) -> int:
    match identity(chain, key):
        case Some(first):
            return begin(first, chain2, key2)
        case None:
            return 2
`

// A server shows another certificate to those who come later, and goes on with
// the connections that are open.
func TestCertificatesAreReplaced(t *testing.T) {
	t.Parallel()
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
			cmd := tlsServer(t, "renewed", 0, a.chain, a.key, b.chain, b.key)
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
