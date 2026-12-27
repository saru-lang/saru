package toolchain

import (
	"bufio"
	"bytes"
	"crypto"
	"crypto/ecdsa"
	"crypto/ed25519"
	"crypto/elliptic"
	"crypto/rand"
	"crypto/rsa"
	"crypto/tls"
	"crypto/x509"
	"encoding/pem"
	"fmt"
	"io"
	"net"
	"net/http"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/std"
)

// safeSite is the server of site with TLS, and gives its files a name on the
// command line.
const safeSite = `
fn runSafely(by: tls.Config) -> int:
    require by.isValid()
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
            http.serveSecure(l, Latest(Share(http.newServerTls(by))), Site(seen), http.Limits(2 * time.second, 2 * time.second, 2 * time.second))
            return t.wait()
        case Err(_):
            return -1
impl safely(certificates: bytes, key: bytes, others: bytes, otherKey: bytes) -> int:
    mut ids: List[tls.Identity] = []
    match tls.parseIdentity(certificates, key):
        case Some(id):
            ids.push(id)
        case None:
            return -2
    match tls.parseIdentity(others, otherKey):
        case Some(id):
            ids.push(id)
        case None:
            pass
    return runSafely(tls.newConfig(ids, ["spoken/2", "http/1.1"]))
`

func TestHTTPSServer(t *testing.T) {
	t.Parallel()
	target := tested(t)
	dir := t.TempDir()
	exe := filepath.Join(dir, "site")
	files := map[string]string{
		"a.sa":    strings.Replace(site, "use std::net\n", "use std::crypto::tls\nuse std::net\n", 1) + safeSite,
		"spec.sa": siteSpec + "fn safely(certificates: bytes, key: bytes, others: bytes, otherKey: bytes) -> int:\n    ensure true\n",
	}
	prog, d := frontend.Load(&frontend.Package{Files: files, Std: true, Shown: true}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	code, err := executable(prog, prog.Fn("safely"), native.Options{CheckMemory: true, Target: target})
	if err != nil {
		t.Fatal(err)
	}
	if err := writeProgram(exe, code); err != nil {
		t.Fatal(err)
	}

	made := func(k crypto.Signer, err error) crypto.Signer {
		if err != nil {
			t.Fatal(err)
		}
		return k
	}
	p256, err := ecdsa.GenerateKey(elliptic.P256(), rand.Reader)
	first := made(p256, err)
	p384, err := ecdsa.GenerateKey(elliptic.P384(), rand.Reader)
	second := made(p384, err)
	r2048, err := rsa.GenerateKey(rand.Reader, 2048)
	third := made(r2048, err)
	_, ed, err := ed25519.GenerateKey(rand.Reader)
	fourth := made(ed, err)
	ca := issue(t, second, nil, func(c *x509.Certificate) {
		c.IsCA, c.KeyUsage, c.ExtKeyUsage = true, x509.KeyUsageCertSign, nil
	})
	pool := x509.NewCertPool()
	pool.AddCert(ca.Leaf)
	roots := filepath.Join(dir, "roots.pem")
	block := func(kind string, der []byte) []byte { return pem.EncodeToMemory(&pem.Block{Type: kind, Bytes: der}) }
	write := func(name string, data []byte) string {
		if err := os.WriteFile(name, data, 0o600); err != nil {
			t.Fatal(err)
		}
		return name
	}
	write(roots, block("CERTIFICATE", ca.Certificate[0]))
	old, err := x509.MarshalECPrivateKey(p384)
	if err != nil {
		t.Fatal(err)
	}
	modern := func(k crypto.Signer) []byte {
		der, err := x509.MarshalPKCS8PrivateKey(k)
		if err != nil {
			t.Fatal(err)
		}
		return block("PRIVATE KEY", der)
	}
	plain := func(*x509.Certificate) {}

	for name, c := range map[string]struct {
		key  crypto.Signer
		file []byte
	}{
		"P-256":     {first, modern(first)},
		"P-384":     {second, block("EC PRIVATE KEY", old)},
		"RSA":       {third, modern(third)},
		"Ed25519":   {fourth, modern(fourth)},
		"RSA PKCS1": {third, block("RSA PRIVATE KEY", x509.MarshalPKCS1PrivateKey(r2048))},
	} {
		t.Run(name, func(t *testing.T) {
			here := t.TempDir()
			own := issue(t, c.key, &ca, plain)
			chain := write(filepath.Join(here, "chain.pem"), append(block("CERTIFICATE", own.Certificate[0]), block("CERTIFICATE", ca.Certificate[0])...))
			another := issue(t, first, &ca, func(c *x509.Certificate) { c.DNSNames = []string{"another.example"} })
			cmd := exec.Command(exe, chain, write(filepath.Join(here, "key.pem"), c.file),
				write(filepath.Join(here, "another.pem"), block("CERTIFICATE", another.Certificate[0])), write(filepath.Join(here, "another.key"), modern(first)))
			cmd.Stderr = os.Stderr
			out, err := cmd.StdoutPipe()
			if err != nil {
				t.Fatal(err)
			}
			if err := cmd.Start(); err != nil {
				t.Fatal(err)
			}
			defer func() {
				cmd.Process.Kill()
				cmd.Wait()
			}()
			line, err := bufio.NewReader(out).ReadString('\n')
			port := strings.TrimSpace(line)
			if err != nil || strings.HasPrefix(port, "-") {
				t.Fatalf("the server says %q, %v", line, err)
			}
			address := "127.0.0.1:" + port
			config := &tls.Config{RootCAs: pool, ServerName: "localhost"}

			// Many clients at once, each with several requests over one connection.
			var all sync.WaitGroup
			for i := range 20 {
				all.Add(1)
				go func() {
					defer all.Done()
					client := &http.Client{Transport: &http.Transport{TLSClientConfig: config}, Timeout: 20 * time.Second}
					defer client.CloseIdleConnections()
					for j := range 5 {
						body := bytes.Repeat([]byte{'a' + byte(i)}, 1+j*20000)
						r, err := client.Post(fmt.Sprintf("https://%s/%d", address, j), "text/plain", bytes.NewReader(body))
						if err != nil {
							t.Error(err)
							return
						}
						got, err := io.ReadAll(r.Body)
						r.Body.Close()
						if want := fmt.Sprintf("POST /%d %s", j, body); err != nil || string(got) != want {
							t.Errorf("%d bytes came, and %d were wanted: %v", len(got), len(want), err)
						}
					}
				}()
			}
			all.Wait()

			client := &http.Client{Transport: &http.Transport{TLSClientConfig: config}}
			r, err := client.Get("https://" + address + "/large")
			if err != nil {
				t.Fatal(err)
			}
			got, err := io.ReadAll(r.Body)
			r.Body.Close()
			client.CloseIdleConnections()
			if err != nil || len(got) != 1000000+len("GET /large ") {
				t.Error("of the large answer came", len(got), err)
			}

			// A client that sends its greeting byte by byte.
			raw, err := net.Dial("tcp", address)
			if err != nil {
				t.Fatal(err)
			}
			slow := tls.Client(crumbs{raw}, config)
			if err := slow.Handshake(); err != nil {
				t.Error("in crumbs:", err)
			}
			slow.Close()

			// The first of these keys is all that a client sends at once. If the server
			// does not know its kind, it asks for one of another.
			for _, c := range []struct {
				curves []tls.CurveID
				again  bool
				used   tls.CurveID
			}{
				{nil, false, tls.X25519MLKEM768},
				{[]tls.CurveID{tls.X25519}, false, tls.X25519},
				{[]tls.CurveID{tls.CurveP256}, false, tls.CurveP256},
				{[]tls.CurveID{tls.CurveP384, tls.X25519}, true, tls.X25519},
				{[]tls.CurveID{tls.CurveP384, tls.CurveP256}, true, tls.CurveP256},
			} {
				config := config.Clone()
				config.CurvePreferences = c.curves
				conn, err := tls.Dial("tcp", address, config)
				if err != nil {
					t.Fatal(c.curves, err)
				}
				if s := conn.ConnectionState(); s.HelloRetryRequest != c.again || s.CurveID != c.used {
					t.Errorf("%v: asked again: %v, used %v", c.curves, s.HelloRetryRequest, s.CurveID)
				}
				conn.Close()
			}

			// The certificate is that for the host, and the protocol the first one of
			// the server that the client knows too.
			for name, protocols := range map[string][]string{"localhost": {"http/1.1", "spoken/2"}, "another.example": {"h2", "http/1.1"}} {
				config := config.Clone()
				config.ServerName, config.NextProtos = name, protocols
				conn, err := tls.Dial("tcp", address, config)
				if err != nil {
					t.Fatal(name, err)
				}
				if s := conn.ConnectionState(); s.PeerCertificates[0].DNSNames[0] != name || s.NegotiatedProtocol != protocols[1] {
					t.Errorf("%s: %v, %s", name, s.PeerCertificates[0].DNSNames, s.NegotiatedProtocol)
				}
				conn.Close()
			}
			if openssl := openssl(); openssl != "" {
				for _, suite := range suites {
					cmd := exec.Command(openssl, "s_client", "-connect", address, "-CAfile", roots, "-verify_return_error", "-servername", "localhost", "-ciphersuites", suite, "-ign_eof")
					cmd.Stdin = strings.NewReader("GET /openssl HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n")
					got, err := cmd.CombinedOutput()
					if err != nil || !strings.Contains(string(got), "GET /openssl ") || !strings.Contains(string(got), suite) {
						t.Errorf("%s: %v, %s", suite, err, got)
					}
				}
			}

			// Clients that know no way that the server knows.
			for what, change := range map[string]func(*tls.Config){
				"TLS 1.2":     func(c *tls.Config) { c.MaxVersion = tls.VersionTLS12 },
				"other curve": func(c *tls.Config) { c.CurvePreferences = []tls.CurveID{tls.CurveP384} },
				"other word":  func(c *tls.Config) { c.NextProtos = []string{"h2"} },
			} {
				other := config.Clone()
				change(other)
				if c, err := tls.Dial("tcp", address, other); err == nil {
					c.Close()
					t.Error(what, "was let in")
				} else if !strings.Contains(err.Error(), "remote error") {
					t.Error(what, "was turned away with", err)
				}
			}

			// What a stranger changes or makes up is noticed.
			raw, err = net.Dial("tcp", address)
			if err != nil {
				t.Fatal(err)
			}
			spoilt := tls.Client(&spoiler{raw, 700}, config)
			io.WriteString(spoilt, "GET / HTTP/1.1\r\nHost: x\r\n\r\n"+strings.Repeat("x", 1000))
			if got, err := io.ReadAll(spoilt); err == nil && len(got) > 0 {
				t.Errorf("an answer to what was changed: %q", got)
			}
			raw.Close()
			raw, err = net.Dial("tcp", address)
			if err != nil {
				t.Fatal(err)
			}
			io.WriteString(raw, "GET / HTTP/1.1\r\nHost: x\r\n\r\n")
			if got, _ := io.ReadAll(raw); !bytes.Equal(got, []byte{21, 3, 3, 0, 2, 2, 10}) {
				t.Errorf("without TLS came %q", got)
			}
			raw.Close()

			if curl, err := exec.LookPath("curl"); err == nil {
				got, err := exec.Command(curl, "-sS", "--cacert", roots, "--resolve", "localhost:"+port+":127.0.0.1", "https://localhost:"+port+"/curl").CombinedOutput()
				// The curl of an old system does not know TLS 1.3.
				// One that cannot check Ed25519 is shown the other certificate.
				if string(got) != "GET /curl " && !strings.Contains(string(got), "protocol version") && !(name == "Ed25519" && strings.Contains(string(got), "no alternative certificate")) {
					t.Errorf("curl got %q, %v", got, err)
				}
			}
		})
	}
}

// crumbs sends every byte alone.
type crumbs struct{ net.Conn }

func (c crumbs) Write(b []byte) (int, error) {
	for i := range b {
		if _, err := c.Conn.Write(b[i : i+1]); err != nil {
			return i, err
		}
	}
	return len(b), nil
}
