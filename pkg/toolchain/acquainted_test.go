package toolchain

import (
	"bufio"
	"bytes"
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/rand"
	"crypto/rsa"
	"crypto/tls"
	"crypto/x509"
	"encoding/pem"
	"fmt"
	"io"
	"net"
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

// welcoming is a server that says to each client which certificate it has shown. It
// changes its keys after the fourth client, and forgets the old ones after the sixth.
const welcoming = `use std::crypto::tls
use std::crypto::x509
use std::net
use std::strconv
use std::syscall
impl f(asks: int, certificates: bytes, key: bytes, trusted: bytes) -> int:
    mut ids: List[tls.Identity] = []
    match tls.parseIdentity(certificates, key):
        case Some(id):
            ids.push(id)
        case None:
            return -2
    mut by = tls.newConfig(ids, ["one"])
    if asks == 1:
        by.clients = tls.Welcome(x509.decodeAll(trusted))
    if asks == 2:
        by.clients = tls.Named(x509.decodeAll(trusted))
    by.keys.push(tls.zeros(32))
    l = net.listen("127.0.0.1:0")
    match l:
        case Ok(open):
            mut out: bytes = []
            strconv.appendInt(mut out, open.address().port)
            out.push('\n')
            _ = syscall.put(1, out)
            mut n = 0
            for c in open:
                n += 1
                if n == 5:
                    mut other = tls.zeros(32)
                    other[0] = 1
                    by.keys.push(other)
                    by.keys.swap(0, 1)
                if n == 7:
                    _ = by.keys.pop()
                if not by.isValid():
                    return -3
                match c.acceptTls(by):
                    case Ok(safe):
                        mut line = safe
                        mut got: bytes = []
                        _ = line.read(mut got, 100)
                        mut said: bytes = "from ".clone()
                        said.append(line.peerCertificate())
                        _ = line.write(said)
                        line.sayEnd()
                    case Err(_):
                        pass
            return n
        case Err(_):
            return -1
`

// visiting is a client that comes several times, with the ticket from the last time.
const visiting = `use std::crypto::tls
use std::crypto::x509
use std::errors
use std::net
use std::time
fn visit(address: bytes, by: net.ClientTls, mut out: bytes) -> Result[Option[tls.Ticket], errors.Problem]:
    require by.isValid()
    ensure true
    mut line = try net.connectSecureWith(address, by, 10 * time.second)
    _ = try line.write("hello")
    mut got: bytes = []
    for _ in range(1000):
        n = try line.read(mut got, 1000)
        if n == 0:
            break
    line.sayEnd()
    out.append(got)
    out.push('\n')
    return Ok(line.ticket())

impl f(address: bytes, trusted: bytes, certificates: bytes, key: bytes) -> bytes:
    mut out: bytes = []
    mut by = net.newClientTls(["one"])
    by.trusted = Some(x509.decodeAll(trusted))
    by.identity = tls.parseIdentity(certificates, key)
    for _ in range(4):
        if not by.isValid():
            return "unfit"
        match visit(address, by, mut out):
            case Ok(ticket):
                by.ticket = ticket
            case Err(_):
                out.append("failed\n")
    return out
`

// A side shows its certificate when it is asked, and who comes back with a ticket is
// known without that.
func TestAcquainted(t *testing.T) {
	t.Parallel()
	prog, d := frontend.Load(&frontend.Package{Files: map[string]string{"a.sa": welcoming, "spec.sa": "fn f(asks: int, certificates: bytes, key: bytes, trusted: bytes) -> int:\n    ensure true\n"}, Std: true, Shown: true}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	code, err := executable(prog, prog.Fn("f"), native.Options{CheckMemory: true, Target: tested(t)})
	if err != nil {
		t.Fatal(err)
	}
	server := filepath.Join(t.TempDir(), "server")
	if err := writeProgram(server, code); err != nil {
		t.Fatal(err)
	}
	client := program(t, visiting, "fn f(address: bytes, trusted: bytes, certificates: bytes, key: bytes) -> bytes:\n    ensure true\n", "f")
	p256, err := ecdsa.GenerateKey(elliptic.P256(), rand.Reader)
	if err != nil {
		t.Fatal(err)
	}
	p521, err := ecdsa.GenerateKey(elliptic.P521(), rand.Reader)
	if err != nil {
		t.Fatal(err)
	}
	r2048, err := rsa.GenerateKey(rand.Reader, 2048)
	if err != nil {
		t.Fatal(err)
	}
	ca := issue(t, p256, nil, func(c *x509.Certificate) {
		c.IsCA, c.KeyUsage, c.ExtKeyUsage = true, x509.KeyUsageCertSign, nil
	})
	asking := func(c *x509.Certificate) { c.ExtKeyUsage = []x509.ExtKeyUsage{x509.ExtKeyUsageClientAuth} }
	guests := map[string]tls.Certificate{"P-256": issue(t, p256, &ca, asking), "P-521": issue(t, p521, &ca, asking), "RSA": issue(t, r2048, &ca, asking)}
	stranger := issue(t, p521, nil, asking)
	forServers := issue(t, p256, &ca, func(*x509.Certificate) {})
	pool := x509.NewCertPool()
	pool.AddCert(ca.Leaf)
	dir := t.TempDir()
	write := func(name, kind string, der []byte) string {
		name = filepath.Join(dir, name)
		if err := os.WriteFile(name, pem.EncodeToMemory(&pem.Block{Type: kind, Bytes: der}), 0o600); err != nil {
			t.Fatal(err)
		}
		return name
	}
	keyFile := func(name string, c tls.Certificate) string {
		der, err := x509.MarshalPKCS8PrivateKey(c.PrivateKey)
		if err != nil {
			t.Fatal(err)
		}
		return write(name, "PRIVATE KEY", der)
	}
	roots := write("roots.pem", "CERTIFICATE", ca.Certificate[0])
	chain, key := write("chain.pem", "CERTIFICATE", forServers.Certificate[0]), keyFile("key.pem", forServers)

	start := func(t *testing.T, asks string) string {
		cmd := exec.Command(server, asks, chain, key, roots)
		out, err := cmd.StdoutPipe()
		if err != nil {
			t.Fatal(err)
		}
		if err := cmd.Start(); err != nil {
			t.Fatal(err)
		}
		t.Cleanup(func() { cmd.Process.Kill(); cmd.Wait() })
		line, err := bufio.NewReader(out).ReadString('\n')
		if err != nil {
			t.Fatal(line, err)
		}
		return "127.0.0.1:" + strings.TrimSpace(line)
	}
	visit := func(address string, config *tls.Config) (again bool, from []byte, err error) {
		c, err := tls.DialWithDialer(&net.Dialer{Timeout: 10 * time.Second}, "tcp", address, config)
		if err != nil {
			return false, nil, err
		}
		defer c.Close()
		c.SetDeadline(time.Now().Add(10 * time.Second))
		io.WriteString(c, "hello")
		got, err := io.ReadAll(c)
		from, said := bytes.CutPrefix(got, []byte("from "))
		if !said && err == nil {
			err = io.ErrUnexpectedEOF
		}
		return c.ConnectionState().DidResume, from, err
	}
	for asks, name := range []string{"Anyone", "Welcome", "Named"} {
		for kind, guest := range guests {
			t.Run(name+" "+kind, func(t *testing.T) {
				address := start(t, fmt.Sprint(asks))
				config := &tls.Config{RootCAs: pool, ServerName: "localhost", NextProtos: []string{"one"}, Certificates: []tls.Certificate{guest}, ClientSessionCache: tls.NewLRUClientSessionCache(9)}
				want := guest.Certificate[0]
				if asks == 0 {
					want = nil
				}
				// The keys change after the fourth, which does no harm: the ticket then is of the
				// old key, which the server still knows, or of the new one.
				for i := range 8 {
					again, from, err := visit(address, config)
					if err != nil || again != (i > 0) || !bytes.Equal(from, want) {
						t.Fatalf("visit %d: again %v, %d bytes of a certificate, %v", i, again, len(from), err)
					}
				}
			})
		}
		t.Run(name+" others", func(t *testing.T) {
			address := start(t, fmt.Sprint(asks))
			config := &tls.Config{RootCAs: pool, ServerName: "localhost"}
			_, from, err := visit(address, config)
			if (err == nil) != (asks < 2) || len(from) > 0 {
				t.Errorf("without a certificate: %d bytes, %v", len(from), err)
			}
			for what, c := range map[string]tls.Certificate{"a stranger's": stranger, "a server's": forServers} {
				// Go would keep back a certificate that the server does not name.
				config.GetClientCertificate = func(*tls.CertificateRequestInfo) (*tls.Certificate, error) { return &c, nil }
				if _, from, err := visit(address, config); (err == nil) != (asks == 0) {
					t.Errorf("%s: %d bytes, %v", what, len(from), err)
				}
			}
		})
	}

	// Go as the server.
	for name, guest := range guests {
		t.Run("visiting Go "+name, func(t *testing.T) {
			config := &tls.Config{Certificates: []tls.Certificate{forServers}, NextProtos: []string{"one"}, ClientAuth: tls.RequireAndVerifyClientCert, ClientCAs: pool}
			l, err := tls.Listen("tcp", "127.0.0.1:0", config)
			if err != nil {
				t.Fatal(err)
			}
			defer l.Close()
			go func() {
				for {
					c, err := l.Accept()
					if err != nil {
						return
					}
					c.SetDeadline(time.Now().Add(10 * time.Second))
					io.ReadFull(c, make([]byte, 5))
					s := c.(*tls.Conn).ConnectionState()
					if len(s.PeerCertificates) == 1 {
						fmt.Fprint(c, s.DidResume, " ", s.PeerCertificates[0].Equal(guest.Leaf))
					}
					c.Close()
				}
			}()
			address := filepath.Join(t.TempDir(), "address")
			if err := os.WriteFile(address, []byte("localhost:"+strings.TrimPrefix(l.Addr().String(), "127.0.0.1:")), 0o600); err != nil {
				t.Fatal(err)
			}
			got, err := output(t, client, address, roots, write(name+".pem", "CERTIFICATE", guest.Certificate[0]), keyFile(name+".key", guest))
			if want := "false true\ntrue true\ntrue true\ntrue true\n"; got != want || err != nil {
				t.Errorf("%q, not %q: %v", got, want, err)
			}
		})
	}
}
