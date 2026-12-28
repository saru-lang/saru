package toolchain

import (
	"bytes"
	"crypto"
	"crypto/ecdsa"
	"crypto/ed25519"
	"crypto/elliptic"
	"crypto/rand"
	"crypto/rsa"
	"crypto/tls"
	"crypto/x509"
	"crypto/x509/pkix"
	"encoding/pem"
	"fmt"
	"io"
	"math/big"
	"net"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

// issue makes a certificate for localhost and 127.0.0.1, which itself signs when by is nil.
// The address stands there as a name too, because crypto::x509 reads only those.
func issue(t *testing.T, key crypto.Signer, by *tls.Certificate, change func(*x509.Certificate)) tls.Certificate {
	t.Helper()
	c := &x509.Certificate{
		SerialNumber: big.NewInt(1), Subject: pkix.Name{CommonName: "ours"}, DNSNames: []string{"localhost", "127.0.0.1"}, IPAddresses: []net.IP{net.IPv4(127, 0, 0, 1)},
		NotBefore: time.Now().Add(-time.Hour), NotAfter: time.Now().Add(time.Hour), BasicConstraintsValid: true,
		KeyUsage: x509.KeyUsageDigitalSignature, ExtKeyUsage: []x509.ExtKeyUsage{x509.ExtKeyUsageServerAuth},
	}
	if by != nil {
		c.Subject.CommonName = "server"
	}
	change(c)
	parent, signer := c, key
	if by != nil {
		parent, signer = by.Leaf, by.PrivateKey.(crypto.Signer)
	}
	der, err := x509.CreateCertificate(rand.Reader, c, parent, key.Public(), signer)
	if err != nil {
		t.Fatal(err)
	}
	leaf, err := x509.ParseCertificate(der)
	if err != nil {
		t.Fatal(err)
	}
	return tls.Certificate{Certificate: [][]byte{der}, PrivateKey: key, Leaf: leaf}
}

var suites = []string{"TLS_AES_128_GCM_SHA256", "TLS_AES_256_GCM_SHA384", "TLS_CHACHA20_POLY1305_SHA256"}

// openssl finds the program of that name, which can be told how to encrypt. It
// gives "" if there is none, or one that is too old.
func openssl() string {
	name, err := exec.LookPath("openssl")
	if err != nil {
		return ""
	}
	if out, _ := exec.Command(name, "version").Output(); !bytes.HasPrefix(out, []byte("OpenSSL ")) || bytes.HasPrefix(out, []byte("OpenSSL 1")) {
		return ""
	}
	return name
}

// serve answers every connection with a page and gives the port. Between the
// two sides, spoil may change what the server sends.
func serve(t *testing.T, c tls.Certificate, page []byte, spoil func(net.Conn) net.Conn, quiet bool, curves ...tls.CurveID) string {
	t.Helper()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { l.Close() })
	go func() {
		for {
			raw, err := l.Accept()
			if err != nil {
				return
			}
			go func() {
				defer raw.Close()
				s := tls.Server(spoil(raw), &tls.Config{Certificates: []tls.Certificate{c}, MinVersion: tls.VersionTLS13, CurvePreferences: curves})
				if _, err := s.Read(make([]byte, 4096)); err != nil {
					return
				}
				s.Write(page)
				if !quiet {
					s.CloseWrite()
				}
			}()
		}
	}()
	_, port, _ := net.SplitHostPort(l.Addr().String())
	return port
}

// spoiler changes one bit of what the server sends at a place.
type spoiler struct {
	net.Conn
	left int
}

func (s *spoiler) Write(b []byte) (int, error) {
	if s.left >= 0 && s.left < len(b) {
		b = bytes.Clone(b)
		b[s.left] ^= 1
	}
	s.left -= len(b)
	return s.Conn.Write(b)
}

// trust makes a library that trusts an authority in place of those of the system.
func trust(t *testing.T, ca tls.Certificate) {
	t.Helper()
	lib := t.TempDir()
	if err := os.CopyFS(lib, os.DirFS("../../std")); err != nil {
		t.Fatal(err)
	}
	roots := filepath.Join(lib, "roots.pem")
	if err := os.WriteFile(roots, pem.EncodeToMemory(&pem.Block{Type: "CERTIFICATE", Bytes: ca.Certificate[0]}), 0o644); err != nil {
		t.Fatal(err)
	}
	file := filepath.Join(lib, "net", "secure.sa")
	source, err := os.ReadFile(file)
	if err != nil {
		t.Fatal(err)
	}
	text := string(source)
	for _, of := range []string{"/System/Library/Keychains/SystemRootCertificates.keychain", "/etc/ssl/cert.pem"} {
		if strings.Count(text, of) != 1 {
			t.Fatal("the certificates of the system are read from another place")
		}
		text = strings.Replace(text, of, roots, 1)
	}
	if err := os.WriteFile(file, []byte(text), 0o644); err != nil {
		t.Fatal(err)
	}
	t.Setenv("SARU_STD", lib)
}

func authority(c *x509.Certificate) {
	c.IsCA, c.KeyUsage, c.ExtKeyUsage = true, x509.KeyUsageCertSign, nil
}

func TestHTTPS(t *testing.T) {
	ecKey := func(c elliptic.Curve) crypto.Signer {
		k, err := ecdsa.GenerateKey(c, rand.Reader)
		if err != nil {
			t.Fatal(err)
		}
		return k
	}
	rsaKey, err := rsa.GenerateKey(rand.Reader, 2048)
	if err != nil {
		t.Fatal(err)
	}
	_, ed, err := ed25519.GenerateKey(rand.Reader)
	if err != nil {
		t.Fatal(err)
	}
	p256 := ecKey(elliptic.P256())
	plain := func(*x509.Certificate) {}
	ca := issue(t, ecKey(elliptic.P384()), nil, authority)
	stranger := issue(t, p256, nil, authority)

	trust(t, ca)
	fetch := tool(t, "../../examples/fetch")

	body := make([]byte, 300000)
	rand.Read(body)
	whole := append([]byte(fmt.Sprintf("HTTP/1.1 200 OK\r\nContent-Length: %d\r\n\r\n", len(body))), body...)
	endless := append([]byte("HTTP/1.1 200 OK\r\n\r\n"), body...)
	const refused, cut, broken = "the certificate is not good\n", "it ended too early\n", "what came is broken\n"
	same := func(c net.Conn) net.Conn { return c }
	flip := func(at int) func(net.Conn) net.Conn {
		return func(c net.Conn) net.Conn { return &spoiler{c, at} }
	}
	good := issue(t, p256, &ca, plain)
	for name, c := range map[string]struct {
		cert  tls.Certificate
		page  []byte
		spoil func(net.Conn) net.Conn
		quiet bool
		want  string
	}{
		"P-256":             {good, whole, same, false, string(body)},
		"by name":           {good, whole, same, false, string(body)},
		"P-384":             {issue(t, ecKey(elliptic.P384()), &ca, plain), whole, same, false, string(body)},
		"RSA":               {issue(t, rsaKey, &ca, plain), whole, same, false, string(body)},
		"Ed25519":           {issue(t, ed, &ca, plain), whole, same, false, string(body)},
		"no length":         {good, endless, same, false, string(body)},
		"no word at end":    {good, whole, same, true, string(body)},
		"cut without word":  {good, endless, same, true, cut},
		"cut before length": {good, whole[:len(whole)-1], same, false, cut},
		"expired":           {issue(t, p256, &ca, func(c *x509.Certificate) { c.NotAfter = time.Now().Add(-time.Minute) }), whole, same, false, refused},
		"not yet":           {issue(t, p256, &ca, func(c *x509.Certificate) { c.NotBefore = time.Now().Add(time.Minute) }), whole, same, false, refused},
		"other name":        {issue(t, p256, &ca, func(c *x509.Certificate) { c.DNSNames, c.IPAddresses = []string{"example.com"}, nil }), whole, same, false, refused},
		"nobody signed":     {issue(t, p256, nil, plain), whole, same, false, refused},
		"stranger signed":   {issue(t, p256, &stranger, plain), whole, same, false, refused},
		"changed greeting":  {good, whole, flip(300), false, broken},
		"changed data":      {good, whole, flip(150000), false, broken},
	} {
		t.Run(name, func(t *testing.T) {
			port := serve(t, c.cert, c.page, c.spoil, c.quiet)
			// To a name the client may go by IPv6 first, where the port can belong to another program.
			host := "127.0.0.1"
			if name == "by name" {
				host = "LocalHost"
			}
			out, code := runIn(t, t.TempDir(), fetch, "", "https://"+host+":"+port+"/")
			if out != c.want {
				t.Errorf("got %d bytes, %.80q, and wanted %d bytes, %.80q", len(out), out, len(c.want), c.want)
			}
			if fine := c.want == string(body); fine != (code == 0) {
				t.Error("ended with", code)
			}
		})
	}
	// Servers that know only one way to agree on a key. The client sends keys for
	// the first two at once, and one for the last when it is asked to.
	for _, curve := range []tls.CurveID{tls.X25519MLKEM768, tls.X25519, tls.CurveP256} {
		port := serve(t, good, whole, same, false, curve)
		if out, code := runIn(t, t.TempDir(), fetch, "", "https://127.0.0.1:"+port+"/"); out != string(body) || code != 0 {
			t.Errorf("with %v came %d bytes, %.80q", curve, len(out), out)
		}
	}
	if openssl := openssl(); openssl != "" {
		dir := t.TempDir()
		der, err := x509.MarshalPKCS8PrivateKey(p256)
		if err != nil {
			t.Fatal(err)
		}
		both := append(pem.EncodeToMemory(&pem.Block{Type: "CERTIFICATE", Bytes: good.Certificate[0]}), pem.EncodeToMemory(&pem.Block{Type: "PRIVATE KEY", Bytes: der})...)
		if err := os.WriteFile(filepath.Join(dir, "both.pem"), both, 0o600); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(dir, "page"), body, 0o600); err != nil {
			t.Fatal(err)
		}
		for _, suite := range suites {
			port := freePort(t)
			cmd := exec.Command(openssl, "s_server", "-accept", "127.0.0.1:"+port, "-cert", "both.pem", "-ciphersuites", suite, "-WWW", "-quiet")
			cmd.Dir = dir
			if err := cmd.Start(); err != nil {
				t.Fatal(err)
			}
			for range 100 {
				if c, err := net.Dial("tcp", "127.0.0.1:"+port); err == nil {
					c.Close()
					break
				}
				time.Sleep(20 * time.Millisecond)
			}
			if out, code := runIn(t, t.TempDir(), fetch, "", "https://127.0.0.1:"+port+"/page"); out != string(body) || code != 0 {
				t.Errorf("with %s came %d bytes, %.80q", suite, len(out), out)
			}
			cmd.Process.Kill()
			cmd.Wait()
		}
	}
	if out, _ := runIn(t, t.TempDir(), fetch, "", "http://127.0.0.1:"+serveOnce(t, whole)+"/"); out != string(body) {
		t.Error("a page without TLS came as", len(out), "bytes")
	}
}

func serveOnce(t *testing.T, page []byte) string {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { l.Close() })
	go func() {
		if c, err := l.Accept(); err == nil {
			c.Read(make([]byte, 4096))
			io.Copy(c, bytes.NewReader(page))
			c.Close()
		}
	}()
	_, port, _ := net.SplitHostPort(l.Addr().String())
	return port
}
