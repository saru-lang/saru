package toolchain

import (
	"bytes"
	"crypto"
	"crypto/ecdsa"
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
	"path/filepath"
	"strings"
	"testing"
	"time"
)

// issue makes a certificate for localhost, which itself signs when by is nil.
func issue(t *testing.T, key crypto.Signer, by *tls.Certificate, change func(*x509.Certificate)) tls.Certificate {
	t.Helper()
	c := &x509.Certificate{
		SerialNumber: big.NewInt(1), Subject: pkix.Name{CommonName: "ours"}, DNSNames: []string{"localhost"},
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

// serve answers every connection with a page and gives the port. Between the
// two sides, spoil may change what the server sends.
func serve(t *testing.T, c tls.Certificate, page []byte, spoil func(net.Conn) net.Conn, quiet bool) string {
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
				s := tls.Server(spoil(raw), &tls.Config{Certificates: []tls.Certificate{c}, MinVersion: tls.VersionTLS13})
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
	p256 := ecKey(elliptic.P256())
	plain := func(*x509.Certificate) {}
	authority := func(c *x509.Certificate) { c.IsCA, c.KeyUsage, c.ExtKeyUsage = true, x509.KeyUsageCertSign, nil }
	ca := issue(t, ecKey(elliptic.P384()), nil, authority)
	stranger := issue(t, p256, nil, authority)

	// A library that trusts this authority in place of those of the system.
	lib := t.TempDir()
	if err := os.CopyFS(lib, os.DirFS("../../std")); err != nil {
		t.Fatal(err)
	}
	roots := filepath.Join(lib, "roots.pem")
	if err := os.WriteFile(roots, pem.EncodeToMemory(&pem.Block{Type: "CERTIFICATE", Bytes: ca.Certificate[0]}), 0o644); err != nil {
		t.Fatal(err)
	}
	file := filepath.Join(lib, "net", "secure.impl")
	source, err := os.ReadFile(file)
	if err != nil {
		t.Fatal(err)
	}
	const of = "/etc/ssl/cert.pem"
	if strings.Count(string(source), of) != 1 {
		t.Fatal("the certificates of the system are read from another place")
	}
	if err := os.WriteFile(file, []byte(strings.Replace(string(source), of, roots, 1)), 0o644); err != nil {
		t.Fatal(err)
	}
	t.Setenv("ATTEST_STD", lib)
	fetch := tool(t, "../../examples/fetch")

	body := make([]byte, 300000)
	rand.Read(body)
	whole := append([]byte(fmt.Sprintf("HTTP/1.1 200 OK\r\nContent-Length: %d\r\n\r\n", len(body))), body...)
	endless := append([]byte("HTTP/1.1 200 OK\r\n\r\n"), body...)
	const refused, cut = "this host cannot show that it is the right one\n", "the answer is not whole\n"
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
		"P-384":             {issue(t, ecKey(elliptic.P384()), &ca, plain), whole, same, false, string(body)},
		"RSA":               {issue(t, rsaKey, &ca, plain), whole, same, false, string(body)},
		"no length":         {good, endless, same, false, string(body)},
		"no word at end":    {good, whole, same, true, string(body)},
		"cut without word":  {good, endless, same, true, cut},
		"cut before length": {good, whole[:len(whole)-1], same, false, cut},
		"expired":           {issue(t, p256, &ca, func(c *x509.Certificate) { c.NotAfter = time.Now().Add(-time.Minute) }), whole, same, false, refused},
		"not yet":           {issue(t, p256, &ca, func(c *x509.Certificate) { c.NotBefore = time.Now().Add(time.Minute) }), whole, same, false, refused},
		"other name":        {issue(t, p256, &ca, func(c *x509.Certificate) { c.DNSNames = []string{"example.com"} }), whole, same, false, refused},
		"nobody signed":     {issue(t, p256, nil, plain), whole, same, false, refused},
		"stranger signed":   {issue(t, p256, &stranger, plain), whole, same, false, refused},
		"changed greeting":  {good, whole, flip(300), false, "cannot connect\n"},
		"changed data":      {good, whole, flip(150000), false, cut},
	} {
		t.Run(name, func(t *testing.T) {
			port := serve(t, c.cert, c.page, c.spoil, c.quiet)
			out, code := runIn(t, t.TempDir(), fetch, "", "https://LocalHost:"+port+"/")
			if out != c.want {
				t.Errorf("got %d bytes, %.80q, and wanted %d bytes, %.80q", len(out), out, len(c.want), c.want)
			}
			if fine := c.want == string(body); fine != (code == 0) {
				t.Error("ended with", code)
			}
		})
	}
	if out, _ := runIn(t, t.TempDir(), fetch, "", "http://localhost:"+serveOnce(t, whole)+"/"); out != string(body) {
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
