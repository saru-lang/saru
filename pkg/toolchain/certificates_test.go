package toolchain

import (
	"bytes"
	"crypto/tls"
	"crypto/x509"
	"encoding/pem"
	"io"
	"math/rand"
	"net"
	"os"
	"path/filepath"
	"testing"
	"time"
)

const certificates = `use std.crypto.ecdsa
use std.crypto.ed25519
use std.crypto.x509
use std.encoding.pem

fn owner(kind: int, secret: Bytes) -> Option[x509.Private]:
    require len(secret) == 48
    ensure result is None or not result.value is x509.RsaOwner
    if kind == 0:
        return Some(x509.EdOwner(ed25519.owner(secret[:32].own())))
    if kind == 1:
        return Some(x509.EcOwner(try ecdsa.owner(ecdsa.P256, secret[:32].own())))
    return Some(x509.EcOwner(try ecdsa.owner(ecdsa.P384, secret.own())))

fn made(s: Bytes) -> Option[Bytes]:
    require len(s) == 163
    ensure true
    root = try owner(s[0], s[3:51])
    site = try owner(s[1], s[51:99])
    number = s[99:115].own()
    since = 1700000000
    until = 4200000000 if s[2] % 2 == 1 else 2000000000
    mut hosts: List[Bytes] = []
    hosts.push("Example.org")
    hosts.push("*.example.org")
    top = x509.Wanted("A root 根", [], since, until, true)
    mut title: Bytes = []
    if s[2] >= 2:
        title.append("site")
    own = x509.Wanted(title, hosts, since, until, false)
    if not x509.isPossible(top) or not x509.isPossible(own):
        return None
    name = x509.nameOf(top.name)
    rootKey = x509.public(root)
    siteKey = x509.public(site)
    if len(name) > 1000 or rootKey is x509.Other or siteKey is x509.Other:
        return None
    first = try x509.make(top, rootKey, name, root, number, s[115:147])
    second = try x509.make(own, siteKey, name, root, s[147:163], s[115:147])
    mut out = pem.write(first, "CERTIFICATE")
    out.append(pem.write(second, "CERTIFICATE"))
    if x509.isOwner(site):
        out.append(x509.writeKey(site))
    return Some(out)

impl f(s: Bytes) -> Bytes:
    if len(s) != 163:
        return []
    match take made(s):
        case Some(out):
            return out
        case None:
            return "none"
`

// Go takes the certificates that are made, for the hosts that they name and no
// other, and talks to a server with them.
func TestCertificatesForGo(t *testing.T) {
	exe := program(t, certificates, bytesToBytes, "f")
	r := rand.New(rand.NewSource(14))
	in := filepath.Join(t.TempDir(), "in")
	for i := range 9 {
		data := make([]byte, 163)
		r.Read(data)
		data[0], data[1], data[2] = byte(i%3), byte(i/3), byte(i%4)
		switch i {
		case 4:
			clear(data[99:115])
		case 5:
			clear(data[99:110])
		}
		if err := os.WriteFile(in, data, 0o644); err != nil {
			t.Fatal(err)
		}
		out, err := output(t, exe, in)
		if err != nil {
			t.Fatal(err)
		}
		first, rest := pem.Decode([]byte(out))
		if first == nil {
			t.Fatalf("%q", out)
		}
		root, err := x509.ParseCertificate(first.Bytes)
		if err != nil {
			t.Fatal(i, err)
		}
		if root.Subject.CommonName != "A root 根" || !root.IsCA || root.NotBefore.Unix() != 1700000000 {
			t.Error(root.Subject, root.IsCA, root.NotBefore)
		}
		pair, err := tls.X509KeyPair(rest, rest)
		if err != nil {
			t.Fatal(i, err)
		}
		site := pair.Leaf
		if want := bytes.TrimLeft(data[147:], "\x00"); !bytes.Equal(site.SerialNumber.Bytes(), want) || site.IsCA {
			t.Error(site.SerialNumber, site.IsCA)
		}
		if want := []int64{2000000000, 4200000000}[data[2]%2]; site.NotAfter.Unix() != want {
			t.Error(site.NotAfter)
		}
		roots := x509.NewCertPool()
		roots.AddCert(root)
		for host, fits := range map[string]bool{"example.org": true, "www.example.org": true, "a.b.example.org": false, "example.com": false} {
			if _, err := site.Verify(x509.VerifyOptions{Roots: roots, DNSName: host}); (err == nil) != fits {
				t.Errorf("%d, %s: %v", i, host, err)
			}
		}
		a, b := net.Pipe()
		go func() {
			c := tls.Server(a, &tls.Config{Certificates: []tls.Certificate{pair}})
			io.WriteString(c, "hello")
			c.Close()
		}()
		b.SetDeadline(time.Now().Add(10 * time.Second))
		got, err := io.ReadAll(tls.Client(b, &tls.Config{RootCAs: roots, ServerName: "www.example.org"}))
		if string(got) != "hello" || err != nil {
			t.Errorf("%d: %q, %v", i, got, err)
		}
	}
}
