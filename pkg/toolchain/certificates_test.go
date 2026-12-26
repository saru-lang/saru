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

const certificates = `use std::crypto::ecdsa
use std::crypto::ed25519
use std::crypto::rsa
use std::crypto::x509
use std::encoding::pem
use std::time

fn owner(kind: int, secret: bytes) -> Option[x509.Private]:
    require len(secret) == 66
    ensure true
    if kind == 0:
        return Some(x509.EdOwner(ed25519.owner(secret[:32].clone())))
    if kind == 1:
        return Some(x509.EcOwner(try ecdsa.owner(ecdsa.P256, secret[:32].clone())))
    if kind == 2:
        return Some(x509.EcOwner(try ecdsa.owner(ecdsa.P384, secret[:48].clone())))
    if kind == 3:
        mut own = secret.clone()
        own[0] = own[0] % 2
        return Some(x509.EcOwner(try ecdsa.owner(ecdsa.P521, own)))
    return Some(x509.RsaOwner(rsa.make(2048)))

fn made(s: bytes) -> Option[bytes]:
    require len(s) == 199
    ensure true
    root = try owner(s[0], s[3:69])
    site = try owner(s[1], s[69:135])
    number = s[135:151].clone()
    since = time.ofUnix(1700000000, time.second)
    until = time.ofUnix(4200000000 if s[2] % 2 == 1 else 2000000000, time.second)
    mut hosts: List[bytes] = []
    hosts.push("Example.org")
    hosts.push("*.example.org")
    top = x509.Wanted("A root 根", [], since, until, true)
    mut title: bytes = []
    if s[2] >= 2:
        title.append("site")
    own = x509.Wanted(title, hosts, since, until, false)
    if not x509.isPossible(top) or not x509.isPossible(own):
        return None
    by = x509.itself(top.name, root)
    rootKey = x509.public(root)
    siteKey = x509.public(site)
    if not x509.isWritten(rootKey) or not x509.isWritten(siteKey) or not x509.canSign(by):
        return None
    first = try x509.make(top, rootKey, by, number, s[151:183])
    second = try x509.make(own, siteKey, by, s[183:199], s[151:183])
    mut out = pem.write(first, "CERTIFICATE")
    out.append(pem.write(second, "CERTIFICATE"))
    if x509.isOwner(site):
        out.append(x509.writeKey(site))
    mut gone: List[x509.Revoked] = []
    gone.push(x509.Revoked(x509.numberText(s[183:199]), since + time.second))
    gone.push(x509.Revoked([5], since + 2 * time.second))
    list = try x509.makeRevocations(gone, by, since, until, 7, s[151:183])
    out.append(pem.write(list, "X509 CRL"))
    # What this module reads itself.
    read = try x509.readRevocations(list)
    a = try x509.read(first)
    b = try x509.read(second)
    fits = x509.isListOf(read, a) and not x509.isListOf(read, b) and x509.isRevoked(b, read) and not x509.isRevoked(a, read)
    out.append("good" if fits else "bad")
    return Some(out)

impl f(s: bytes) -> bytes:
    if len(s) != 199:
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
	t.Parallel()
	exe := program(t, certificates, bytesToBytes, "f")
	r := rand.New(rand.NewSource(14))
	in := filepath.Join(t.TempDir(), "in")
	for i := range 25 {
		data := make([]byte, 199)
		r.Read(data)
		data[0], data[1], data[2] = byte(i%5), byte(i/5), byte(i%4)
		switch i {
		case 4:
			clear(data[135:151])
		case 5:
			clear(data[135:146])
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
		published, said := pem.Decode(rest)
		for published != nil && published.Type != "X509 CRL" {
			published, said = pem.Decode(said)
		}
		if published == nil || string(said) != "good" {
			t.Fatalf("%d: %q", i, said)
		}
		list, err := x509.ParseRevocationList(published.Bytes)
		if err != nil {
			t.Fatal(i, err)
		}
		if err := list.CheckSignatureFrom(root); err != nil {
			t.Error(i, err)
		}
		if gone := list.RevokedCertificateEntries; len(gone) != 2 || gone[0].SerialNumber.Cmp(site.SerialNumber) != 0 || gone[1].RevocationTime.Unix() != 1700000002 || list.Number.Int64() != 7 {
			t.Error(i, gone, list.Number)
		}
		if want := bytes.TrimLeft(data[183:], "\x00"); !bytes.Equal(site.SerialNumber.Bytes(), want) || site.IsCA {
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
