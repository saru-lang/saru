package toolchain

import (
	"crypto/tls"
	"crypto/x509"
	"encoding/pem"
	"io"
	"math/big"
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

fn owner(kind: int, secret: bytes) -> Option[x509.PrivateKey]:
    require len(secret) == 66
    ensure true
    if kind == 0:
        return Some(x509.EdPrivate(ed25519.privateKey(secret[:32].clone())))
    if kind == 1:
        return Some(x509.EcPrivate(try ecdsa.P256.privateKey(secret[:32].clone())))
    if kind == 2:
        return Some(x509.EcPrivate(try ecdsa.P384.privateKey(secret[:48].clone())))
    if kind == 3:
        mut own = secret.clone()
        own[0] = own[0] % 2
        return Some(x509.EcPrivate(try ecdsa.P521.privateKey(own)))
    return Some(x509.RsaPrivate(rsa.newKey(2048)))

fn made(s: bytes) -> Option[bytes]:
    require len(s) == 135
    ensure true
    root = try owner(s[0], s[3:69])
    site = try owner(s[1], s[69:135])
    since = time.fromUnix(1700000000, time.second)
    until = time.fromUnix(4200000000 if s[2] % 2 == 1 else 2000000000, time.second)
    mut hosts: List[bytes] = []
    hosts.push("Example.org")
    hosts.push("*.example.org")
    top = x509.Description("A root 根", [], since, until, true)
    mut title: bytes = []
    if s[2] >= 2:
        title.append("site")
    own = x509.Description(title, hosts, since, until, false)
    if not top.isValid() or not own.isValid():
        return None
    by = x509.selfIssuer(top.name, root)
    rootKey = root.publicKey()
    siteKey = site.publicKey()
    if not rootKey.isValid() or not siteKey.isValid() or not by.canSign():
        return None
    first = try top.issue(rootKey, by)
    second = try own.issue(siteKey, by)
    mut out = pem.encode(first, "CERTIFICATE")
    out.append(pem.encode(second, "CERTIFICATE"))
    if site.isValid():
        out.append(site.encode())
    mut gone: List[x509.Revoked] = []
    made = try x509.decode(second)
    number = made.number.clone()
    written = x509.encodeInteger(number)
    if len(number) < 1 or len(number) > 20 or written != number:
        return None
    gone.push(x509.Revoked(number, since + time.second))
    gone.push(x509.Revoked([5], since + 2 * time.second))
    list = try x509.issueRevocationList(gone, by, since, until, 7)
    out.append(pem.encode(list, "X509 CRL"))
    # What this module reads itself.
    read = try x509.decodeRevocationList(list)
    a = try x509.decode(first)
    b = try x509.decode(second)
    fits = read.isFrom(a) and not read.isFrom(b) and b.isRevoked(read) and not a.isRevoked(read)
    out.append("good" if fits else "bad")
    return Some(out)

impl f(s: bytes) -> bytes:
    if len(s) != 135:
        return []
    match move made(s):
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
	in, numbers := filepath.Join(t.TempDir(), "in"), map[string]bool{}
	for i := range 25 {
		data := make([]byte, 135)
		r.Read(data)
		data[0], data[1], data[2] = byte(i%5), byte(i/5), byte(i%4)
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
		for _, number := range []*big.Int{root.SerialNumber, site.SerialNumber} {
			if number.Sign() <= 0 || numbers[number.String()] {
				t.Error("a serial number that is none, or came before:", number)
			}
			numbers[number.String()] = true
		}
		if site.IsCA {
			t.Error("the certificate of a site is one of an authority")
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
