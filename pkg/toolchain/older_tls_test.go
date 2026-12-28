package toolchain

import (
	"bytes"
	"crypto"
	"crypto/aes"
	"crypto/cipher"
	"crypto/ecdh"
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/hmac"
	"crypto/rand"
	"crypto/rsa"
	"crypto/sha256"
	"crypto/tls"
	"crypto/x509"
	"encoding/binary"
	"encoding/pem"
	"io"
	"net"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

const visitingOlder = `use std::crypto::tls
use std::crypto::x509
use std::errors
use std::net
use std::time

fn talk(address: bytes, by: net.ClientTls) -> Result[bytes, errors.Problem]:
    require by.isValid()
    ensure true
    mut line = try net.connectTlsWith(address, by, 10 * time.second)
    mut out: bytes = "1.3 ".clone()
    if line.version() is Tls12:
        out = "1.2 ".clone()
    match line.protocol():
        case Some(name): out.append(name)
        case None: pass
    out.push(' ')
    try line.write("hello")
    for _ in range(100000):
        n = try line.read(mut out, 1000)
        if n == 0:
            break
    line.closeNotify()
    return Ok(out)

impl f(address: bytes, trusted: bytes, certificates: bytes, key: bytes, newest: int) -> bytes:
    mut by = net.newClientTls(["one"])
    by.trusted = Some(x509.decodeAll(trusted))
    by.identity = tls.parseIdentity(certificates, key)
    if newest == 1:
        by.oldest = tls.Tls13
    if not by.isValid():
        return "unfit"
    match talk(address, by):
        case Ok(out):
            return out
        case Err(why):
            return why.text()
`

// hiding is somebody on the way who takes TLS 1.3 out of what the client offers.
type hiding struct {
	net.Conn
	done bool
}

func (h *hiding) Read(b []byte) (int, error) {
	n, err := h.Conn.Read(b)
	if at := bytes.Index(b[:n], []byte{0, 43, 0, 5, 4, 3, 4, 3, 3}); at >= 0 && !h.done {
		b[at+6], h.done = 3, true
	}
	return n, err
}

// byHand is a server with TLS 1.2 that does what crypto/tls never would.
type byHand struct {
	says, uses, marks, forges, early, asks bool
}

func (h byHand) serve(c net.Conn, cert tls.Certificate) error {
	record := func(kind byte, data []byte) []byte {
		return append([]byte{kind, 3, 3, byte(len(data) >> 8), byte(len(data))}, data...)
	}
	message := func(kind byte, body ...[]byte) []byte {
		all := bytes.Join(body, nil)
		return append([]byte{kind, byte(len(all) >> 16), byte(len(all) >> 8), byte(len(all))}, all...)
	}
	read := func() (byte, []byte, error) {
		head := make([]byte, 5)
		if _, err := io.ReadFull(c, head); err != nil {
			return 0, nil, err
		}
		data := make([]byte, binary.BigEndian.Uint16(head[3:]))
		_, err := io.ReadFull(c, data)
		return head[0], data, err
	}
	prf := func(secret []byte, label string, seed []byte, n int) (out []byte) {
		code := func(data []byte) []byte {
			m := hmac.New(sha256.New, secret)
			m.Write(data)
			return m.Sum(nil)
		}
		start := append([]byte(label), seed...)
		for a := code(start); len(out) < n; a = code(a) {
			out = append(out, code(append(bytes.Clone(a), start...))...)
		}
		return out[:n]
	}
	_, seen, err := read()
	if err != nil {
		return err
	}
	client, server := bytes.Clone(seen[6:38]), make([]byte, 32)
	rand.Read(server)
	if h.marks {
		copy(server[24:], "DOWNGRD\x01")
	}
	extensions := []byte{0xff, 1, 0, 1, 0}
	if h.says {
		extensions = append(extensions, 0, 23, 0, 0)
	}
	key, err := ecdh.X25519().GenerateKey(rand.Reader)
	if err != nil {
		return err
	}
	params := append([]byte{3, 0, 29, 32}, key.PublicKey().Bytes()...)
	digest := sha256.Sum256(bytes.Join([][]byte{client, server, params}, nil))
	if h.forges {
		digest[0] ^= 1
	}
	signature, err := cert.PrivateKey.(crypto.Signer).Sign(rand.Reader, digest[:], crypto.SHA256)
	if err != nil {
		return err
	}
	der := cert.Certificate[0]
	size := func(n int) []byte { return []byte{byte(n >> 16), byte(n >> 8), byte(n)} }
	flight := bytes.Join([][]byte{
		message(2, []byte{3, 3}, server, []byte{0, 0xc0, 0x2b, 0, 0, byte(len(extensions))}, extensions),
		message(11, size(len(der)+3), size(len(der)), der),
		message(12, params, []byte{4, 3, 0, byte(len(signature))}, signature),
	}, nil)
	if h.asks {
		flight = append(flight, message(13, []byte{1, 64, 0, 2, 4, 3, 0, 0})...)
	}
	flight = append(flight, message(14)...)
	seen = append(seen, flight...)
	c.Write(record(22, flight))
	if h.early {
		c.Write(record(23, []byte("too early")))
	}
	_, answer, err := read()
	if err != nil {
		return err
	}
	seen = append(seen, answer...)
	if h.asks {
		if !bytes.HasPrefix(answer, []byte{11, 0, 0, 3, 0, 0, 0, 16}) {
			c.Write(record(22, []byte("a certificate was shown")))
			return nil
		}
		answer = answer[7:]
	}
	theirs, err := ecdh.X25519().NewPublicKey(answer[5:37])
	if err != nil {
		return err
	}
	shared, err := key.ECDH(theirs)
	if err != nil {
		return err
	}
	both := append(bytes.Clone(client), server...)
	master := prf(shared, "master secret", both, 48)
	if h.uses {
		sum := sha256.Sum256(seen)
		master = prf(shared, "extended master secret", sum[:], 48)
	}
	keys := prf(master, "key expansion", append(bytes.Clone(server), client...), 40)
	seal := func(key, salt []byte) cipher.AEAD {
		b, _ := aes.NewCipher(key)
		a, _ := cipher.NewGCM(b)
		return a
	}
	open, hide := seal(keys[:16], nil), seal(keys[16:32], nil)
	head := func(count, kind byte, n int) []byte {
		return []byte{0, 0, 0, 0, 0, 0, 0, count, kind, 3, 3, byte(n >> 8), byte(n)}
	}
	count := byte(0)
	send := func(kind byte, data []byte) {
		// The visible part of a nonce need not be the number of the record.
		visible := []byte{9, 8, 7, 6, 5, 4, 3, count}
		nonce := append(bytes.Clone(keys[36:40]), visible...)
		c.Write(record(kind, append(visible, hide.Seal(nil, nonce, data, head(count, kind, len(data)))...)))
		count++
	}
	if kind, _, err := read(); err != nil || kind != 20 {
		return err
	}
	_, last, err := read()
	if err != nil {
		return err
	}
	plain, err := open.Open(nil, append(bytes.Clone(keys[32:36]), last[:8]...), last[8:], head(0, 22, len(last)-24))
	if err != nil && h.says == h.uses {
		return err
	}
	seen = append(seen, plain...)
	sum := sha256.Sum256(seen)
	c.Write(record(20, []byte{1}))
	send(22, message(20, prf(master, "server finished", sum[:], 12)))
	send(23, []byte("by hand"))
	send(21, []byte{1, 0})
	return nil
}

// A client reaches servers that have only TLS 1.2, and nobody brings it there otherwise.
func TestOlderTLS(t *testing.T) {
	t.Parallel()
	client := program(t, visitingOlder, "fn f(address: bytes, trusted: bytes, certificates: bytes, key: bytes, newest: int) -> bytes:\n    ensure true\n", "f")
	ec := func(c elliptic.Curve) crypto.Signer {
		k, err := ecdsa.GenerateKey(c, rand.Reader)
		if err != nil {
			t.Fatal(err)
		}
		return k
	}
	r2048, err := rsa.GenerateKey(rand.Reader, 2048)
	if err != nil {
		t.Fatal(err)
	}
	p256 := ec(elliptic.P256())
	ca := issue(t, p256, nil, authority)
	plain := func(*x509.Certificate) {}
	byEc, byRsa := issue(t, p256, &ca, plain), issue(t, r2048, &ca, plain)
	asking := func(c *x509.Certificate) { c.ExtKeyUsage = []x509.ExtKeyUsage{x509.ExtKeyUsageClientAuth} }
	pool := x509.NewCertPool()
	pool.AddCert(ca.Leaf)
	written := func(kind string, der []byte) []byte {
		return pem.EncodeToMemory(&pem.Block{Type: kind, Bytes: der})
	}
	visit := func(t *testing.T, serve func(net.Conn), guest *tls.Certificate, newest bool) string {
		t.Helper()
		l, err := net.Listen("tcp", "127.0.0.1:0")
		if err != nil {
			t.Fatal(err)
		}
		defer l.Close()
		go func() {
			c, err := l.Accept()
			if err != nil {
				return
			}
			defer c.Close()
			c.SetDeadline(time.Now().Add(10 * time.Second))
			serve(c)
		}()
		_, port, _ := net.SplitHostPort(l.Addr().String())
		dir, only := t.TempDir(), "0"
		if newest {
			only = "1"
		}
		file := func(name string, data []byte) string {
			name = filepath.Join(dir, name)
			if err := os.WriteFile(name, data, 0o600); err != nil {
				t.Fatal(err)
			}
			return name
		}
		var shown, key []byte
		if guest != nil {
			der, err := x509.MarshalPKCS8PrivateKey(guest.PrivateKey)
			if err != nil {
				t.Fatal(err)
			}
			shown, key = written("CERTIFICATE", guest.Certificate[0]), written("PRIVATE KEY", der)
		}
		got, err := output(t, client, file("address", []byte("localhost:"+port)), file("roots", written("CERTIFICATE", ca.Certificate[0])), file("shown", shown), file("key", key), only)
		if err != nil {
			t.Fatal(got, err)
		}
		return strings.TrimSuffix(got, "\n")
	}
	body := strings.Repeat("0123456789", 5000)
	byGo := func(change func(*tls.Config), way func(net.Conn) net.Conn, got chan<- []byte) func(net.Conn) {
		return func(raw net.Conn) {
			config := &tls.Config{Certificates: []tls.Certificate{byEc}, MaxVersion: tls.VersionTLS12, NextProtos: []string{"one"}}
			change(config)
			if way != nil {
				raw = way(raw)
			}
			c := tls.Server(raw, config)
			hello := make([]byte, 5)
			if _, err := io.ReadFull(c, hello); err != nil {
				return
			}
			if got != nil {
				if peers := c.ConnectionState().PeerCertificates; len(peers) > 0 {
					got <- peers[0].Raw
				} else {
					got <- nil
				}
			}
			io.WriteString(c, body)
			c.Close()
		}
	}
	same := func(*tls.Config) {}
	const older, broken = "the other side has no version of the protocol that this program knows", "what came is broken"
	for _, suite := range []uint16{
		tls.TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256, tls.TLS_ECDHE_ECDSA_WITH_AES_256_GCM_SHA384, tls.TLS_ECDHE_ECDSA_WITH_CHACHA20_POLY1305_SHA256,
		tls.TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256, tls.TLS_ECDHE_RSA_WITH_AES_256_GCM_SHA384, tls.TLS_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256,
	} {
		t.Run(tls.CipherSuiteName(suite), func(t *testing.T) {
			got := visit(t, byGo(func(c *tls.Config) {
				c.CipherSuites, c.Certificates = []uint16{suite}, []tls.Certificate{byEc, byRsa}
			}, nil, nil), nil, false)
			if got != "1.2 one "+body {
				t.Errorf("came %d bytes, %.80q", len(got), got)
			}
		})
	}
	for name, c := range map[string]struct {
		change func(*tls.Config)
		way    func(net.Conn) net.Conn
		newest bool
		want   string
	}{
		"P-256":            {func(c *tls.Config) { c.CurvePreferences = []tls.CurveID{tls.CurveP256} }, nil, false, "1.2 one " + body},
		"P-384":            {func(c *tls.Config) { c.Certificates = []tls.Certificate{issue(t, ec(elliptic.P384()), &ca, plain)} }, nil, false, "1.2 one " + body},
		"crumbs":           {same, func(c net.Conn) net.Conn { return crumbs{c} }, false, "1.2 one " + body},
		"no protocol":      {func(c *tls.Config) { c.NextProtos = nil }, nil, false, "1.2  " + body},
		"knows 1.3":        {func(c *tls.Config) { c.MaxVersion = 0 }, nil, false, "1.3 one " + body},
		"hidden 1.3":       {func(c *tls.Config) { c.MaxVersion = 0 }, func(c net.Conn) net.Conn { return &hiding{Conn: c} }, false, broken},
		"1.3 only":         {same, nil, true, older},
		"1.1":              {func(c *tls.Config) { c.MinVersion, c.MaxVersion = tls.VersionTLS10, tls.VersionTLS11 }, nil, false, older},
		"CBC":              {func(c *tls.Config) { c.CipherSuites = []uint16{tls.TLS_ECDHE_ECDSA_WITH_AES_128_CBC_SHA} }, nil, false, "connection refused"},
		"stranger":         {func(c *tls.Config) { c.Certificates = []tls.Certificate{issue(t, ec(elliptic.P256()), nil, plain)} }, nil, false, "the certificate is not good"},
		"changed greeting": {same, func(c net.Conn) net.Conn { return &spoiler{c, 20} }, false, broken},
		"changed data":     {same, func(c net.Conn) net.Conn { return &spoiler{c, 20000} }, false, broken},
	} {
		t.Run(name, func(t *testing.T) {
			if got := visit(t, byGo(c.change, c.way, nil), nil, c.newest); got != c.want {
				t.Errorf("came %d bytes, %.80q", len(got), got)
			}
		})
	}
	for name, key := range map[string]crypto.Signer{"P-256": p256, "P-521": ec(elliptic.P521()), "RSA": r2048} {
		t.Run("guest "+name, func(t *testing.T) {
			guest := issue(t, key, &ca, asking)
			ask := func(c *tls.Config) { c.ClientAuth, c.ClientCAs = tls.RequireAndVerifyClientCert, pool }
			from := make(chan []byte, 1)
			if got := visit(t, byGo(ask, nil, from), &guest, false); got != "1.2 one "+body {
				t.Fatalf("came %d bytes, %.80q", len(got), got)
			}
			if !bytes.Equal(<-from, guest.Certificate[0]) {
				t.Error("the server knows another guest")
			}
			if got := visit(t, byGo(ask, nil, nil), nil, false); got == "1.2 one "+body {
				t.Error("nobody was let in")
			}
		})
	}
	guest := issue(t, p256, &ca, asking)
	for name, c := range map[string]struct {
		server byHand
		want   string
	}{
		"extended":          {byHand{says: true, uses: true}, "1.2  by hand"},
		"not extended":      {byHand{}, "1.2  by hand"},
		"says but does not": {byHand{says: true}, broken},
		"does but says not": {byHand{uses: true}, broken},
		"marks":             {byHand{marks: true, says: true, uses: true}, broken},
		"forges":            {byHand{forges: true, says: true, uses: true}, broken},
		"data too early":    {byHand{early: true, says: true, uses: true}, broken},
		"asks for a guest without the extended secret": {byHand{asks: true}, "1.2  by hand"},
	} {
		t.Run("by hand "+name, func(t *testing.T) {
			got := visit(t, func(raw net.Conn) {
				if err := c.server.serve(raw, byEc); err != nil && c.want != broken {
					t.Log(err)
				}
			}, &guest, false)
			if got != c.want {
				t.Errorf("came %d bytes, %.80q", len(got), got)
			}
		})
	}
}
