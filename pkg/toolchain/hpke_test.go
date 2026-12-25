package toolchain

import (
	"bytes"
	"crypto/ecdh"
	"crypto/hpke"
	"crypto/rand"
	"encoding/binary"
	"os"
	"os/exec"
	"path/filepath"
	"testing"
)

const hpkes = `use std.crypto.ecdh
use std.crypto.hpke
use std.encoding.binary

# Part n of the input, each of which has its length ahead.
fn part(s: Bytes, n: int) -> view Bytes from s:
    ensure true
    mut at = 0
    mut left = n
    while at + 4 <= len(s):
        invariant 0 <= at <= len(s)
        decreases len(s) - at
        size = binary.big(s, at, 4)
        if size < 0 or size > len(s) - at - 4:
            return s[0:0]
        if left <= 0:
            return s[at + 4:at + 4 + size]
        left -= 1
        at += 4 + size
    return s[0:0]

fn add(mut out: Bytes, x: Bytes):
    ensure true
    out.append(binary.asBig(len(x), 4))
    out.append(x)

fn suite(s: Bytes) -> hpke.Suite:
    ensure true
    mut kind = ecdh.X25519
    mut hashed = hpke.Sha256
    mut cipher = hpke.Aes128
    if len(s) == 3:
        if s[0] == 1:
            kind = ecdh.P256
        if s[0] == 2:
            kind = ecdh.P384
        if s[1] == 1:
            hashed = hpke.Sha384
        if s[1] == 2:
            hashed = hpke.Sha512
        if s[2] == 1:
            cipher = hpke.Aes256
        if s[2] == 2:
            cipher = hpke.ChaCha
    return hpke.Suite(kind, hashed, cipher)

fn reads(mut r: hpke.Receiver, message: Bytes, mut out: Bytes):
    ensure true
    if len(message) < 1000000 and r.count < 100:
        match r.unseal("open", message):
            case Some(data):
                add(mut out, data)
            case None:
                add(mut out, "refused")

impl f(s: Bytes) -> Bytes:
    mut out: Bytes = []
    its = suite(part(s, 0))
    secret = part(s, 1)
    if len(secret) != ecdh.width(its.kind) or len(part(s, 6)) != ecdh.width(its.kind):
        return out
    match hpke.receive(its, secret, part(s, 2), "info"):
        case Some(got):
            mut r = got
            reads(mut r, part(s, 3), mut out)
            reads(mut r, "damaged message, which is not counted", mut out)
            reads(mut r, part(s, 4), mut out)
            add(mut out, r.export("context", 40))
        case None:
            return out
    match hpke.send(its, part(s, 5), "info", part(s, 6)):
        case Some(begun):
            add(mut out, begun.start)
            mut w = begun.sender.clone()
            if w.count < 100:
                one = w.seal("open", "from Saru")
                add(mut out, one)
            if w.count < 100:
                two = w.seal("open", "")
                add(mut out, two)
            add(mut out, w.export("context", 40))
        case None:
            return out
    return out
`

// Go reads what Saru seals and the other way around, in each suite.
func TestSealedForOwners(t *testing.T) {
	exe := program(t, hpkes, "fn f(s: Bytes) -> Bytes:\n    ensure true\n", "f")
	must := func(err error) {
		t.Helper()
		if err != nil {
			t.Fatal(err)
		}
	}
	for k, curve := range []ecdh.Curve{ecdh.X25519(), ecdh.P256(), ecdh.P384()} {
		for h, kdf := range []hpke.KDF{hpke.HKDFSHA256(), hpke.HKDFSHA384(), hpke.HKDFSHA512()} {
			for c, aead := range []hpke.AEAD{hpke.AES128GCM(), hpke.AES256GCM(), hpke.ChaCha20Poly1305()} {
				mine, err := curve.GenerateKey(rand.Reader)
				must(err)
				chance, err := curve.GenerateKey(rand.Reader)
				must(err)
				owner, err := hpke.NewDHKEMPrivateKey(mine)
				must(err)
				start, w, err := hpke.NewSender(owner.PublicKey(), kdf, aead, []byte("info"))
				must(err)
				one, err := w.Seal([]byte("open"), []byte("from Go"))
				must(err)
				// The ciphers do several blocks at once, and the rest in another way.
				long := bytes.Repeat([]byte("a message"), 600)[:[]int{63, 255, 256, 257, 512, 513, 769, 1000, 5000}[3*k+h]]
				two, err := w.Seal([]byte("open"), long)
				must(err)
				shared, err := w.Export("context", 40)
				must(err)
				var in []byte
				for _, x := range [][]byte{{byte(k), byte(h), byte(c)}, mine.Bytes(), start, one, two, mine.PublicKey().Bytes(), chance.Bytes()} {
					in = append(binary.BigEndian.AppendUint32(in, uint32(len(x))), x...)
				}
				file := filepath.Join(t.TempDir(), "in")
				must(os.WriteFile(file, in, 0o644))
				out, err := exec.Command(exe, file).Output()
				must(err)
				next := func() []byte {
					t.Helper()
					if len(out) < 4 || int(binary.BigEndian.Uint32(out)) > len(out)-4 {
						t.Fatalf("%d %d %d: the output ends early", k, h, c)
					}
					n := binary.BigEndian.Uint32(out)
					x := out[4 : 4+n]
					out = out[4+n:]
					return x
				}
				for _, want := range [][]byte{[]byte("from Go"), []byte("refused"), long, shared} {
					if got := next(); !bytes.Equal(got, want) {
						t.Fatalf("%d %d %d: read %q, not %q", k, h, c, got, want)
					}
				}
				r, err := hpke.NewRecipient(next(), owner, kdf, aead, []byte("info"))
				must(err)
				for _, want := range []string{"from Saru", ""} {
					if got, err := r.Open([]byte("open"), next()); err != nil || string(got) != want {
						t.Fatalf("%d %d %d: Go reads %q, not %q: %v", k, h, c, got, want, err)
					}
				}
				shared, err = r.Export("context", 40)
				must(err)
				if !bytes.Equal(next(), shared) {
					t.Fatalf("%d %d %d: other bytes are exported", k, h, c)
				}
			}
		}
	}
}
