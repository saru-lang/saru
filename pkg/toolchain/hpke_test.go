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

const hpkes = `use std::crypto::ecdh
use std::crypto::hpke
use std::crypto::mlkem
use std::encoding::binary

# Part n of the input, each of which has its length ahead.
fn part(s: bytes, n: int) -> view bytes from s:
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

fn add(mut out: bytes, x: bytes):
    ensure true
    out.append(binary.asBig64(len(x), 4))
    out.append(x)

fn suite(s: bytes) -> hpke.Suite:
    ensure true
    mut kind = hpke.Curve(ecdh.X25519)
    mut hashed = hpke.Sha256
    mut cipher = hpke.Aes128
    if len(s) == 3:
        if s[0] == 1:
            kind = hpke.Curve(ecdh.P256)
        if s[0] == 2:
            kind = hpke.Curve(ecdh.P384)
        if s[0] == 3:
            kind = hpke.Curve(ecdh.P521)
        if s[0] == 4:
            kind = hpke.MlKem(mlkem.Kem768)
        if s[0] == 5:
            kind = hpke.MlKem(mlkem.Kem1024)
        if s[0] == 6:
            kind = hpke.MlKemX25519
        if s[0] == 7:
            kind = hpke.MlKemP256
        if s[0] == 8:
            kind = hpke.MlKemP384
        if s[1] == 1:
            hashed = hpke.Sha384
        if s[1] == 2:
            hashed = hpke.Sha512
        if s[2] == 1:
            cipher = hpke.Aes256
        if s[2] == 2:
            cipher = hpke.ChaCha
    return hpke.Suite(kind, hashed, cipher)

fn reads(mut r: hpke.Receiver, message: bytes, mut out: bytes):
    ensure true
    if len(message) < 1000000 and r.count < 100:
        match r.unseal("open", message):
            case Some(data):
                add(mut out, data)
            case None:
                add(mut out, "refused")

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    its = suite(part(s, 0))
    secret = part(s, 1)
    chance = part(s, 6)
    needs = hpke.chanceWidth(its.kind)
    if len(secret) != hpke.keyWidth(its.kind) or len(chance) < needs:
        return out
    match hpke.publicKey(its.kind, secret):
        case Some(public):
            add(mut out, public)
        case None:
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
    match hpke.send(its, part(s, 5), "info", chance[:needs]):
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
	t.Parallel()
	exe := program(t, hpkes, "fn f(s: bytes) -> bytes:\n    ensure true\n", "f")
	must := func(err error) {
		t.Helper()
		if err != nil {
			t.Fatal(err)
		}
	}
	kinds := []hpke.KEM{
		hpke.DHKEM(ecdh.X25519()), hpke.DHKEM(ecdh.P256()), hpke.DHKEM(ecdh.P384()), hpke.DHKEM(ecdh.P521()),
		hpke.MLKEM768(), hpke.MLKEM1024(), hpke.MLKEM768X25519(), hpke.MLKEM768P256(), hpke.MLKEM1024P384(),
	}
	for k, kind := range kinds {
		for h, kdf := range []hpke.KDF{hpke.HKDFSHA256(), hpke.HKDFSHA384(), hpke.HKDFSHA512()} {
			for c, aead := range []hpke.AEAD{hpke.AES128GCM(), hpke.AES256GCM(), hpke.ChaCha20Poly1305()} {
				owner, err := kind.GenerateKey()
				must(err)
				mine, err := owner.Bytes()
				must(err)
				chance := make([]byte, 100)
				rand.Read(chance)
				start, w, err := hpke.NewSender(owner.PublicKey(), kdf, aead, []byte("info"))
				must(err)
				one, err := w.Seal([]byte("open"), []byte("from Go"))
				must(err)
				// The ciphers do several blocks at once, and the rest in another way.
				long := bytes.Repeat([]byte("a message"), 600)[:[]int{63, 255, 256, 257, 512, 513, 769, 1000, 5000}[(3*k+h)%9]]
				two, err := w.Seal([]byte("open"), long)
				must(err)
				shared, err := w.Export("context", 40)
				must(err)
				var in []byte
				for _, x := range [][]byte{{byte(k), byte(h), byte(c)}, mine, start, one, two, owner.PublicKey().Bytes(), chance} {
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
				for _, want := range [][]byte{owner.PublicKey().Bytes(), []byte("from Go"), []byte("refused"), long, shared} {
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
