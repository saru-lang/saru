package toolchain

import (
	"bytes"
	"crypto/aes"
	"crypto/cipher"
	"crypto/ed25519"
	"crypto/hkdf"
	"crypto/hmac"
	"crypto/pbkdf2"
	"crypto/sha1"
	"crypto/sha256"
	"crypto/sha3"
	"crypto/sha512"
	"hash"
	"math/rand"
	"os"
	"path/filepath"
	"testing"
)

// The hashes of every beginning of the input.
const hashes = `use std.crypto.hkdf
use std.crypto.hmac
use std.crypto.pbkdf2
use std.crypto.sha1
use std.crypto.sha256
use std.crypto.sha3
use std.crypto.sha512
use std.hash
use std.strings

# What the kind of hash gives for data in pieces that grow by one, and after it
# for the same once more.
fn pieces[H: hash.Hash](kind: H, s: Bytes) -> Bytes:
    mut whole = kind.fresh()
    mut at = 0
    mut out: Bytes = []
    for i in range(len(s)):
        invariant 0 <= at <= len(s)
        to = at + i if at + i <= len(s) else len(s)
        whole.add(s[at:to])
        out.append(whole.sum())
        at = to
    whole.add(s)
    out.append(whole.sum())
    return out

impl f(s: Bytes) -> Bytes:
    mut out: Bytes = []
    for i in range(len(s) + 1):
        part = s[:i]
        out.append(strings.toLower(part))
        out.append(sha256.sha256(part))
        out.append(sha1.sha1(part))
        out.append(sha512.sha512(part))
        out.append(sha3.sum256(part))
        out.append(hmac.hmac(sha256.new(), part, s))
    out.append(pieces(sha1.new(), s))
    out.append(pieces(sha256.new(), s))
    out.append(pieces(sha512.new384(), s))
    out.append(pieces(sha512.new(), s))
    out.append(pieces(sha3.new224(), s))
    out.append(pieces(sha3.new256(), s))
    out.append(pieces(sha3.new384(), s))
    out.append(pieces(sha3.new512(), s))
    out.append(sha3.shake128(s, 1000))
    out.append(sha3.shake256(s[:136], 272))
    mut code = hmac.new(sha512.new(), s)
    code.add(s[:100])
    code.restart()
    code.add(s[:7])
    code.add(s[7:])
    out.append(code.sum())
    out.append(hkdf.expand(sha1.new(), hkdf.extract(sha1.new(), s[:9], s), s[:50], 99))
    out.append(pbkdf2.key(sha512.new384(), s[:20], s[20:30], 3, 70))
    return out
`

func TestHashesAreThoseOfGo(t *testing.T) {
	data := make([]byte, 300)
	rand.New(rand.NewSource(1)).Read(data)
	var want []byte
	for i := range len(data) + 1 {
		part := data[:i]
		a, b, c, d := sha256.Sum256(part), sha1.Sum(part), sha512.Sum512(part), sha3.Sum256(part)
		code := hmac.New(sha256.New, part)
		code.Write(data)
		want = code.Sum(bytes.Join([][]byte{want, lower(part), a[:], b[:], c[:], d[:]}, nil))
	}
	for _, kind := range []func() hash.Hash{
		sha1.New, sha256.New, sha512.New384, sha512.New,
		func() hash.Hash { return sha3.New224() }, func() hash.Hash { return sha3.New256() },
		func() hash.Hash { return sha3.New384() }, func() hash.Hash { return sha3.New512() },
	} {
		whole, at := kind(), 0
		for i := range len(data) {
			to := min(at+i, len(data))
			whole.Write(data[at:to])
			want = whole.Sum(want)
			at = to
		}
		whole.Write(data)
		want = whole.Sum(want)
	}
	want = append(append(want, sha3.SumSHAKE128(data, 1000)...), sha3.SumSHAKE256(data[:136], 272)...)
	code := hmac.New(sha512.New, data)
	code.Write(data)
	want = code.Sum(want)
	from, err := hkdf.Extract(sha1.New, data, data[:9])
	if err != nil {
		t.Fatal(err)
	}
	made, err := hkdf.Expand(sha1.New, from, string(data[:50]), 99)
	if err != nil {
		t.Fatal(err)
	}
	want = append(want, made...)
	key, err := pbkdf2.Key(sha512.New384, string(data[:20]), data[20:30], 3, 70)
	if err != nil {
		t.Fatal(err)
	}
	want = append(want, key...)
	alike(t, hashes, data, want)
}

// lower changes only the letters of English. The program does that on many bytes
// at once, with constants in registers that the instructions for hashes use too.
func lower(s []byte) []byte {
	out := bytes.Clone(s)
	for i, b := range out {
		if 'A' <= b && b <= 'Z' {
			out[i] = b + 32
		}
	}
	return out
}

// alike runs f of a program with data as its input, on processors with
// instructions for ciphers and hashes and without, and compares what it writes.
func alike(t *testing.T, code string, data, want []byte) {
	t.Helper()
	file := filepath.Join(t.TempDir(), "in")
	if err := os.WriteFile(file, data, 0o644); err != nil {
		t.Fatal(err)
	}
	exe := program(t, code, "fn f(s: Bytes) -> Bytes:\n    ensure true\n", "f")
	for _, processor := range []string{"", "Haswell-noTSX", "Haswell-noTSX,-aes,-pclmulqdq"} {
		if processor != "" {
			t.Setenv("QEMU_CPU", processor)
		}
		out, err := output(t, exe, file)
		if got := bytes.TrimSuffix([]byte(out), []byte("\n")); err != nil || !bytes.Equal(got, want) {
			t.Fatalf("%q: another result, %v; %d bytes, not %d", processor, err, len(got), len(want))
		}
	}
}

const seals = `use std.crypto.aes
use std.crypto.cipher

impl f(s: Bytes) -> Bytes:
    mut out: Bytes = []
    if len(s) != 300:
        return out
    a = aes.key(s[:16].own())
    b = aes.key(s[:24].own())
    c = aes.key(s[:32].own())
    for i in range(len(s)):
        out.append(a.encrypt(s[i % 80:i % 80 + 16]))
        out.append(cipher.seal(a, s[40:52], s[:i // 3], s[:i]))
        out.append(cipher.seal(b, s[41:53], s[:i // 2], s[:i]))
        z = cipher.seal(c, s[42:54], s[:i], s[:i])
        out.append(z)
        match cipher.unseal(c, s[42:54], s[:i], z):
            case Some(d):
                out.append(d)
            case None:
                out.push(1)
        match cipher.unseal(c, s[41:53], s[:i], z):
            case Some(d):
                out.push(2)
            case None:
                out.push(3)
    return out
`

func TestSealsAreThoseOfGo(t *testing.T) {
	data := make([]byte, 300)
	rand.New(rand.NewSource(2)).Read(data)
	var want []byte
	seal := func(key, nonce, open, s []byte) {
		block, err := aes.NewCipher(key)
		if err != nil {
			t.Fatal(err)
		}
		mode, err := cipher.NewGCM(block)
		if err != nil {
			t.Fatal(err)
		}
		want = mode.Seal(want, nonce, s, open)
	}
	block, err := aes.NewCipher(data[:16])
	if err != nil {
		t.Fatal(err)
	}
	for i := range data {
		one := make([]byte, 16)
		block.Encrypt(one, data[i%80:])
		want = append(want, one...)
		seal(data[:16], data[40:52], data[:i/3], data[:i])
		seal(data[:24], data[41:53], data[:i/2], data[:i])
		seal(data[:32], data[42:54], data[:i], data[:i])
		want = append(append(want, data[:i]...), 3)
	}
	alike(t, seals, data, want)
}

const signatures = `use std.crypto.ed25519

impl f(s: Bytes) -> Bytes:
    mut out: Bytes = []
    if len(s) != 300:
        return out
    for i in range(100):
        key = ed25519.owner(s[i:i + 32].own())
        mut code = ed25519.sign(key, s[:2 * i])
        out.append(key.public)
        out.append(code)
        out.push(1 if ed25519.verify(key.public, s[:2 * i], code) else 0)
        out.push(1 if ed25519.verify(key.public, s[:2 * i + 1], code) else 0)
        if i % 64 < len(code):
            code[i % 64] = code[i % 64] ^ 1
        out.push(1 if ed25519.verify(key.public, s[:2 * i], code) else 0)
        out.push(1 if ed25519.verify(s[i:i + 32], s[:2 * i], code) else 0)
    return out
`

func TestSignaturesAreThoseOfGo(t *testing.T) {
	data := make([]byte, 300)
	rand.New(rand.NewSource(3)).Read(data)
	var want []byte
	for i := range 100 {
		key := ed25519.NewKeyFromSeed(data[i : i+32])
		want = append(append(want, key[32:]...), ed25519.Sign(key, data[:2*i])...)
		want = append(want, 1, 0, 0, 0)
	}
	alike(t, signatures, data, want)
}
