package toolchain

import (
	"bytes"
	"crypto/aes"
	"crypto/cipher"
	"crypto/ecdh"
	"crypto/ed25519"
	"crypto/hkdf"
	"crypto/hmac"
	"crypto/mlkem"
	"crypto/pbkdf2"
	"crypto/sha1"
	"crypto/sha256"
	"crypto/sha3"
	"crypto/sha512"
	"hash"
	"math/rand"
	"os"
	"path/filepath"
	"slices"
	"testing"
)

// The hashes of every beginning of the input.
const hashes = `use std::crypto::hkdf
use std::crypto::hmac
use std::crypto::pbkdf2
use std::crypto::sha1
use std::crypto::sha256
use std::crypto::sha3
use std::crypto::sha512
use std::hash

# What the kind of hash gives for data in pieces that grow by one, and after it
# for the same once more.
fn pieces[H: hash.Hash](kind: H, s: bytes) -> bytes:
    mut whole = kind.new()
    mut at = 0
    mut out: bytes = []
    for i in range(len(s)):
        invariant 0 <= at <= len(s)
        to = at + i if at + i <= len(s) else len(s)
        whole.add(s[at:to])
        out.append(whole.sum())
        at = to
    whole.add(s)
    out.append(whole.sum())
    return out

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    if len(s) != 300:
        return out
    for i in range(len(s) + 1):
        part = s[:i]
        out.append(part.toLowerAscii())
        out.append(sha256.sha256(part))
        out.append(sha1.sha1(part))
        out.append(sha512.sha512(part))
        out.append(sha3.sum256(part))
        out.append(hmac.hmac(sha256.new(), part, s))
    out.append(pieces(sha1.new(), s))
    out.append(pieces(sha256.new224(), s))
    out.append(pieces(sha256.new(), s))
    out.append(pieces(sha512.new256(), s))
    out.append(pieces(sha512.new384(), s))
    out.append(pieces(sha512.new(), s))
    out.append(pieces(sha3.new224(), s))
    out.append(pieces(sha3.new256(), s))
    out.append(pieces(sha3.new384(), s))
    out.append(pieces(sha3.new512(), s))
    out.append(sha3.shake128(s, 1000))
    out.append(sha3.shake256(s[:136], 272))
    mut narrow = sha3.newShake128()
    mut broad = sha3.newShake256()
    for i in range(10):
        narrow.add(s[i * 30:i * 30 + 30])
        broad.add(s[i * 20:i * 20 + 20])
    for i in range(60):
        narrow.read(i * 7, mut out)
        broad.read(i, mut out)
    mut code = hmac.new(sha512.new(), s)
    code.add(s[:100])
    code.reset()
    code.add(s[:7])
    code.add(s[7:])
    out.append(code.sum())
    out.append(hkdf.expand(sha1.new(), hkdf.extract(sha1.new(), s[:9], s), s[:50], 99))
    out.append(pbkdf2.deriveKey(sha512.new384(), s[:20], s[20:30], 3, 70))
    return out
`

func TestHashesAreThoseOfGo(t *testing.T) {
	t.Parallel()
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
		sha1.New, sha256.New224, sha256.New, sha512.New512_256, sha512.New384, sha512.New,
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
	narrow, broad := sha3.NewSHAKE128(), sha3.NewSHAKE256()
	narrow.Write(data)
	broad.Write(data[:200])
	for i := range 60 {
		a, b := make([]byte, 7*i), make([]byte, i)
		narrow.Read(a)
		broad.Read(b)
		want = append(append(want, a...), b...)
	}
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
	exe := program(t, code, "fn f(s: bytes) -> bytes:\n    ensure true\n", "f")
	for _, processor := range []string{"", "Haswell-noTSX", "Haswell-noTSX,-aes,-pclmulqdq"} {
		var more []string
		if processor != "" {
			more = []string{"QEMU_CPU=" + processor}
		}
		out, err := outputWith(t, more, exe, file)
		if got := bytes.TrimSuffix([]byte(out), []byte("\n")); err != nil || !bytes.Equal(got, want) {
			n := 0
			for n < min(len(got), len(want)) && got[n] == want[n] {
				n++
			}
			from := max(n-40, 0)
			t.Fatalf("%q: another result, %v; %d bytes, not %d; %q, not %q", processor, err, len(got), len(want),
				got[from:min(n+40, len(got))], want[from:min(n+40, len(want))])
		}
	}
}

const seals = `use std::crypto::aes
use std::crypto::cipher::protocols

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    if len(s) != 700:
        return out
    a = aes.newKey(s[:16].clone())
    b = aes.newKey(s[:24].clone())
    c = aes.newKey(s[:32].clone())
    for i in range(len(s)):
        out.append(a.encrypt(s[i % 80:i % 80 + 16]))
        out.append(protocols.encryptGcm(a, s[40:52], s[:i // 3], s[:i]))
        out.append(protocols.encryptGcm(b, s[41:53], s[:i // 2], s[:i]))
        z = protocols.encryptGcm(c, s[42:54], s[:i], s[:i])
        out.append(z)
        match protocols.decryptGcm(c, s[42:54], s[:i], z):
            case Some(d):
                out.append(d)
            case None:
                out.push(1)
        match protocols.decryptGcm(c, s[41:53], s[:i], z):
            case Some(_):
                out.push(2)
            case None:
                out.push(3)
    return out
`

func TestSealsAreThoseOfGo(t *testing.T) {
	t.Parallel()
	seal(t)
}

func seal(t *testing.T) {
	t.Helper()
	data := make([]byte, 700)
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

const modes = `use std::crypto::aes
use std::crypto::cipher::legacy

# Crosses s in pieces of n bytes.
fn pieces(key: view bytes, start: view bytes, s: bytes, n: int) -> out: bytes:
    require (len(key) == 16 or len(key) == 24 or len(key) == 32) and len(start) == 16 and n > 0
    ensure true
    mut c = legacy.Ctr.new(key.clone(), start.clone())
    mut done: bytes = []
    mut i = 0
    while i < len(s):
        invariant 0 <= i <= len(s)
        decreases len(s) - i
        end = i + n if n < len(s) - i else len(s)
        mut part = s[i:end].clone()
        c.apply(mut part)
        done.append(part)
        i = end
    return done

fn both(key: view bytes, s: bytes, mut out: bytes):
    require (len(key) == 16 or len(key) == 24 or len(key) == 32) and len(s) == 320
    ensure true
    k = aes.newKey(key.clone())
    first = s[32:48].clone()
    for i in range(1, 60):
        out.append(pieces(key, s[304:], s, i))
        data = legacy.pad(s[:i].clone())
        hidden = legacy.encryptCbc(k, first, data)
        out.append(hidden)
        match legacy.unpad(legacy.decryptCbc(k, first, hidden)):
            case Some(d):
                out.append(d)
            case None:
                out.push(1)
    out.append(legacy.decryptCbc(k, first, s))

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    if len(s) != 320:
        return out
    both(s[:16], s, mut out)
    both(s[:24], s, mut out)
    both(s[:32], s, mut out)
    return out
`

func TestModesAreThoseOfGo(t *testing.T) {
	t.Parallel()
	data := make([]byte, 320)
	rand.New(rand.NewSource(3)).Read(data)
	for i := 306; i < 319; i++ {
		data[i] = 255 // the counter comes to its end
	}
	var want []byte
	for _, size := range []int{16, 24, 32} {
		block, err := aes.NewCipher(data[:size])
		if err != nil {
			t.Fatal(err)
		}
		crossed := make([]byte, len(data))
		cipher.NewCTR(block, data[304:]).XORKeyStream(crossed, data)
		for i := 1; i < 60; i++ {
			want = append(want, crossed...)
			n := 16 - i%16
			hidden := append(bytes.Clone(data[:i]), bytes.Repeat([]byte{byte(n)}, n)...)
			cipher.NewCBCEncrypter(block, data[32:48]).CryptBlocks(hidden, hidden)
			want = append(append(want, hidden...), data[:i]...)
		}
		open := make([]byte, len(data))
		cipher.NewCBCDecrypter(block, data[32:48]).CryptBlocks(open, data)
		want = append(want, open...)
	}
	alike(t, modes, data, want)
}

const signatures = `use std::crypto::ed25519

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    if len(s) != 300:
        return out
    for i in range(100):
        key = ed25519.privateKey(s[i:i + 32].clone())
        mut code = key.sign(s[:2 * i])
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
	t.Parallel()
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

const agreements = `use std::crypto::ecdh

fn both(mut out: bytes, k: ecdh.Kind, one: bytes, other: bytes):
    ensure true
    a = k.privateKey(one.clone())
    b = k.privateKey(other.clone())
    if a is Some and b is Some:
        out.append(a.value.public)
        x = a.value.sharedSecret(b.value.public)
        y = b.value.sharedSecret(a.value.public)
        if x is Some and y is Some:
            out.append(x.value)
            out.push(1 if x.value == y.value else 0)
        mut wrong = b.value.public.clone()
        if len(wrong) > 40:
            wrong[40] = wrong[40] ^ 1
        out.push(1 if a.value.sharedSecret(wrong) is None else 0)

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    if len(s) != 300:
        return out
    for i in range(20):
        both(mut out, ecdh.X25519, s[i:i + 32], s[i + 50:i + 82])
        both(mut out, ecdh.P256, s[i:i + 32], s[i + 50:i + 82])
        both(mut out, ecdh.P384, s[i:i + 48], s[i + 50:i + 98])
    mut zeros: bytes = []
    for i in range(32):
        invariant len(zeros) == i
        zeros.push(0)
    key = ecdh.X25519.privateKey(s[:32].clone())
    if key is Some:
        shared = key.value.sharedSecret(zeros)
        out.push(1 if shared is None else 0)
    none = ecdh.P256.privateKey(zeros)
    out.push(1 if none is None else 0)
    return out
`

func TestAgreementsAreThoseOfGo(t *testing.T) {
	t.Parallel()
	data := make([]byte, 300)
	rand.New(rand.NewSource(4)).Read(data)
	var want []byte
	for i := range 20 {
		for k, curve := range []ecdh.Curve{ecdh.X25519(), ecdh.P256(), ecdh.P384()} {
			width := []int{32, 32, 48}[k]
			one, err := curve.NewPrivateKey(data[i : i+width])
			if err != nil {
				t.Fatal(err)
			}
			other, err := curve.NewPrivateKey(data[i+50 : i+50+width])
			if err != nil {
				t.Fatal(err)
			}
			shared, err := one.ECDH(other.PublicKey())
			if err != nil {
				t.Fatal(err)
			}
			want = append(append(append(want, one.PublicKey().Bytes()...), shared...), 1)
			if k == 0 {
				want = append(want, 0) // every number is a point
			} else {
				want = append(want, 1)
			}
		}
	}
	alike(t, agreements, data, append(want, 1, 1))
}

const enclosures = `use std::crypto::mlkem

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    if len(s) < 65:
        return out
    k: mlkem.Kind = mlkem.Kem768 if s[0] == 0 else mlkem.Kem1024
    key = k.privateKey(s[1:65].clone())
    public = key.publicKey()
    out.append(public)
    mut sent = s[65:].clone()
    opened(mut out, key.decapsulate(sent))
    if len(sent) > 700:
        sent[700] = sent[700] ^ 1
    opened(mut out, key.decapsulate(sent))
    out.push(1 if key.decapsulate(sent[1:]) is None else 0)
    mut wrong = public.clone()
    if len(wrong) > 2:
        wrong[0] = 0xff
        wrong[1] = 0xff
    out.push(1 if k.encapsulate(wrong) is None else 0)
    out.push(1 if k.encapsulate(public[1:]) is None else 0)
    match k.encapsulate(public):
        case Some(made):
            out.append(made.shared)
            out.append(made.ciphertext)
        case None:
            pass
    return out

fn opened(mut out: bytes, shared: Option[bytes]):
    ensure true
    if shared is Some:
        out.append(shared.value)
`

// Saru opens what Go closes, and Go opens what Saru closes. What was changed on the way gives
// both the same bytes, which are not those that were meant.
func TestEnclosuresAreThoseOfGo(t *testing.T) {
	t.Parallel()
	exe := program(t, enclosures, "fn f(s: bytes) -> bytes:\n    ensure true\n", "f")
	file := filepath.Join(t.TempDir(), "in")
	for i := range 20 {
		seed := make([]byte, 64)
		rand.New(rand.NewSource(int64(i))).Read(seed)
		must := func(b []byte, err error) []byte {
			t.Helper()
			if err != nil {
				t.Fatal(i, err)
			}
			return b
		}
		var public, shared, sent []byte
		var open func([]byte) ([]byte, error)
		if i%2 == 0 {
			key, err := mlkem.NewDecapsulationKey768(seed)
			if err != nil {
				t.Fatal(err)
			}
			public, open = key.EncapsulationKey().Bytes(), key.Decapsulate
			shared, sent = key.EncapsulationKey().Encapsulate()
		} else {
			key, err := mlkem.NewDecapsulationKey1024(seed)
			if err != nil {
				t.Fatal(err)
			}
			public, open = key.EncapsulationKey().Bytes(), key.Decapsulate
			shared, sent = key.EncapsulationKey().Encapsulate()
		}
		if err := os.WriteFile(file, slices.Concat([]byte{byte(i % 2)}, seed, sent), 0o644); err != nil {
			t.Fatal(err)
		}
		text, err := output(t, exe, file)
		if err != nil {
			t.Fatal(err)
		}
		changed := bytes.Clone(sent)
		changed[700] ^= 1
		want := slices.Concat(public, shared, must(open(changed)), []byte{1, 1, 1})
		out := []byte(text)
		if len(out) < len(want)+32+len(sent) || !bytes.Equal(out[:len(want)], want) {
			t.Fatalf("%d: %d bytes, and not those of Go", i, len(out))
		}
		made := out[len(want):]
		if got := must(open(made[32 : 32+len(sent)])); !bytes.Equal(got, made[:32]) {
			t.Errorf("%d: Go opens %x, and not %x", i, got, made[:32])
		}
	}
}
