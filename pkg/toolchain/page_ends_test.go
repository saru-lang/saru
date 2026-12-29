package toolchain

import (
	"bytes"
	"crypto/aes"
	"crypto/cipher"
	"crypto/sha1"
	"crypto/sha256"
	"crypto/sha3"
	"crypto/sha512"
	"encoding/binary"
	"errors"
	"fmt"
	"hash/crc32"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/std"
)

// The machine code that does the work of hashes and ciphers reads no byte behind the data,
// however long that is. Each piece ends with a file whose last page is full, and nothing can
// be read behind that. The results are those of Go.
func TestHashesReadOnlyTheirData(t *testing.T) {
	t.Parallel()
	prog, d := frontend.Load(&frontend.Package{Files: map[string]string{"spec.sa": "fn f(whole: bytes) -> out: List[int]:\n    ensure len(out) >= 0\n", "a.sa": `
use std::crypto::aes
use std::crypto::cipher::protocols
use std::crypto::sha1
use std::crypto::sha256
use std::crypto::sha3
use std::crypto::sha512
use std::hash::crc32

impl f(whole: bytes) -> List[int]:
    mut out: List[int] = []
    key = aes.newKey(whole[:16].clone())
    nonce: view bytes = whole[16:28]
    for k in range(340):
        n = k if k < 300 else 984 + k
        data: view bytes = whole[len(whole) - n:]
        few: view bytes = whole[len(whole) - n % 40:]
        see(sha1.sha1(data), mut out)
        see(sha256.sha256(data), mut out)
        see(sha512.sha512(data), mut out)
        see(sha3.sum256(data), mut out)
        out.push(crc32.sum(data))
        out.push(crc32.update(0, crc32.castagnoli, data))
        see(key.applyCtr(nonce, 7, data), mut out)
        hidden = protocols.encryptGcm(key, nonce, few, data)
        see(hidden, mut out)
        see(hidden[len(hidden) - 16:], mut out)
        match protocols.decryptGcm(key, nonce, few, hidden):
            case Some(shown): out.push(1 if shown == data else 0)
            case None: out.push(2)
        # what is given up is at the end of the page too
        match protocols.decryptGcm(key, nonce, few, data):
            case Some(_): out.push(1)
            case None: out.push(0)
        long: view bytes = whole[:32]
        sealed = protocols.encryptChaCha(long, nonce, few, data)
        out.push(1 if sealed == protocols.encryptChaCha(long, nonce, few.clone(), data.clone()) else 0)
        match protocols.decryptChaCha(long, nonce, few, sealed):
            case Some(shown): out.push(1 if shown == data else 0)
            case None: out.push(2)
        match protocols.decryptChaCha(long, nonce, few, data):
            case Some(_): out.push(1)
            case None: out.push(0)
    return out

fn see(xs: bytes, mut out: List[int]):
    mut n = 0
    for i, x in xs:
        if i < 4 or i >= len(xs) - 3:
            n = (n * 256 + x) % 0x100000000000000
    out.push(n)
`}, Shown: true}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	code, err := executable(prog, prog.Fn("f"), native.Options{CheckMemory: true, Target: tested(t)})
	if err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	exe, input := filepath.Join(dir, "f"), filepath.Join(dir, "input")
	whole := make([]byte, 1<<16)
	for i := range whole {
		whole[i] = byte(i*i>>3 ^ i*151)
	}
	if err := errors.Join(writeProgram(exe, code), os.WriteFile(input, whole, 0o600)); err != nil {
		t.Fatal(err)
	}
	var want []string
	see := func(xs []byte) {
		var last [8]byte
		if len(xs) > 7 {
			xs = slices.Concat(xs[:4], xs[len(xs)-3:])
		}
		copy(last[8-len(xs):], xs)
		want = append(want, fmt.Sprint(binary.BigEndian.Uint64(last[:])))
	}
	block, err := aes.NewCipher(whole[:16])
	if err != nil {
		t.Fatal(err)
	}
	gcm, err := cipher.NewGCM(block)
	if err != nil {
		t.Fatal(err)
	}
	nonce := whole[16:28]
	var lengths []int
	for k := range 340 {
		n := k
		if k >= 300 {
			n = 984 + k
		}
		data, few := whole[len(whole)-n:], whole[len(whole)-n%40:]
		one, two, three, four := sha1.Sum(data), sha256.Sum256(data), sha512.Sum512(data), sha3.Sum256(data)
		see(one[:])
		see(two[:])
		see(three[:])
		see(four[:])
		want = append(want, fmt.Sprint(crc32.ChecksumIEEE(data)), fmt.Sprint(crc32.Checksum(data, crc32.MakeTable(crc32.Castagnoli))))
		crossed := bytes.Clone(data)
		cipher.NewCTR(block, slices.Concat(nonce, []byte{0, 0, 0, 7})).XORKeyStream(crossed, crossed)
		see(crossed)
		hidden := gcm.Seal(nil, nonce, data, few)
		see(hidden)
		see(hidden[len(hidden)-16:])
		want = append(want, "1", "0", "1", "1", "0")
		lengths = append(lengths, n)
	}
	out, err := starting.run(false, exe, input)
	if err != nil {
		t.Fatalf("%v: %.300s", err, out)
	}
	got := strings.Fields(out)
	if len(got) != len(want) {
		t.Fatalf("%d results and not %d", len(got), len(want))
	}
	names := []string{"sha1", "sha256", "sha512", "sha3", "crc32", "crc32 of Castagnoli", "aes in counter mode", "gcm", "the tag of gcm", "gcm undone", "gcm of what is not one", "chacha20", "chacha20 undone", "chacha20 of what is not one"}
	for i := range want {
		if got[i] != want[i] {
			t.Fatalf("%s of %d bytes gives %s and not %s", names[i%len(names)], lengths[i/len(names)], got[i], want[i])
		}
	}
}

// Two lists of bytes are the same if each byte is, wherever the one that is not may stand,
// and nothing behind them is read.
func TestSameBytes(t *testing.T) {
	t.Parallel()
	prog, d := frontend.Load(&frontend.Package{Files: map[string]string{"spec.sa": "fn f(whole: bytes) -> out: List[int]:\n    ensure len(out) >= 0\n", "a.sa": `
impl f(whole: bytes) -> List[int]:
    mut out: List[int] = []
    for k in range(180):
        n = k if k < 170 else 150 + k
        end: view bytes = whole[len(whole) - n:]
        mut other = end.clone()
        mut right = 1 if end == other else 0
        for i in range(n):
            was = other[i]
            other[i] = was ^ 16
            if end == other:
                right = 2
            if other == end:
                right = 3
            other[i] = was
        out.push(right)
    return out
`}, Shown: true}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	code, err := executable(prog, prog.Fn("f"), native.Options{CheckMemory: true, Target: tested(t)})
	if err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	exe, input := filepath.Join(dir, "f"), filepath.Join(dir, "input")
	if err := errors.Join(writeProgram(exe, code), os.WriteFile(input, bytes.Repeat([]byte("abcdefg-"), 1<<13), 0o600)); err != nil {
		t.Fatal(err)
	}
	out, err := starting.run(false, exe, input)
	if got := strings.Fields(out); err != nil || len(got) != 180 || slices.ContainsFunc(got, func(s string) bool { return s != "1" }) {
		t.Errorf("%v %s", err, out)
	}
}

// A search that knows that all bytes are there takes several steps at once when it gets
// far. It finds the first byte that ends it, wherever that is, and reads none behind the
// lists: one of them ends with a file whose last page is full.
func TestLongSearches(t *testing.T) {
	t.Parallel()
	prog, d := frontend.Load(&frontend.Package{Files: map[string]string{"spec.sa": "fn f(whole: bytes) -> out: List[int]:\n    ensure len(out) >= 0\n", "a.sa": `
impl f(whole: bytes) -> List[int]:
    mut out: List[int] = []
    for k in range(90):
        n = k * 13 % 1160
        end: view bytes = whole[len(whole) - n:]
        for ahead in range(3):
            mut other: bytes = [0 for i in range(ahead * 5)]
            other.append(end)
            mut wrong = 0
            for i in range(n):
                at = ahead * 5 + i
                was = other[at]
                other[at] = was ^ 128
                if common(end, other, ahead * 5) != i:
                    wrong += 1
                if common(other[ahead * 5:], end, 0) != i:
                    wrong += 1
                if plain(end, other, ahead * 5) != i:
                    wrong += 1
                other[at] = 200
                if seek(other[ahead * 5:]) != i:
                    wrong += 1
                other[at] = was
            if seek(end) != n:
                wrong += 1
            if common(end, other, ahead * 5) != n:
                wrong += 1
            if plain(end, other, ahead * 5) != n:
                wrong += 1
            out.push(wrong)
    return out

fn common(s: bytes, other: bytes, at: int) -> int:
    require 0 <= at <= len(other) - len(s)
    mut k = 0
    while k < len(s) and s[k] == other[at + k]:
        decreases len(s) - k
        k += 1
    return k

fn seek(s: bytes) -> int:
    mut k = 0
    while k < len(s) and s[k] != 200:
        decreases len(s) - k
        k += 1
    return k

fn plain(s: bytes, other: bytes, at: int) -> int:
    require 0 <= at <= len(other) - len(s)
    mut k = 0
    while k < len(s) and other[at + k] < 128 and s[k] != 200:
        decreases len(s) - k
        k += 1
    return k
`}, Shown: true}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	code, err := executable(prog, prog.Fn("f"), native.Options{CheckMemory: true, Target: tested(t)})
	if err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	exe, input := filepath.Join(dir, "f"), filepath.Join(dir, "input")
	if err := errors.Join(writeProgram(exe, code), os.WriteFile(input, bytes.Repeat([]byte("abcdefg-"), 1<<13), 0o600)); err != nil {
		t.Fatal(err)
	}
	out, err := starting.run(false, exe, input)
	if got := strings.Fields(out); err != nil || len(got) != 270 || slices.ContainsFunc(got, func(s string) bool { return s != "0" }) {
		t.Errorf("%v %s", err, out)
	}
}
