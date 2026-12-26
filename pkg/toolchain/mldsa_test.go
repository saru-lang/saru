package toolchain

import (
	"bytes"
	"crypto/mldsa"
	"math/rand"
	"os"
	"path/filepath"
	"testing"
)

const latticeSignatures = `use std::crypto::mldsa

fn one(mut out: bytes, k: mldsa.Kind, seed: bytes, data: bytes, chance: bytes):
    require len(seed) == 32 and len(chance) == 32
    ensure true
    key = mldsa.key(k, seed)
    public = key.public()
    mut signature = key.sign(data, "test", chance)
    out.append(public)
    out.append(signature)
    out.push(1 if mldsa.verify(k, public, data, "test", signature) else 0)
    out.push(1 if mldsa.verify(k, public, data, "", signature) else 0)
    out.push(1 if mldsa.verify(k, public, data, "test", signature[1:]) else 0)
    out.push(1 if mldsa.verify(k, public, seed, "test", signature) else 0)
    mut at = 0
    while at < len(signature):
        invariant at >= 0
        decreases len(signature) - at
        signature[at] = signature[at] ^ 1
        out.push(1 if mldsa.verify(k, public, data, "test", signature) else 0)
        signature[at] = signature[at] ^ 1
        at = at + 41

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    if len(s) != 300:
        return out
    mut none: bytes = []
    while len(none) < 32:
        decreases 32 - len(none)
        none.push(0)
    for i in range(8):
        one(mut out, mldsa.Dsa44, s[i:i + 32], s[40:40 + 30 * i], none)
        one(mut out, mldsa.Dsa65, s[i:i + 32], s[40:40 + 30 * i], none)
        one(mut out, mldsa.Dsa87, s[i:i + 32], s[40:40 + 30 * i], none)
        one(mut out, mldsa.Dsa44, s[i:i + 32], s[40:40 + 30 * i], s[i + 100:i + 132])
        one(mut out, mldsa.Dsa65, s[i:i + 32], s[40:40 + 30 * i], s[i + 100:i + 132])
        one(mut out, mldsa.Dsa87, s[i:i + 32], s[40:40 + 30 * i], s[i + 100:i + 132])
    return out
`

// Go signs the same way without chance, verifies what was signed with it, and
// refuses the same signatures that were changed in one place.
func TestLatticeSignaturesAreThoseOfGo(t *testing.T) {
	t.Parallel()
	data := make([]byte, 300)
	rand.New(rand.NewSource(6)).Read(data)
	file := filepath.Join(t.TempDir(), "in")
	if err := os.WriteFile(file, data, 0o644); err != nil {
		t.Fatal(err)
	}
	exe := program(t, latticeSignatures, "fn f(s: bytes) -> bytes:\n    ensure true\n", "f")
	text, err := output(t, exe, file)
	if err != nil {
		t.Fatal(err)
	}
	out := []byte(text)
	next := func(n int) []byte {
		if len(out) < n {
			t.Fatalf("%d bytes are missing", n-len(out))
		}
		part := out[:n]
		out = out[n:]
		return part
	}
	opts := &mldsa.Options{Context: "test"}
	for i := range 8 {
		seed, message := data[i:i+32], data[40:40+30*i]
		for _, chance := range []bool{false, true} {
			for _, kind := range []mldsa.Parameters{mldsa.MLDSA44(), mldsa.MLDSA65(), mldsa.MLDSA87()} {
				key, err := mldsa.NewPrivateKey(kind, seed)
				if err != nil {
					t.Fatal(err)
				}
				public := key.PublicKey()
				if !bytes.Equal(next(kind.PublicKeySize()), public.Bytes()) {
					t.Fatalf("%v, %d: another public key", kind, i)
				}
				signature := bytes.Clone(next(kind.SignatureSize()))
				if err := mldsa.Verify(public, message, signature, opts); err != nil {
					t.Fatalf("%v, %d, %v: %v", kind, i, chance, err)
				}
				if want, err := key.SignDeterministic(message, opts); err != nil || bytes.Equal(want, signature) == chance {
					t.Fatalf("%v, %d, %v: another signature, %v", kind, i, chance, err)
				}
				if got := next(4); !bytes.Equal(got, []byte{1, 0, 0, 0}) {
					t.Fatalf("%v, %d, %v: verified %v", kind, i, chance, got)
				}
				for at := 0; at < len(signature); at += 41 {
					signature[at] ^= 1
					want := mldsa.Verify(public, message, signature, opts) == nil
					signature[at] ^= 1
					if got := next(1)[0] == 1; got != want {
						t.Fatalf("%v, %d, %v, %d: verified %v, not %v", kind, i, chance, at, got, want)
					}
				}
			}
		}
	}
	if len(out) > 1 {
		t.Fatalf("%d bytes too many", len(out))
	}
}
