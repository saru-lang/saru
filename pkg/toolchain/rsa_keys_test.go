package toolchain

import (
	"crypto"
	"crypto/rsa"
	"crypto/sha256"
	"math/big"
	"os"
	"path/filepath"
	"testing"
)

const keyMaker = `use std::crypto::rsa
use std::encoding::binary
use std::random

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    if len(s) != 32:
        return out
    k = rsa.newKey(3072 if s[0] % 2 == 1 else 2048)
    salt = random.generateBytes(32)
    match k.signPss(s, salt):
        case Some(signature):
            part(mut out, signature)
        case None:
            return out
    part(mut out, k.public.n)
    part(mut out, k.public.e)
    part(mut out, k.p)
    part(mut out, k.q)
    part(mut out, k.dp)
    part(mut out, k.dq)
    part(mut out, k.inverse)
    return out

fn part(mut out: bytes, x: bytes):
    ensure true
    out.push(len(x) // 256 % 256)
    out.push(len(x) % 256)
    out.append(x)
`

func TestKeysOfRSA(t *testing.T) {
	t.Parallel()
	exe := program(t, keyMaker, bytesToBytes, "f")
	for i := range 4 {
		digest := sha256.Sum256([]byte{byte(i)})
		digest[0] = byte(i)
		file := filepath.Join(t.TempDir(), "digest")
		if err := os.WriteFile(file, digest[:], 0o600); err != nil {
			t.Fatal(err)
		}
		out, err := output(t, exe, file)
		if err != nil {
			t.Fatal(err)
		}
		var parts [][]byte
		for in := []byte(out); len(in) > 2; {
			n := int(in[0])<<8 + int(in[1])
			if len(in) < 2+n {
				t.Fatalf("%d: %d bytes came", i, len(out))
			}
			parts, in = append(parts, in[2:2+n]), in[2+n:]
		}
		if len(parts) != 8 {
			t.Fatalf("%d: %d parts", i, len(parts))
		}
		number := func(i int) *big.Int { return new(big.Int).SetBytes(parts[i]) }
		one := big.NewInt(1)
		p, q := number(3), number(4)
		both := new(big.Int).Mul(new(big.Int).Sub(p, one), new(big.Int).Sub(q, one))
		k := &rsa.PrivateKey{PublicKey: rsa.PublicKey{N: number(1), E: int(number(2).Int64())}, D: new(big.Int).ModInverse(number(2), both), Primes: []*big.Int{p, q}}
		k.Precompute()
		if err := k.Validate(); err != nil {
			t.Fatal(i, err)
		}
		if want := 2048 + i%2*1024; k.N.BitLen() != want || !p.ProbablyPrime(20) || !q.ProbablyPrime(20) {
			t.Errorf("%d: %d bits, or no primes", i, k.N.BitLen())
		}
		if k.Precomputed.Dp.Cmp(number(5)) != 0 || k.Precomputed.Dq.Cmp(number(6)) != 0 || k.Precomputed.Qinv.Cmp(number(7)) != 0 {
			t.Errorf("%d: the exponents or the inverse are others", i)
		}
		if err := rsa.VerifyPSS(&k.PublicKey, crypto.SHA256, digest[:], parts[0], &rsa.PSSOptions{SaltLength: 32}); err != nil {
			t.Error(i, err)
		}
	}
}
