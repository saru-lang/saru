package main

import (
	"crypto"
	"crypto/aes"
	"crypto/cipher"
	"crypto/ecdh"
	"crypto/ecdsa"
	"crypto/ed25519"
	"crypto/elliptic"
	"crypto/hmac"
	"crypto/mldsa"
	"crypto/mlkem"
	"crypto/pbkdf2"
	"crypto/rand"
	"crypto/rsa"
	"crypto/sha1"
	"crypto/sha256"
	"crypto/sha3"
	"crypto/sha512"
	"math/big"
)

func cryptoBench(which, times int, sec [][]byte) result {
	text := sec[sText]
	switch which {
	case 40:
		b := text[:64]
		us, h := benchLoop(times, func(k int) int {
			s := sha1.Sum(b)
			return mixBytes(0, s[:])
		})
		return result{us: us, checksum: h}
	case 41:
		us, h := benchLoop(times, func(k int) int {
			s := sha1.Sum(text)
			return mixBytes(0, s[:])
		})
		return result{us: us, checksum: h}
	case 42:
		b := text[:64]
		us, h := benchLoop(times, func(k int) int {
			s := sha256.Sum256(b)
			return mixBytes(0, s[:])
		})
		return result{us: us, checksum: h}
	case 43:
		us, h := benchLoop(times, func(k int) int {
			s := sha256.Sum256(text)
			return mixBytes(0, s[:])
		})
		return result{us: us, checksum: h}
	case 44:
		b := text[:64]
		us, h := benchLoop(times, func(k int) int {
			s := sha512.Sum512(b)
			return mixBytes(0, s[:])
		})
		return result{us: us, checksum: h}
	case 45:
		us, h := benchLoop(times, func(k int) int {
			s := sha512.Sum512(text)
			return mixBytes(0, s[:])
		})
		return result{us: us, checksum: h}
	case 46:
		b := text[:64]
		us, h := benchLoop(times, func(k int) int {
			s := sha3.Sum256(b)
			return mixBytes(0, s[:])
		})
		return result{us: us, checksum: h}
	case 47:
		us, h := benchLoop(times, func(k int) int {
			s := sha3.Sum256(text)
			return mixBytes(0, s[:])
		})
		return result{us: us, checksum: h}
	case 48:
		key := sec[sKey32]
		us, h := benchLoop(times, func(k int) int {
			m := hmac.New(sha256.New, key)
			m.Write(text)
			return mixBytes(0, m.Sum(nil))
		})
		return result{us: us, checksum: h}
	case 49, 50, 51, 52, 53, 54:
		key, nonce, iv := sec[sKey32], sec[sNonce12], sec[sIV16]
		block, err := aes.NewCipher(key)
		must(err)
		switch which {
		case 49:
			gcm, err := cipher.NewGCM(block)
			must(err)
			b := text[:64]
			us, h := benchLoop(times, func(k int) int {
				return mixBytes(0, gcm.Seal(nil, nonce, b, nil))
			})
			return result{us: us, checksum: h}
		case 50:
			gcm, err := cipher.NewGCM(block)
			must(err)
			ct := sec[sGCM64]
			us, h := benchLoop(times, func(k int) int {
				p, err := gcm.Open(nil, nonce, ct, nil)
				if err != nil {
					return -1
				}
				return mixBytes(0, p)
			})
			return result{us: us, checksum: h}
		case 51:
			gcm, err := cipher.NewGCM(block)
			must(err)
			us, h := benchLoop(times, func(k int) int {
				return mixBytes(0, gcm.Seal(nil, nonce, text, nil))
			})
			return result{us: us, checksum: h}
		case 52:
			gcm, err := cipher.NewGCM(block)
			must(err)
			ct := sec[sGCM1M]
			us, h := benchLoop(times, func(k int) int {
				p, err := gcm.Open(nil, nonce, ct, nil)
				if err != nil {
					return -1
				}
				return mixBytes(0, p)
			})
			return result{us: us, checksum: h}
		case 53:
			us, h := benchLoop(times, func(k int) int {
				dst := make([]byte, len(text))
				cipher.NewCTR(block, iv).XORKeyStream(dst, text)
				return mixBytes(0, dst)
			})
			return result{us: us, checksum: h}
		case 54:
			ct := sec[sCBC1M]
			us, h := benchLoop(times, func(k int) int {
				dst := make([]byte, len(ct))
				cipher.NewCBCDecrypter(block, iv).CryptBlocks(dst, ct)
				return mixBytes(0, dst)
			})
			return result{us: us, checksum: h}
		}
	case 55:
		priv := ed25519.NewKeyFromSeed(sec[sEdSeed])
		msg := text[:1024]
		var last []byte
		us, h := benchLoop(times, func(k int) int {
			last = ed25519.Sign(priv, msg)
			return mixBytes(0, last)
		})
		_ = last
		return result{us: us, checksum: h, size: int64(len(last)), hasSize: true}
	case 56:
		pub := ed25519.PublicKey(sec[sEdPub])
		msg, sig := text[:1024], sec[sEdSig]
		us, h := benchLoop(times, func(k int) int {
			if ed25519.Verify(pub, msg, sig) {
				return 1
			}
			return 0
		})
		return result{us: us, checksum: h}
	case 57, 58, 59, 60:
		curve := elliptic.P256()
		secret, pubBytes, digest, rBytes, sBytes := sec[sEc256Secret], sec[sEc256Pub], sec[sEc256Digest], sec[sEc256R], sec[sEc256S]
		if which >= 59 {
			curve = elliptic.P384()
			secret, pubBytes, digest, rBytes, sBytes = sec[sEc384Secret], sec[sEc384Pub], sec[sEc384Digest], sec[sEc384R], sec[sEc384S]
		}
		x, y := elliptic.Unmarshal(curve, pubBytes)
		if x == nil {
			panic("bad ecdsa public key")
		}
		pub := &ecdsa.PublicKey{Curve: curve, X: x, Y: y}
		if which == 58 || which == 60 {
			r := new(big.Int).SetBytes(rBytes)
			s := new(big.Int).SetBytes(sBytes)
			us, h := benchLoop(times, func(k int) int {
				if ecdsa.Verify(pub, digest, r, s) {
					return 1
				}
				return 0
			})
			return result{us: us, checksum: h}
		}
		d := new(big.Int).SetBytes(secret)
		priv := &ecdsa.PrivateKey{PublicKey: *pub, D: d}
		var last []byte
		us, h := benchLoop(times, func(k int) int {
			sig, err := ecdsa.SignASN1(rand.Reader, priv, digest)
			if err != nil {
				return -1
			}
			last = sig
			return 0
		})
		ok := ecdsa.VerifyASN1(pub, digest, last)
		if ok {
			h = mix(h, 1)
		}
		return result{us: us, checksum: h, size: int64(len(last)), hasSize: true}
	case 61, 62:
		var curve ecdh.Curve
		var secret, pub []byte
		if which == 61 {
			curve, secret, pub = ecdh.X25519(), sec[sEcdhXSecret], sec[sEcdhXPub]
		} else {
			curve, secret, pub = ecdh.P256(), sec[sEcdhPSecret], sec[sEcdhPPub]
		}
		priv, err := curve.NewPrivateKey(secret)
		must(err)
		peer, err := curve.NewPublicKey(pub)
		must(err)
		us, h := benchLoop(times, func(k int) int {
			shared, err := priv.ECDH(peer)
			if err != nil {
				return -1
			}
			return mixBytes(0, shared)
		})
		return result{us: us, checksum: h}
	case 63, 64:
		n := new(big.Int).SetBytes(sec[sRsaN])
		e := new(big.Int).SetBytes(sec[sRsaE])
		pub := &rsa.PublicKey{N: n, E: int(e.Int64())}
		digest := sec[sRsaDigest]
		if which == 64 {
			sig := sec[sRsaSig]
			us, h := benchLoop(times, func(k int) int {
				if rsa.VerifyPSS(pub, crypto.SHA256, digest, sig, &rsa.PSSOptions{SaltLength: rsa.PSSSaltLengthEqualsHash}) == nil {
					return 1
				}
				return 0
			})
			return result{us: us, checksum: h}
		}
		priv := &rsa.PrivateKey{
			PublicKey: *pub,
			D:         new(big.Int).SetBytes(sec[sRsaD]),
			Primes:    []*big.Int{new(big.Int).SetBytes(sec[sRsaP]), new(big.Int).SetBytes(sec[sRsaQ])},
		}
		priv.Precompute()
		var last []byte
		us, h := benchLoop(times, func(k int) int {
			sig, err := rsa.SignPSS(rand.Reader, priv, crypto.SHA256, digest, &rsa.PSSOptions{SaltLength: rsa.PSSSaltLengthEqualsHash})
			if err != nil {
				return -1
			}
			last = sig
			return 0
		})
		if rsa.VerifyPSS(pub, crypto.SHA256, digest, last, &rsa.PSSOptions{SaltLength: rsa.PSSSaltLengthEqualsHash}) == nil {
			h = mix(h, 1)
		}
		return result{us: us, checksum: h, size: int64(len(last)), hasSize: true}
	case 65:
		dk, err := mlkem.NewDecapsulationKey768(sec[sMlkemSeed])
		must(err)
		ek := dk.EncapsulationKey()
		var lastShared, lastCT []byte
		us, h := benchLoop(times, func(k int) int {
			lastShared, lastCT = ek.Encapsulate()
			return 0
		})
		got, err := dk.Decapsulate(lastCT)
		if err == nil && string(got) == string(lastShared) {
			h = mix(h, 1)
		}
		return result{us: us, checksum: h, size: int64(len(lastCT)), hasSize: true}
	case 66:
		dk, err := mlkem.NewDecapsulationKey768(sec[sMlkemSeed])
		must(err)
		ct := sec[sMlkemCT]
		us, h := benchLoop(times, func(k int) int {
			shared, err := dk.Decapsulate(ct)
			if err != nil {
				return -1
			}
			return mixBytes(0, shared)
		})
		return result{us: us, checksum: h}
	case 67:
		sk, err := mldsa.NewPrivateKey(mldsa.MLDSA65(), sec[sMldsaSeed])
		must(err)
		msg := sec[sMldsaMsg]
		var last []byte
		us, h := benchLoop(times, func(k int) int {
			sig, err := sk.SignDeterministic(msg, &mldsa.Options{})
			if err != nil {
				return -1
			}
			last = sig
			return 0
		})
		if mldsa.Verify(sk.PublicKey(), msg, last, &mldsa.Options{}) == nil {
			h = mix(h, 1)
		}
		return result{us: us, checksum: h, size: int64(len(last)), hasSize: true}
	case 68:
		pub, err := mldsa.NewPublicKey(mldsa.MLDSA65(), sec[sMldsaPub])
		must(err)
		msg, sig := sec[sMldsaMsg], sec[sMldsaSig]
		us, h := benchLoop(times, func(k int) int {
			if mldsa.Verify(pub, msg, sig, &mldsa.Options{}) == nil {
				return 1
			}
			return 0
		})
		return result{us: us, checksum: h}
	case 69:
		password, salt := text[:16], sec[sKey32]
		us, h := benchLoop(times, func(k int) int {
			out, err := pbkdf2.Key(sha256.New, string(password), salt, 1000, 32)
			if err != nil {
				return -1
			}
			return mixBytes(0, out)
		})
		return result{us: us, checksum: h}
	}
	return result{}
}
