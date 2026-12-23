# Checking RSA signatures, after RFC 8017.

use std.crypto.sha256
use std.internal.modular

# n is a product of two primes, and e the public exponent.
type Key(n: bytes, e: bytes)

def is_key(k: Key) -> bool:
    return 128 <= len(k.n) <= 1024 and 1 <= len(k.e) <= 8 and k.n[0] >= 128 and k.n[len(k.n) - 1] % 2 == 1

# The number x in count bytes, the largest place first.
def big_end(x: int, count: int) -> b: bytes:
    decreases count
    check count < 0 or len(b) == count
    if count <= 0: return ""
    return big_end(x // 256, count - 1) + [x % 256]

# What was signed, as far as the key can tell: signature ** e % n.
def opened(k: Key, signature: bytes) -> bytes:
    return big_end(modular.power(modular.number(signature), modular.number(k.e), modular.number(k.n)), len(k.n))

# A signature is a number below n in as many bytes.
def is_sound(k: Key, signature: bytes) -> bool:
    return is_key(k) and len(signature) == len(k.n) and modular.number(signature) < modular.number(k.n)

# What comes before a digest of SHA-256, SHA-384 or SHA-512 and says which it is.
def kind(size_of: int) -> bytes:
    if size_of == 32: return [0x30, 0x31, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x01, 0x05, 0x00, 0x04, 0x20]
    if size_of == 48: return [0x30, 0x41, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x02, 0x05, 0x00, 0x04, 0x30]
    return [0x30, 0x51, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x03, 0x05, 0x00, 0x04, 0x40]

# The older form, which certificates use.
spec verify(k: Key, digest: bytes, signature: bytes) -> bool:
    require len(digest) == 32 or len(digest) == 48 or len(digest) == 64
    if not is_sound(k, signature): return False
    end = kind(len(digest)) + digest
    filling = len(k.n) - 3 - len(end)
    return opened(k, signature) == [0, 1] + [255 for i in range(filling)] + [0] + end

# Bytes that hide others: the digests of seed with 0, 1, 2 and so on after it.
def mask(seed: bytes, n: int) -> m: bytes:
    decreases n
    check n < 0 or len(m) == 32 * n
    if n <= 0: return ""
    return mask(seed, n - 1) + sha256.sha256(seed + big_end(n - 1, 4))

def mixed(a: bytes, b: bytes) -> m: bytes:
    check len(m) == len(a)
    return [a[i] ^ b[i] for i in range(len(a))]

# The newer form, which TLS uses, with SHA-256 and a salt of 32 bytes. The
# opened signature is a hidden block, a digest and 0xbc. The block is zeros, a
# 1 and the salt. As n begins with a one bit, the first bit is not used.
spec verify_pss(k: Key, digest: bytes, signature: bytes) -> bool:
    require len(digest) == 32
    if not is_sound(k, signature): return False
    m = opened(k, signature)
    size_of = len(m) - 33
    code = m[size_of:len(m) - 1]
    block = mixed(m[:size_of], mask(code, (size_of + 31) // 32))
    salt = block[size_of - 32:]
    return m[len(m) - 1] == 0xbc and m[0] < 128
        and block[0] % 128 == 0 and all(b == 0 for b in block[1:size_of - 33]) and block[size_of - 33] == 1
        and code == sha256.sha256([0, 0, 0, 0, 0, 0, 0, 0] + digest + salt)
