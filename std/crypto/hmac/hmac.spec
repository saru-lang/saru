# Codes that only those who know a key can make for a message, after RFC 2104,
# and keys made from a secret, after RFC 5869. Both rest on SHA-256.

use std.crypto.sha256

# The key in 64 bytes, each of them changed by the bits of pad.
def filled(key: bytes, pad: int) -> k: bytes:
    check len(k) == 64
    short = key if len(key) <= 64 else sha256.sha256(key)
    return [(short[i] if i < len(short) else 0) ^ pad for i in range(64)]

spec hmac(key: bytes, data: bytes) -> bytes:
    return sha256.sha256(filled(key, 0x5c) + sha256.sha256(filled(key, 0x36) + data))

# A secret whose bits need not be evenly spread becomes a key.
spec extract(salt: bytes, secret: bytes) -> bytes:
    return hmac(salt, secret)

# Part n of the bytes made from a key. The first is part 1.
def part(key: bytes, info: bytes, n: int) -> bytes:
    decreases n
    if n <= 0: return ""
    return hmac(key, part(key, info, n - 1) + info + [n])

def parts(key: bytes, info: bytes, n: int) -> bytes:
    decreases n
    if n <= 0: return ""
    return parts(key, info, n - 1) + part(key, info, n)

# As many bytes as are asked for. info says what they are for.
spec expand(key: bytes, info: bytes, length: int) -> bytes:
    require 0 <= length <= 255 * 32
    return parts(key, info, (length + 31) // 32)[:length]

# Whether two codes are the same. The time it takes does not tell where they differ.
spec same(a: bytes, b: bytes) -> bool:
    return a == b
