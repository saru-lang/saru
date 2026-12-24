# Codes that only those who know a key can make for a message, after RFC 2104,
# with SHA-256.

use std.crypto.sha256

# The key in 64 bytes, each of them changed by the bits of pad.
def filled(key: bytes, pad: int) -> k: bytes:
    check len(k) == 64
    short = key if len(key) <= 64 else sha256.sha256(key)
    return [(short[i] if i < len(short) else 0) ^ pad for i in range(64)]

spec hmac(key: bytes, data: bytes) -> code: bytes:
    check len(code) == 32 and all(0 <= b < 256 for b in code)
    return sha256.sha256(filled(key, 0x5c) + sha256.sha256(filled(key, 0x36) + data))

# Whether two codes are the same. The time it takes does not tell where they differ.
spec same(a: bytes, b: bytes) -> bool:
    return a == b
