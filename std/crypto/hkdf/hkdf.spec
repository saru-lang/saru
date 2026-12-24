# Keys made from a secret, after RFC 5869, with SHA-256.

use std.crypto.hmac

# A secret whose bits need not be evenly spread becomes a key.
spec extract(salt: bytes, secret: bytes) -> key: bytes:
    check len(key) == 32 and all(0 <= b < 256 for b in key)
    return hmac.hmac(salt, secret)

# Part n of the bytes made from a key. The first is part 1.
def part(key: bytes, info: bytes, n: int) -> p: bytes:
    decreases n
    check (n <= 0 or len(p) == 32) and all(0 <= b < 256 for b in p)
    if n <= 0: return ""
    return hmac.hmac(key, part(key, info, n - 1) + info + [n])

def parts(key: bytes, info: bytes, n: int) -> p: bytes:
    decreases n
    check (n < 0 or len(p) == 32 * n) and all(0 <= b < 256 for b in p)
    if n <= 0: return ""
    return parts(key, info, n - 1) + part(key, info, n)

# As many bytes as are asked for. info says what they are for.
spec expand(key: bytes, info: bytes, length: int) -> out: bytes:
    require 0 <= length <= 255 * 32
    check len(out) == length and all(0 <= b < 256 for b in out)
    return parts(key, info, (length + 31) // 32)[:length]
