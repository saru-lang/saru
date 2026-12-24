# Poly1305, after RFC 8439: 16 bytes that only those who know the key can make
# for a message. A key has 32 bytes and serves for one message only.

use std.encoding.binary
use std.math.bits

const PRIME = 0x3fffffffffffffffffffffffffffffffb      # 2**130 - 5

# The first half of the key, without the bits that would make it slow.
def factor(key: bytes) -> int:
    return binary.little(key, 0, 16) & 0x0ffffffc0ffffffc0ffffffc0fffffff

# The first n blocks of 16 bytes, each with a 1 after its last byte. The last
# block of a message may be shorter.
def sum_of(s: bytes, r: int, n: int) -> int:
    decreases n
    if n <= 0: return 0
    block = s[16 * (n - 1):16 * n]
    return (sum_of(s, r, n - 1) + binary.little(block, 0, len(block)) + bits.two(8 * len(block))) * r % PRIME

spec tag(key: bytes, s: bytes) -> bytes:
    require len(key) == 32
    return binary.as_little(sum_of(s, factor(key), (len(s) + 15) // 16) + binary.little(key[16:], 0, 16), 16)
