# Poly1305, after RFC 8439: 16 bytes that only those who know the key can make
# for a message. A key has 32 bytes and serves for one message only.

use std.math.bits

const PRIME = 0x3fffffffffffffffffffffffffffffffb      # 2**130 - 5

# The number that the first n bytes give, the smallest place first.
def number(s: bytes, n: int) -> int:
    decreases n
    if n <= 0: return 0
    return number(s, n - 1) + s[n - 1] * bits.two(8 * (n - 1))

# The first half of the key, without the bits that would make it slow.
def factor(key: bytes) -> int:
    return number(key, 16) & 0x0ffffffc0ffffffc0ffffffc0fffffff

# The first n blocks of 16 bytes, each with a 1 after its last byte. The last
# block of a message may be shorter.
def sum_of(s: bytes, r: int, n: int) -> int:
    decreases n
    if n <= 0: return 0
    block = s[16 * (n - 1):16 * n]
    return (sum_of(s, r, n - 1) + number(block, len(block)) + bits.two(8 * len(block))) * r % PRIME

# The last count bytes of n, the smallest place first.
def small_end(n: int, count: int) -> bytes:
    decreases count
    if count <= 0: return ""
    return [n % 256] + small_end(n // 256, count - 1)

spec tag(key: bytes, s: bytes) -> bytes:
    require len(key) == 32
    return small_end(sum_of(s, factor(key), (len(s) + 15) // 16) + number(key[16:], 16), 16)
