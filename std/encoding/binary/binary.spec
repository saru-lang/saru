# Numbers as bytes, with the largest place first (big) or last (little), and
# numbers of a length that depends on their size (varint).

use std.math.bits

# The number that n bytes from at on give.
def big(s: bytes, at: int, n: int) -> int:
    decreases n
    if n <= 0: return 0
    return 256 * big(s, at, n - 1) + s[at + n - 1]

def little(s: bytes, at: int, n: int) -> int:
    decreases n
    if n <= 0: return 0
    return little(s, at, n - 1) + s[at + n - 1] * bits.two(8 * (n - 1))

# The last n bytes of x.
def as_big(x: int, n: int) -> b: bytes:
    decreases n
    check (n < 0 or len(b) == n) and all(0 <= c < 256 for c in b)
    if n <= 0: return ""
    return as_big(x // 256, n - 1) + [x % 256]

def as_little(x: int, n: int) -> b: bytes:
    decreases n
    check (n < 0 or len(b) == n) and all(0 <= c < 256 for c in b)
    if n <= 0: return ""
    return [x % 256] + as_little(x // 256, n - 1)

# Reading what stands at a place in s.
spec big16(s: bytes, at: int) -> int:
    require 0 <= at and at + 2 <= len(s)
    return big(s, at, 2)

spec big32(s: bytes, at: int) -> int:
    require 0 <= at and at + 4 <= len(s)
    return big(s, at, 4)

spec big64(s: bytes, at: int) -> int:
    require 0 <= at and at + 8 <= len(s)
    return big(s, at, 8)

spec little16(s: bytes, at: int) -> int:
    require 0 <= at and at + 2 <= len(s)
    return little(s, at, 2)

spec little32(s: bytes, at: int) -> int:
    require 0 <= at and at + 4 <= len(s)
    return little(s, at, 4)

spec little64(s: bytes, at: int) -> int:
    require 0 <= at and at + 8 <= len(s)
    return little(s, at, 8)

# Writing at the end of out.
spec put_big16(out: bytes, x: int) -> bytes:
    require 0 <= x < 0x10000
    return out + as_big(x, 2)

spec put_big32(out: bytes, x: int) -> bytes:
    require 0 <= x < 0x100000000
    return out + as_big(x, 4)

spec put_big64(out: bytes, x: int) -> bytes:
    require 0 <= x < 0x10000000000000000
    return out + as_big(x, 8)

spec put_little16(out: bytes, x: int) -> bytes:
    require 0 <= x < 0x10000
    return out + as_little(x, 2)

spec put_little32(out: bytes, x: int) -> bytes:
    require 0 <= x < 0x100000000
    return out + as_little(x, 4)

spec put_little64(out: bytes, x: int) -> bytes:
    require 0 <= x < 0x10000000000000000
    return out + as_little(x, 8)

# A varint has 7 bits in each byte, the smallest place first, and all bytes
# but the last have 128 added.
def as_varint(x: int) -> bytes:
    decreases x
    if x < 128: return [x]
    return [x % 128 + 128] + as_varint(x // 128)

spec put_varint(out: bytes, x: int) -> bytes:
    require 0 <= x < 0x10000000000000000
    return out + as_varint(x)

# More: s ends before the number does. Bad: 64 bits cannot hold it, or it is
# longer than it has to be. Got tells how many bytes were read.
type Varint = Got(x: int, read: int) | More | Bad

def varint_at(s: bytes, n: int, low: int, place: int) -> Varint:
    decreases 10 - n
    if n >= 10: return Bad
    if n >= len(s): return More
    x = low + s[n] % 128 * place
    if x >= 0x10000000000000000: return Bad
    if s[n] >= 128: return varint_at(s, n + 1, x, 128 * place)
    return Bad if n > 0 and s[n] == 0 else Got(x, n + 1)

spec varint(s: bytes) -> Varint:
    return varint_at(s, 0, 0, 1)

law comes_back(x: int, n: int):
    require n >= 0 and 0 <= x < bits.two(8 * n)
    check big(as_big(x, n), 0, n) == x and little(as_little(x, n), 0, n) == x

law goes_back(s: bytes):
    require all(0 <= b < 256 for b in s)
    check as_big(big(s, 0, len(s)), len(s)) == s and as_little(little(s, 0, len(s)), len(s)) == s

law fits(s: bytes, at: int, n: int):
    require 0 <= at and 0 <= n and at + n <= len(s) and all(0 <= b < 256 for b in s)
    check 0 <= big(s, at, n) < bits.two(8 * n) and 0 <= little(s, at, n) < bits.two(8 * n)

law varint_comes_back(x: int, rest: bytes):
    require 0 <= x < 0x10000000000000000
    check varint(as_varint(x) + rest) == Got(x, len(as_varint(x)))
