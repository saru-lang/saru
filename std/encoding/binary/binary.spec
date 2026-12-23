# Numbers as bytes, with the largest place first (big) or last (little), and
# numbers of a length that depends on their size (varint).

def big(s: bytes, n: int) -> int:
    decreases n
    if n <= 0: return 0
    return 256 * big(s, n - 1) + s[n - 1]

def little(s: bytes) -> int:
    decreases len(s)
    if len(s) == 0: return 0
    return s[0] + 256 * little(s[1:])

def as_big(x: int, n: int) -> bytes:
    decreases n
    if n <= 0: return ""
    return as_big(x // 256, n - 1) + [x % 256]

def as_little(x: int, n: int) -> bytes:
    decreases n
    if n <= 0: return ""
    return [x % 256] + as_little(x // 256, n - 1)

# The first number that n bytes cannot hold.
def limit(n: int) -> int:
    decreases n
    if n <= 0: return 1
    return 256 * limit(n - 1)

# Reading what stands at a place in s.
spec big16(s: bytes, at: int) -> int:
    require 0 <= at and at + 2 <= len(s)
    return big(s[at:at + 2], 2)

spec big32(s: bytes, at: int) -> int:
    require 0 <= at and at + 4 <= len(s)
    return big(s[at:at + 4], 4)

spec big64(s: bytes, at: int) -> int:
    require 0 <= at and at + 8 <= len(s)
    return big(s[at:at + 8], 8)

spec little16(s: bytes, at: int) -> int:
    require 0 <= at and at + 2 <= len(s)
    return little(s[at:at + 2])

spec little32(s: bytes, at: int) -> int:
    require 0 <= at and at + 4 <= len(s)
    return little(s[at:at + 4])

spec little64(s: bytes, at: int) -> int:
    require 0 <= at and at + 8 <= len(s)
    return little(s[at:at + 8])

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
    require n >= 0 and x >= 0 and x < limit(n)
    check big(as_big(x, n), n) == x and little(as_little(x, n)) == x

law varint_comes_back(x: int, rest: bytes):
    require 0 <= x < 0x10000000000000000
    check varint(as_varint(x) + rest) == Got(x, len(as_varint(x)))
