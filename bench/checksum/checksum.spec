# The Adler-32 checksum (RFC 1950) of a file, as a number.

use std.strconv

const PRIME = 65521   # the largest prime below 2 ** 16

type Sums(a: int, b: int)

def sums(s: bytes, n: int) -> Sums:
    decreases n
    if n <= 0: return Sums(1, 0)
    before = sums(s, n - 1)
    a = (before.a + s[n - 1]) % PRIME
    return Sums(a, (before.b + a) % PRIME)

spec checksum(input: bytes) -> bytes:
    last = sums(input, len(input))
    return strconv.int_text(last.b * 65536 + last.a)
