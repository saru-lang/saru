# Two sides that see only each other's public key agree on a secret, after
# RFC 7748. The curve is y**2 == x**3 + 486662 * x**2 + x modulo P, and only
# the x of a point is used, as the quotient x // z.

use std.encoding.binary
use std.internal.modular
use std.math.bits

const P = 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffed     # 2**255 - 19

type Point(x: int, z: int)

def twice(p: Point) -> Point:
    a = (p.x + p.z) * (p.x + p.z) % P
    b = (p.x - p.z) * (p.x - p.z) % P
    c = (a - b) % P
    return Point(a * b % P, c * (a + 121665 * c) % P)

# The sum of two points whose difference has the x given.
def sum_of(p: Point, q: Point, x: int) -> Point:
    a = (p.x - p.z) * (q.x + q.z) % P
    b = (p.x + p.z) * (q.x - q.z) % P
    return Point((a + b) * (a + b) % P, x * ((a - b) * (a - b)) % P)

# Two points that are always x apart: m times the point and m + 1 times it.
type Pair(low: Point, high: Point)

def times(m: int, x: int) -> Pair:
    decreases m
    if m <= 0: return Pair(Point(1, 0), Point(x, 1))
    half = times(m // 2, x)
    middle = sum_of(half.low, half.high, x)
    if m % 2 == 1: return Pair(middle, twice(half.high))
    return Pair(twice(half.low), middle)

# A private key is any 32 bytes. Some of their bits are always taken to be the same.
def secret_number(key: bytes) -> int:
    return binary.little(key, 0, 32) % bits.two(254) // 8 * 8 + bits.two(254)

def shared_number(m: int, x: int) -> int:
    p = times(m, x).low
    return p.x * modular.power(p.z, P - 2, P) % P

# All zeros if the other side sent a point that gives no secret, which TLS refuses.
spec shared(secret: bytes, public: bytes) -> bytes:
    require len(secret) == 32 and len(public) == 32
    return binary.as_little(shared_number(secret_number(secret), binary.little(public, 0, 32) % bits.two(255) % P), 32)

# The public key that belongs to a private one.
spec public_key(secret: bytes) -> bytes:
    require len(secret) == 32
    return binary.as_little(shared_number(secret_number(secret), 9), 32)
