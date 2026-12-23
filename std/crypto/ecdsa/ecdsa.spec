# Checking signatures made with elliptic curves, after FIPS 186-5, on the
# curves P-256 and P-384.

use std.internal.modular

# The points with y**2 == x**3 - 3 * x + b modulo p. Counting one of them, the
# base, n times leads back to the start. Numbers have width bytes.
type Curve(p: int, b: int, n: int, x: int, y: int, width: int)

type Kind = P256 | P384

def curve(k: Kind) -> Curve:
    match k:
        case P256: return Curve(
            0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff,
            0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b,
            0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551,
            0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296,
            0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5, 32)
        case P384: return Curve(
            0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff,
            0xb3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef,
            0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973,
            0xaa87ca22be8b05378eb1c71ef320ad746e1d3b628ba79b9859f741e082542a385502f25dbf55296c3a545e3872760ab7,
            0x3617de4a96262c6f5d9e98bf9292dc29f8f41dbd289a147ce9da3113b5f0b8c00a60b1ce1d7e819d7a431d7c90ea0e5f, 48)

type Point = Nowhere | At(x: int, y: int)

# The line through two points, or the one that touches a point that is taken
# twice, meets the curve once more. The sum is on the other side of the x axis
# from there.
def third(c: Curve, slope: int, x: int, y: int, u: int) -> Point:
    w = (slope * slope - x - u) % c.p
    return At(w, (slope * (x - w) - y) % c.p)

def sum_of(c: Curve, s: Point, t: Point) -> Point:
    match s:
        case Nowhere: return t
        case At(x, y):
            match t:
                case Nowhere: return s
                case At(u, v):
                    if x != u: return third(c, (v - y) * modular.inverse(u - x, c.p) % c.p, x, y, u)
                    if (y + v) % c.p == 0: return Nowhere
                    return third(c, (3 * x * x - 3) * modular.inverse(2 * y, c.p) % c.p, x, y, u)

# s added k times.
def times(c: Curve, k: int, s: Point) -> Point:
    decreases k
    if k <= 0: return Nowhere
    half = times(c, k // 2, s)
    twice = sum_of(c, half, half)
    return sum_of(c, twice, s) if k % 2 == 1 else twice

def is_on(c: Curve, x: int, y: int) -> bool:
    return x < c.p and y < c.p and y * y % c.p == (x * x * x - 3 * x + c.b) % c.p

# A key is a 4 and the two numbers of a point.
def is_key(c: Curve, key: bytes) -> bool:
    return len(key) == 1 + 2 * c.width and key[0] == 4
        and is_on(c, modular.number(key[1:1 + c.width]), modular.number(key[1 + c.width:]))

# Whether the owner of the key signed the digest with the numbers r and s.
def is_signed(c: Curve, key: bytes, digest: bytes, r: int, s: int) -> bool:
    if not (0 < r < c.n and 0 < s < c.n): return False
    w = modular.inverse(s, c.n)
    a = times(c, modular.number(digest[:c.width]) * w % c.n, At(c.x, c.y))
    b = times(c, r * w % c.n, At(modular.number(key[1:1 + c.width]), modular.number(key[1 + c.width:])))
    match sum_of(c, a, b):
        case Nowhere: return False
        case At(x, y): return x % c.n == r

spec verify(k: Kind, key: bytes, digest: bytes, r: bytes, s: bytes) -> bool:
    require len(digest) >= 1 and len(digest) <= 64 and len(r) <= 1000 and len(s) <= 1000
    return is_key(curve(k), key) and is_signed(curve(k), key, digest, modular.number(r), modular.number(s))
