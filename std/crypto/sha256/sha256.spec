# SHA-256, after FIPS 180-4.

use std.encoding.binary
use std.internal.padding

const WORD = 0x100000000

# x turned n places to the right within 32 bits.
def turned(x: int, n: int) -> int: return (x >> n | x << 32 - n) % WORD

def choose(x: int, y: int, z: int) -> int: return x & y ^ (WORD - 1 - x) & z
def major(x: int, y: int, z: int) -> int: return x & y ^ x & z ^ y & z
def big0(x: int) -> int: return turned(x, 2) ^ turned(x, 13) ^ turned(x, 22)
def big1(x: int) -> int: return turned(x, 6) ^ turned(x, 11) ^ turned(x, 25)
def small0(x: int) -> int: return turned(x, 7) ^ turned(x, 18) ^ x >> 3
def small1(x: int) -> int: return turned(x, 17) ^ turned(x, 19) ^ x >> 10

# The first 32 bits of the fractions of the cube roots of the first 64 primes.
def keys() -> list[int]:
    return [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
        0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
        0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
        0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
        0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
        0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
        0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

type State(a: int, b: int, c: int, d: int, e: int, f: int, g: int, h: int)

# The first 32 bits of the fractions of the square roots of the first 8 primes.
def first() -> State:
    return State(0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19)

# The first n words that a block is stretched to.
def schedule(block: bytes, n: int) -> w: list[int]:
    decreases n
    check n < 0 or len(w) == n
    if n <= 0: return []
    w = schedule(block, n - 1)
    if n <= 16: return w + [binary.big(block, 4 * (n - 1), 4)]
    return w + [(small1(w[n - 3]) + w[n - 8] + small0(w[n - 16]) + w[n - 17]) % WORD]

def step(s: State, key: int, word: int) -> State:
    x = s.h + big1(s.e) + choose(s.e, s.f, s.g) + key + word
    y = big0(s.a) + major(s.a, s.b, s.c)
    return State((x + y) % WORD, s.a, s.b, s.c, (s.d + x) % WORD, s.e, s.f, s.g)

def steps(s: State, w: list[int], n: int) -> State:
    decreases n
    if n <= 0: return s
    return step(steps(s, w, n - 1), keys()[n - 1], w[n - 1])

def add(s: State, t: State) -> State:
    return State((s.a + t.a) % WORD, (s.b + t.b) % WORD, (s.c + t.c) % WORD, (s.d + t.d) % WORD,
        (s.e + t.e) % WORD, (s.f + t.f) % WORD, (s.g + t.g) % WORD, (s.h + t.h) % WORD)

# The state after the first n blocks.
def blocks(data: bytes, n: int) -> State:
    decreases n
    if n <= 0: return first()
    s = blocks(data, n - 1)
    return add(s, steps(s, schedule(data[64 * (n - 1):64 * n], 64), 64))

def state_bytes(s: State) -> b: bytes:
    check len(b) == 32 and all(0 <= c < 256 for c in b)
    return binary.as_big(s.a, 4) + binary.as_big(s.b, 4) + binary.as_big(s.c, 4) + binary.as_big(s.d, 4)
        + binary.as_big(s.e, 4) + binary.as_big(s.f, 4) + binary.as_big(s.g, 4) + binary.as_big(s.h, 4)

spec sha256(data: bytes) -> d: bytes:
    check len(d) == 32 and all(0 <= b < 256 for b in d)
    p = padding.padded(data, 64)
    return state_bytes(blocks(p, len(p) // 64))
