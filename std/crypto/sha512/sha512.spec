# SHA-512 and SHA-384, after FIPS 180-4.

const WORD = 0x10000000000000000

# x turned n places to the right within 64 bits.
def turned(x: int, n: int) -> int: return (x >> n | x << 64 - n) % WORD

def choose(x: int, y: int, z: int) -> int: return x & y ^ (WORD - 1 - x) & z
def major(x: int, y: int, z: int) -> int: return x & y ^ x & z ^ y & z
def big0(x: int) -> int: return turned(x, 28) ^ turned(x, 34) ^ turned(x, 39)
def big1(x: int) -> int: return turned(x, 14) ^ turned(x, 18) ^ turned(x, 41)
def small0(x: int) -> int: return turned(x, 1) ^ turned(x, 8) ^ x >> 7
def small1(x: int) -> int: return turned(x, 19) ^ turned(x, 61) ^ x >> 6

# The first 64 bits of the fractions of the cube roots of the first 80 primes.
def keys() -> list[int]:
    return [
        0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
        0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
        0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
        0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
        0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
        0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
        0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
        0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
        0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
        0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
        0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
        0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
        0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
        0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
        0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
        0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
        0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
        0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
        0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
        0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817]

type State(a: int, b: int, c: int, d: int, e: int, f: int, g: int, h: int)

# The first 64 bits of the fractions of the square roots of the first 8 primes,
# and of the 8 after them.
def first512() -> State:
    return State(
        0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
        0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179)
def first384() -> State:
    return State(
        0xcbbb9d5dc1059ed8, 0x629a292a367cd507, 0x9159015a3070dd17, 0x152fecd8f70e5939,
        0x67332667ffc00b31, 0x8eb44a8768581511, 0xdb0c2e0d64f98fa7, 0x47b5481dbefa4fa4)

# The number that eight bytes from at on give, the largest place first.
def word_at(data: bytes, at: int) -> int:
    return data[at] * 0x100000000000000 + data[at + 1] * 0x1000000000000 + data[at + 2] * 0x10000000000
        + data[at + 3] * 0x100000000 + data[at + 4] * 0x1000000 + data[at + 5] * 0x10000
        + data[at + 6] * 0x100 + data[at + 7]

# The first n words that the block of 128 bytes from at on is stretched to.
def schedule(data: bytes, at: int, n: int) -> w: list[int]:
    decreases n
    check n < 0 or len(w) == n
    if n <= 0: return []
    w = schedule(data, at, n - 1)
    if n <= 16: return w + [word_at(data, at + 8 * (n - 1))]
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

# The state after the first n blocks, if it is s before them.
def blocks(s: State, data: bytes, n: int) -> State:
    decreases n
    if n <= 0: return s
    t = blocks(s, data, n - 1)
    return add(t, steps(t, schedule(data, 128 * (n - 1), 80), 80))

# The last count bytes of n, the largest place first.
def big_end(n: int, count: int) -> b: bytes:
    decreases count
    check count < 0 or len(b) == count
    if count <= 0: return ""
    return big_end(n // 256, count - 1) + [n % 256]

def zeros(n: int) -> z: bytes:
    decreases n
    check n < 0 or len(z) == n
    if n <= 0: return ""
    return zeros(n - 1) + [0]

# A bit, zeros and the length in bits fill up the last block.
def padded(data: bytes) -> bytes:
    return data + [0x80] + zeros((239 - len(data) % 128) % 128) + big_end(8 * len(data), 16)

def state_bytes(s: State) -> bytes:
    return big_end(s.a, 8) + big_end(s.b, 8) + big_end(s.c, 8) + big_end(s.d, 8)
        + big_end(s.e, 8) + big_end(s.f, 8) + big_end(s.g, 8) + big_end(s.h, 8)

def digest(s: State, data: bytes) -> bytes:
    p = padded(data)
    return state_bytes(blocks(s, p, len(p) // 128))

spec sha512(data: bytes) -> bytes:
    return digest(first512(), data)

spec sha384(data: bytes) -> bytes:
    return digest(first384(), data)[:48]
