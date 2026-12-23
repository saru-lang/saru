# The stream cipher ChaCha20, after RFC 8439. The key has 32 bytes and the
# nonce 12. One key never takes the same nonce for two messages.

const WORD = 0x100000000

# x turned n places to the left within 32 bits.
def turned(x: int, n: int) -> int: return (x << n | x >> 32 - n) % WORD

type State(
    a: int, b: int, c: int, d: int, e: int, f: int, g: int, h: int,
    i: int, j: int, k: int, l: int, m: int, n: int, o: int, p: int)

type Four(a: int, b: int, c: int, d: int)

def quarter(s: Four) -> Four:
    a1 = (s.a + s.b) % WORD
    d1 = turned(s.d ^ a1, 16)
    c1 = (s.c + d1) % WORD
    b1 = turned(s.b ^ c1, 12)
    a2 = (a1 + b1) % WORD
    d2 = turned(d1 ^ a2, 8)
    c2 = (c1 + d2) % WORD
    return Four(a2, turned(b1 ^ c2, 7), c2, d2)

# Four quarters on the columns of the state and then four on its diagonals.
def double_round(s: State) -> State:
    v = quarter(Four(s.a, s.e, s.i, s.m))
    w = quarter(Four(s.b, s.f, s.j, s.n))
    x = quarter(Four(s.c, s.g, s.k, s.o))
    y = quarter(Four(s.d, s.h, s.l, s.p))
    p = quarter(Four(v.a, w.b, x.c, y.d))
    q = quarter(Four(w.a, x.b, y.c, v.d))
    r = quarter(Four(x.a, y.b, v.c, w.d))
    t = quarter(Four(y.a, v.b, w.c, x.d))
    return State(p.a, q.a, r.a, t.a, t.b, p.b, q.b, r.b, r.c, t.c, p.c, q.c, q.d, r.d, t.d, p.d)

def rounds(s: State, n: int) -> State:
    decreases n
    if n <= 0: return s
    return double_round(rounds(s, n - 1))

# The number that four bytes from at on give, the smallest place first.
def word_at(s: bytes, at: int) -> int:
    return s[at] + s[at + 1] * 0x100 + s[at + 2] * 0x10000 + s[at + 3] * 0x1000000

def start(key: bytes, count: int, nonce: bytes) -> State:
    return State(0x61707865, 0x3320646e, 0x79622d32, 0x6b206574,
        word_at(key, 0), word_at(key, 4), word_at(key, 8), word_at(key, 12),
        word_at(key, 16), word_at(key, 20), word_at(key, 24), word_at(key, 28),
        count % WORD, word_at(nonce, 0), word_at(nonce, 4), word_at(nonce, 8))

# The four bytes of x + y, the smallest place first.
def word_bytes(x: int, y: int) -> bytes:
    n = (x + y) % WORD
    return [n % 0x100, n // 0x100 % 0x100, n // 0x10000 % 0x100, n // 0x1000000]

# The 64 bytes of the stream that belong to one count.
def block(key: bytes, count: int, nonce: bytes) -> bytes:
    s = start(key, count, nonce)
    t = rounds(s, 10)
    return word_bytes(s.a, t.a) + word_bytes(s.b, t.b) + word_bytes(s.c, t.c) + word_bytes(s.d, t.d)
        + word_bytes(s.e, t.e) + word_bytes(s.f, t.f) + word_bytes(s.g, t.g) + word_bytes(s.h, t.h)
        + word_bytes(s.i, t.i) + word_bytes(s.j, t.j) + word_bytes(s.k, t.k) + word_bytes(s.l, t.l)
        + word_bytes(s.m, t.m) + word_bytes(s.n, t.n) + word_bytes(s.o, t.o) + word_bytes(s.p, t.p)

# Encrypts data, and decrypts what was encrypted. The first block of the stream
# has the number count.
spec cipher(key: bytes, count: int, nonce: bytes, data: bytes) -> out: bytes:
    require len(key) == 32 and len(nonce) == 12 and count >= 0
    require len(data) // 64 + count < WORD
    check len(out) == len(data)
    check all(out[i] == data[i] ^ block(key, count + i // 64, nonce)[i % 64] for i in range(len(data)))
