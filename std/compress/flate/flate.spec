# Compressed data, after RFC 1951. It is a row of bits, the lowest bit of each
# byte first, and comes in blocks. A block holds bytes as they are, or symbols,
# each written with a code that is short if the symbol is frequent.

# most is how long the data may get, so that a few bytes cannot fill the memory.
type Inflated =
      Whole(data: bytes, used: int)     # used is how many bytes of the input it took
    | Cut                               # the input ends too early
    | Bad                               # it is not compressed data
    | TooLong                           # there is more than most

def bit(s: bytes, at: int) -> b: int:
    check 0 <= b <= 1
    return s[at // 8] // (1 << at % 8) % 2

# The number in n bits from at on, the lowest bit first.
def bits(s: bytes, at: int, n: int) -> b: int:
    decreases n
    check b >= 0
    if n <= 0: return 0
    return bit(s, at) + 2 * bits(s, at + 1, n - 1)

# Codes. All that has to be known of a code is how many bits each symbol takes:
# shorter ones come first, then smaller symbols, and each takes the next number.

const LONGEST = 15

# How many of the first n symbols take size bits.
def count(sizes: list[int], size: int, n: int) -> c: int:
    decreases n
    check 0 <= c and (n < 0 or c <= n)
    if n <= 0: return 0
    return count(sizes, size, n - 1) + (1 if sizes[n - 1] == size else 0)

def how_many(sizes: list[int], size: int) -> int:
    return count(sizes, size, len(sizes))

# The symbol that has k others of its size before it, among those from i on.
def nth(sizes: list[int], size: int, k: int, i: int) -> int:
    decreases len(sizes) - i
    if i >= len(sizes): return 0
    if sizes[i] != size: return nth(sizes, size, k, i + 1)
    return i if k <= 0 else nth(sizes, size, k - 1, i + 1)

# How many numbers of size bits are left when shorter codes have taken theirs,
# or -1 if there were not enough.
def left(sizes: list[int], size: int) -> n: int:
    decreases size
    check n >= -1
    if size <= 0: return 1
    before = left(sizes, size - 1)
    now = 2 * before - how_many(sizes, size)
    return -1 if before < 0 or now < 0 else now

# A code has to use every number. As an exception it may have no symbol at all,
# or a single one of 1 bit.
def is_code(sizes: list[int]) -> bool:
    if not all(0 <= size <= LONGEST for size in sizes): return False
    return left(sizes, LONGEST) == 0 or count(sizes, 0, len(sizes)) == len(sizes)
        or how_many(sizes, 1) == 1 and count(sizes, 0, len(sizes)) == len(sizes) - 1

type Symbol = Is(symbol: int, next: int) | NoMore | NoSuch

# Reads one bit after another. number is what the bits before gave, twice, and
# first the smallest number of size bits that is a code.
def symbol_from(sizes: list[int], s: bytes, at: int, size: int, number: int, first: int) -> Symbol:
    decreases LONGEST + 1 - size
    if size > LONGEST: return NoSuch
    if at >= 8 * len(s): return NoMore
    now = number + bit(s, at)
    here = how_many(sizes, size)
    if now - first < here: return Is(nth(sizes, size, now - first, 0), at + 1)
    return symbol_from(sizes, s, at + 1, size + 1, 2 * now, 2 * (first + here))

def symbol(sizes: list[int], s: bytes, at: int) -> Symbol:
    return symbol_from(sizes, s, at, 1, 0, 0)

# A symbol below 256 is a byte, and 256 ends the block. A larger one is the
# length of something that came before, and how far back it was follows. Both
# may have more bits.

def length_base(symbol: int) -> int:
    k = symbol - 257
    if k < 8: return k + 3
    if k == 28: return 258
    return 3 + (4 + k % 4 << k // 4 - 1)

def length_more(symbol: int) -> int:
    k = symbol - 257
    return 0 if k < 8 or k == 28 else k // 4 - 1

def distance_base(symbol: int) -> int:
    return symbol + 1 if symbol < 4 else 1 + (2 + symbol % 2 << symbol // 2 - 1)

def distance_more(symbol: int) -> int:
    return 0 if symbol < 4 else symbol // 2 - 1

# What is copied may overlap with the copy.
def copied(out: bytes, distance: int, n: int) -> bytes:
    decreases n
    if n <= 0: return out
    before = copied(out, distance, n - 1)
    return before + [before[len(before) - distance]]

type Step = On(out: bytes, next: int) | Stop(why: Inflated)

# The symbols of a block from at on, up to its end.
def symbols(s: bytes, at: int, lengths: list[int], distances: list[int], out: bytes, most: int) -> Step:
    decreases 8 * len(s) - at
    match symbol(lengths, s, at):
        case NoMore: return Stop(Cut)
        case NoSuch: return Stop(Bad)
        case Is(sym, next):
            if next <= at or sym == 256: return On(out, next)
            if sym < 256: return Stop(TooLong) if len(out) >= most else symbols(s, next, lengths, distances, out + [sym], most)
            if sym > 285: return Stop(Bad)
            after = next + length_more(sym)
            if after > 8 * len(s): return Stop(Cut)
            n = length_base(sym) + bits(s, next, length_more(sym))
            match symbol(distances, s, after):
                case NoMore: return Stop(Cut)
                case NoSuch: return Stop(Bad)
                case Is(far, more):
                    if far > 29: return Stop(Bad)
                    end = more + distance_more(far)
                    if end > 8 * len(s): return Stop(Cut)
                    distance = distance_base(far) + bits(s, more, distance_more(far))
                    if distance > len(out): return Stop(Bad)
                    if len(out) + n > most: return Stop(TooLong)
                    if end <= at: return Stop(Bad)
                    return symbols(s, end, lengths, distances, copied(out, distance, n), most)

# The code that is used when a block has none of its own.
def fixed_lengths() -> list[int]:
    return [8 if i < 144 else 9 if i < 256 else 7 if i < 280 else 8 for i in range(288)]

def fixed_distances() -> list[int]:
    return [5 for i in range(30)]

# A block with codes of its own begins with the sizes of both, written with a
# third code, whose sizes come first in this order.
def order() -> list[int]:
    return [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]

# The sizes of the third code after k of them have been read.
def third(s: bytes, at: int, k: int) -> list[int]:
    decreases k
    if k <= 0: return [0 for i in range(19)]
    return set(third(s, at, k - 1), order()[k - 1], bits(s, at + 3 * (k - 1), 3))

def repeated(done: list[int], size: int, n: int) -> r: list[int]:
    decreases n
    check len(r) == len(done) + (n if n > 0 else 0)
    return done if n <= 0 else repeated(done, size, n - 1) + [size]

type Sizes = Got(sizes: list[int], next: int) | Failed(why: Inflated)

# Up to total sizes. A symbol up to 15 is a size, 16 repeats the last one, and
# 17 and 18 stand for zeros.
def sizes_from(s: bytes, at: int, code: list[int], done: list[int], total: int) -> Sizes:
    decreases total - len(done)
    if len(done) >= total: return Got(done, at) if len(done) == total else Failed(Bad)
    match symbol(code, s, at):
        case NoMore: return Failed(Cut)
        case NoSuch: return Failed(Bad)
        case Is(sym, next):
            if sym < 16: return sizes_from(s, next, code, done + [sym], total)
            more = 2 if sym == 16 else 3 if sym == 17 else 7
            if next + more > 8 * len(s): return Failed(Cut)
            if sym == 16 and len(done) == 0: return Failed(Bad)
            n = bits(s, next, more) + (11 if sym == 18 else 3)
            return sizes_from(s, next + more, code, repeated(done, done[len(done) - 1] if sym == 16 else 0, n), total)

def own_codes(s: bytes, at: int, out: bytes, most: int) -> Step:
    if at + 14 > 8 * len(s): return Stop(Cut)
    n = bits(s, at, 5) + 257
    m = bits(s, at + 5, 5) + 1
    k = bits(s, at + 10, 4) + 4
    if n > 286 or m > 30: return Stop(Bad)
    if at + 14 + 3 * k > 8 * len(s): return Stop(Cut)
    code = third(s, at + 14, k)
    if not is_code(code): return Stop(Bad)
    match sizes_from(s, at + 14 + 3 * k, code, [], n + m):
        case Failed(why): return Stop(why)
        case Got(sizes, next):
            if sizes[256] == 0 or not is_code(sizes[:n]) or not is_code(sizes[n:]): return Stop(Bad)
            return symbols(s, next, sizes[:n], sizes[n:], out, most)

# Bytes as they are start at a whole byte, with their number written twice, the
# second time with all bits turned.
def plain(s: bytes, at: int, out: bytes, most: int) -> Step:
    start = (at + 7) // 8
    if start + 4 > len(s): return Stop(Cut)
    n = s[start] + 256 * s[start + 1]
    if n + s[start + 2] + 256 * s[start + 3] != 0xffff: return Stop(Bad)
    if start + 4 + n > len(s): return Stop(Cut)
    if len(out) + n > most: return Stop(TooLong)
    return On(out + s[start + 4:start + 4 + n], 8 * (start + 4 + n))

def block(s: bytes, at: int, out: bytes, most: int) -> Step:
    kind = bits(s, at + 1, 2)
    if kind == 0: return plain(s, at + 3, out, most)
    if kind == 1: return symbols(s, at + 3, fixed_lengths(), fixed_distances(), out, most)
    if kind == 2: return own_codes(s, at + 3, out, most)
    return Stop(Bad)

# The blocks from at on. The first bit of the last one is 1.
def blocks(s: bytes, at: int, out: bytes, most: int) -> Inflated:
    decreases 8 * len(s) - at
    if at + 3 > 8 * len(s): return Cut
    match block(s, at, out, most):
        case Stop(why): return why
        case On(now, next):
            if bit(s, at) == 1: return Whole(now, (next + 7) // 8)
            return blocks(s, next, now, most) if next > at else Bad

spec read(s: bytes, most: int) -> Inflated:
    require 0 <= most < 0x1000000000000 and len(s) < 0x1000000000000
    return blocks(s, 0, "", most)

# Any way to write data is right if read gives the data back.
spec write(data: bytes) -> s: bytes:
    require len(data) < 0x1000000000000
    check blocks(s, 0, "", len(data)) == Whole(data, len(s))
