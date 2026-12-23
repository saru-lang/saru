# Bytes as text after RFC 4648, with four characters for each three bytes.
# There are two alphabets, and the one for web addresses has '-' and '_' in
# place of '+' and '/'.

type Alphabet = Standard | Web

def letter(n: int, a: Alphabet) -> int:
    if n < 26: return 'A' + n
    if n < 52: return 'a' + n - 26
    if n < 62: return '0' + n - 52
    match a:
        case Standard: return '+' if n == 62 else '/'
        case Web: return '-' if n == 62 else '_'

# The characters for 1 to 3 bytes. "=" fills up the last four if padded.
def four(s: bytes, a: Alphabet, padded: bool) -> bytes:
    x = s[0]
    y = s[1] if len(s) > 1 else 0
    z = s[2] if len(s) > 2 else 0
    out = [letter(x // 4, a), letter(x % 4 * 16 + y // 16, a), letter(y % 16 * 4 + z // 64, a), letter(z % 64, a)]
    if len(s) == 1: return out[:2] + ("==" if padded else "")
    if len(s) == 2: return out[:3] + ("=" if padded else "")
    return out

# The first n threes of bytes.
def threes(data: bytes, a: Alphabet, n: int) -> bytes:
    decreases n
    if n <= 0: return ""
    return threes(data, a, n - 1) + four(data[3 * n - 3:3 * n], a, True)

spec encode(data: bytes, a: Alphabet, padded: bool) -> bytes:
    whole = len(data) // 3
    if len(data) % 3 == 0: return threes(data, a, whole)
    return threes(data, a, whole) + four(data[3 * whole:], a, padded)

# What a character stands for, or -1.
def value(c: int, a: Alphabet) -> int:
    if 'A' <= c <= 'Z': return c - 'A'
    if 'a' <= c <= 'z': return c - 'a' + 26
    if '0' <= c <= '9': return c - '0' + 52
    match a:
        case Standard: return 62 if c == '+' else 63 if c == '/' else -1
        case Web: return 62 if c == '-' else 63 if c == '_' else -1

type Decoded = Good(data: bytes) | Bad

# How much of the text comes before one or two "=" that make its length a
# multiple of four.
def bare_length(s: bytes) -> n: int:
    check 0 <= n <= len(s)
    if len(s) % 4 != 0 or len(s) == 0 or s[len(s) - 1] != '=': return len(s)
    return len(s) - 2 if s[len(s) - 2] == '=' else len(s) - 1

def bytes_of(s: bytes, a: Alphabet) -> bytes:
    w = value(s[0], a)
    x = value(s[1], a)
    y = value(s[2], a) if len(s) > 2 else 0
    z = value(s[3], a) if len(s) > 3 else 0
    return [w * 4 + x // 16, x % 16 * 16 + y // 4, y % 4 * 64 + z][:len(s) - 1]

def fours(s: bytes, a: Alphabet, n: int) -> bytes:
    decreases n
    if n <= 0: return ""
    return fours(s, a, n - 1) + bytes_of(s[4 * n - 4:4 * n], a)

# Whether the last characters, of which there are 2 or 3, leave no bit unused.
def ends_well(s: bytes, a: Alphabet) -> bool:
    return value(s[1], a) % 16 == 0 if len(s) == 2 else value(s[2], a) % 4 == 0

# "=" at the end may be left out. Anything else must be as encode writes it.
spec decode(s: bytes, a: Alphabet) -> Decoded:
    bare = s[:bare_length(s)]
    whole = len(bare) // 4
    rest = bare[4 * whole:]
    if len(rest) == 1 or not all(value(c, a) >= 0 for c in bare): return Bad
    if rest == "": return Good(fours(bare, a, whole))
    if not ends_well(rest, a): return Bad
    return Good(fours(bare, a, whole) + bytes_of(rest, a))

law comes_back(data: bytes, a: Alphabet, padded: bool):
    require all(0 <= b < 256 for b in data)
    check decode(encode(data, a, padded), a) == Good(data)
