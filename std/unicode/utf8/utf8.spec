# Unicode as bytes. A character is a number below 0x110000 that is no surrogate,
# and takes 1 to 4 bytes.

def is_char(c: int) -> bool:
    return 0 <= c < 0xd800 or 0xe000 <= c < 0x110000

# What stands for bytes that are no character.
const REPLACEMENT = 0xfffd

def encoded(c: int) -> bytes:
    if not is_char(c): return [0xef, 0xbf, 0xbd]
    if c < 0x80: return [c]
    if c < 0x800: return [0xc0 + c // 64, 0x80 + c % 64]
    if c < 0x10000: return [0xe0 + c // 4096, 0x80 + c // 64 % 64, 0x80 + c % 64]
    return [0xf0 + c // 262144, 0x80 + c // 4096 % 64, 0x80 + c // 64 % 64, 0x80 + c % 64]

spec encode(c: int) -> bytes:
    return encoded(c)

# A character, and how many bytes it takes. Bytes that are no character give
# REPLACEMENT and a size of 1, so that a reader can go on after them.
type Char(value: int, size: int)

def tail(s: bytes, i: int) -> bool:
    return i < len(s) and 0x80 <= s[i] < 0xc0

def char_at(s: bytes, i: int) -> r: Char:
    check 1 <= r.size <= 4 and is_char(r.value)
    bad = Char(REPLACEMENT, 1)
    if i < 0 or i >= len(s) or s[i] < 0: return bad
    if s[i] < 0x80: return Char(s[i], 1)
    if s[i] < 0xc2 or not tail(s, i + 1): return bad
    if s[i] < 0xe0: return Char((s[i] - 0xc0) * 64 + s[i + 1] - 0x80, 2)
    if not tail(s, i + 2): return bad
    if s[i] < 0xf0:
        c = (s[i] - 0xe0) * 4096 + (s[i + 1] - 0x80) * 64 + s[i + 2] - 0x80
        return Char(c, 3) if c >= 0x800 and is_char(c) else bad
    if s[i] >= 0xf5 or not tail(s, i + 3): return bad
    c = (s[i] - 0xf0) * 262144 + (s[i + 1] - 0x80) * 4096 + (s[i + 2] - 0x80) * 64 + s[i + 3] - 0x80
    return Char(c, 4) if 0x10000 <= c < 0x110000 else bad

# The character that begins at i.
spec decode(s: bytes, i: int) -> Char:
    require 0 <= i < len(s)
    return char_at(s, i)

law decode_reads_encode(c: int, rest: bytes):
    require is_char(c)
    check char_at(encoded(c) + rest, 0) == Char(c, len(encoded(c)))

def chars_from(s: bytes, i: int) -> list[int]:
    decreases len(s) - i
    if i < 0 or i >= len(s): return []
    c = char_at(s, i)
    return [c.value] + chars_from(s, i + c.size)

# All characters of a text.
spec chars(s: bytes) -> list[int]:
    return chars_from(s, 0)

def text_first(cs: list[int], n: int) -> bytes:
    decreases n
    if n <= 0: return ""
    return text_first(cs, n - 1) + encoded(cs[n - 1])

# The text that has these characters.
spec text(cs: list[int]) -> bytes:
    require len(cs) <= 0x1000000000000
    return text_first(cs, len(cs))

law chars_of_text(cs: list[int]):
    require all(is_char(c) for c in cs) and len(cs) <= 0x1000000000000
    check chars(text(cs)) == cs

def count_from(s: bytes, i: int) -> n: int:
    decreases len(s) - i
    check n >= 0 and (n == 0 or n <= len(s) - i)
    if i < 0 or i >= len(s): return 0
    return 1 + count_from(s, i + char_at(s, i).size)

spec count(s: bytes) -> n: int:
    check 0 <= n <= len(s)
    return count_from(s, 0)

law count_is_length(s: bytes):
    check count(s) == len(chars(s))

def is_valid_from(s: bytes, i: int) -> bool:
    decreases len(s) - i
    if i < 0 or i >= len(s): return True
    c = char_at(s, i)
    return (c.size > 1 or 0 <= s[i] < 0x80) and is_valid_from(s, i + c.size)

spec is_valid(s: bytes) -> bool:
    return is_valid_from(s, 0)

# With REPLACEMENT for each byte that belongs to no character.
spec to_valid(s: bytes) -> bytes:
    require len(s) <= 0x1000000000000
    return text(chars(s))
