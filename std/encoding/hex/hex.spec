# Bytes as text with two hexadecimal digits each, as in "4f0c".

def digit(n: int) -> int:
    return '0' + n if n < 10 else 'a' + n - 10

def encode_first(data: bytes, n: int) -> bytes:
    decreases n
    if n <= 0: return ""
    return encode_first(data, n - 1) + [digit(data[n - 1] // 16), digit(data[n - 1] % 16)]

spec encode(data: bytes) -> bytes:
    return encode_first(data, len(data))

# What a digit stands for, or -1. Capital letters are digits as well.
def value(c: int) -> v: int:
    check -1 <= v < 16
    if '0' <= c <= '9': return c - '0'
    if 'a' <= c <= 'f': return c - 'a' + 10
    if 'A' <= c <= 'F': return c - 'A' + 10
    return -1

# The number that the first n digits write.
def number(s: bytes, n: int) -> int:
    decreases n
    if n <= 0: return 0
    return 16 * number(s, n - 1) + value(s[n - 1])

type Decoded = Good(data: bytes) | Bad

def is_hex(text: bytes) -> bool:
    return len(text) % 2 == 0 and all(value(c) >= 0 for c in text)

def decode_first(text: bytes, n: int) -> bytes:
    decreases n
    if n <= 0: return ""
    return decode_first(text, n - 1) + [value(text[2 * n - 2]) * 16 + value(text[2 * n - 1])]

spec decode(text: bytes) -> Decoded:
    return Good(decode_first(text, len(text) // 2)) if is_hex(text) else Bad

law comes_back(data: bytes):
    require all(0 <= b < 256 for b in data)
    check decode(encode(data)) == Good(data)
