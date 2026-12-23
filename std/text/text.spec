# Text as lists of bytes: decimal numbers and joining.

def digits(n: int) -> bytes:
    decreases n
    if n < 10: return ['0' + n]
    return digits(n // 10) + ['0' + n % 10]

def int_text(n: int) -> bytes:
    if n < 0: return "-" + digits(-n)
    return digits(n)

def is_digit(c: int) -> bool:
    return '0' <= c <= '9'

# Splitting always gives at least one part: split("", c) is [""].
def split_first(s: bytes, by: int, n: int) -> list[bytes]:
    decreases n
    if n <= 0: return [""]
    before = split_first(s, by, n - 1)
    if s[n - 1] == by: return before + [""]
    last = len(before) - 1
    return set(before, last, before[last] + [s[n - 1]])

def split(s: bytes, by: int) -> list[bytes]:
    return split_first(s, by, len(s))

# A number is 1 to 18 decimal digits, so it always fits in an i64.
def is_number(s: bytes) -> bool:
    return 1 <= len(s) <= 18 and all(is_digit(c) for c in s)

def number_first(s: bytes, n: int) -> int:
    decreases n
    if n <= 0: return 0
    return number_first(s, n - 1) * 10 + s[n - 1] - '0'

def number(s: bytes) -> int:
    return number_first(s, len(s))
