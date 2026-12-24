# Values in text.

# Whole numbers in decimal.

def digits(n: int) -> bytes:
    decreases n
    if n < 10: return ['0' + n]
    return digits(n // 10) + ['0' + n % 10]

def int_text(n: int) -> bytes:
    if n < 0: return "-" + digits(-n)
    return digits(n)

def is_digit(c: int) -> bool:
    return '0' <= c <= '9'

# A number is 1 to 18 decimal digits, so it always fits in an i64.
def is_number(s: bytes) -> bool:
    return 1 <= len(s) <= 18 and all(is_digit(c) for c in s)

def number_first(s: bytes, n: int) -> int:
    decreases n
    if n <= 0: return 0
    return number_first(s, n - 1) * 10 + s[n - 1] - '0'

def number(s: bytes) -> int:
    return number_first(s, len(s))

# Whole numbers to any base from 2 to 36

# 'a' stands for ten.
def digit_char(d: int) -> int:
    return '0' + d if d < 10 else 'a' + d - 10

def base_digits(n: int, base: int) -> bytes:
    decreases n
    if n < base or base < 2: return [digit_char(n)]
    return base_digits(n // base, base) + [digit_char(n % base)]

spec format_int(n: int, base: int) -> bytes:
    require 2 <= base <= 36
    return "-" + base_digits(-n, base) if n < 0 else base_digits(n, base)

# What a digit is worth. Small and capital letters are the same, and what is no
# digit is worth more than any.
def worth(c: int) -> int:
    if '0' <= c <= '9': return c - '0'
    if 'a' <= c <= 'z': return c - 'a' + 10
    if 'A' <= c <= 'Z': return c - 'A' + 10
    return 99

def value_first(s: bytes, base: int, n: int) -> int:
    decreases n
    if n <= 0: return 0
    return value_first(s, base, n - 1) * base + worth(s[n - 1])

type Parsed = Int(n: int) | Bad | TooLarge

# The number that s writes, with an optional sign ahead.
spec parse_int(s: bytes, base: int) -> Parsed:
    require 2 <= base <= 36
    signed = len(s) > 0 and (s[0] == '-' or s[0] == '+')
    plain = s[1:] if signed else s
    if len(plain) == 0 or not all(worth(c) < base for c in plain): return Bad
    n = value_first(plain, base, len(plain))
    if signed and s[0] == '-': return Int(-n) if n <= 0x8000000000000000 else TooLarge
    return Int(n) if n <= 0x7fffffffffffffff else TooLarge

law parse_reads_format(n: int, base: int):
    require 2 <= base <= 36 and -0x8000000000000000 <= n <= 0x7fffffffffffffff
    check parse_int(format_int(n, base), base) == Int(n)

# Yes and no

spec format_bool(b: bool) -> bytes:
    return "true" if b else "false"

type Truth = Known(b: bool) | Unknown

spec parse_bool(s: bytes) -> Truth:
    if s in ["1", "t", "T", "true", "True", "TRUE"]: return Known(True)
    if s in ["0", "f", "F", "false", "False", "FALSE"]: return Known(False)
    return Unknown

# Text in quotes, as it stands in a program. Bytes from 0x80 on, which belong
# to letters outside of ASCII, stay as they are.

def quoted_byte(c: int) -> bytes:
    if c == '"': return "\\\""
    if c == '\\': return "\\\\"
    if c == '\n': return "\\n"
    if c == '\r': return "\\r"
    if c == '\t': return "\\t"
    if c < 0x20 or c == 0x7f: return "\\x" + [digit_char(c // 16), digit_char(c % 16)]
    return [c]

def quoted_first(s: bytes, n: int) -> bytes:
    decreases n
    if n <= 0: return ""
    return quoted_first(s, n - 1) + quoted_byte(s[n - 1])

spec quote(s: bytes) -> bytes:
    require all(0 <= c < 256 for c in s) and len(s) < 0x10000000000000
    return "\"" + quoted_first(s, len(s)) + "\""

type Unquoted = Text(s: bytes) | NotQuoted

# Reads s from i on up to the quote that ends it, which has to be the last byte.
def unquoted_from(s: bytes, i: int, done: bytes) -> Unquoted:
    decreases len(s) - i
    if i < 1 or i >= len(s) or s[i] == '\n': return NotQuoted
    if s[i] == '"': return Text(done) if i == len(s) - 1 else NotQuoted
    if s[i] != '\\': return unquoted_from(s, i + 1, done + [s[i]])
    if i + 1 >= len(s): return NotQuoted
    c = s[i + 1]
    if c == '"' or c == '\\': return unquoted_from(s, i + 2, done + [c])
    if c == 'n': return unquoted_from(s, i + 2, done + ['\n'])
    if c == 'r': return unquoted_from(s, i + 2, done + ['\r'])
    if c == 't': return unquoted_from(s, i + 2, done + ['\t'])
    if c != 'x' or i + 3 >= len(s) or worth(s[i + 2]) >= 16 or worth(s[i + 3]) >= 16: return NotQuoted
    return unquoted_from(s, i + 4, done + [worth(s[i + 2]) * 16 + worth(s[i + 3])])

spec unquote(s: bytes) -> Unquoted:
    return unquoted_from(s, 1, "") if len(s) >= 2 and s[0] == '"' else NotQuoted

law unquote_reads_quote(s: bytes):
    require all(0 <= c < 256 for c in s) and len(s) < 0x10000000000000
    check unquote(quote(s)) == Text(s)
