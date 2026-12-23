# Addresses of the internet protocol. An address is the bytes that a packet has
# for it: 4 of them for version 4, and 16 for version 6.

use std.math.bits
use std.strconv
use std.strings

type Parsed = Address(address: bytes) | Wrong

# Version 4 is written as four numbers up to 255 without extra zeros in front,
# as in "192.0.2.1".

def is_part(s: bytes) -> bool:
    return 1 <= len(s) <= 3 and strconv.is_number(s) and strconv.number(s) <= 255 and (s[0] != '0' or len(s) == 1)

def is_four(s: bytes) -> bool:
    parts = strings.split(s, '.')
    return len(parts) == 4 and all(is_part(p) for p in parts)

def four(s: bytes) -> bytes:
    return [strconv.number(p) for p in strings.split(s, '.')]

# Version 6 is written as eight groups of up to four hexadecimal digits with
# colons between them. The last two may be written like version 4. "::" stands
# for one or more groups of zeros, as in "2001:db8::1" and "::ffff:192.0.2.1".

# What a digit stands for, or -1.
def digit(c: int) -> int:
    if '0' <= c <= '9': return c - '0'
    if 'a' <= c <= 'f': return c - 'a' + 10
    if 'A' <= c <= 'F': return c - 'A' + 10
    return -1

def is_group(s: bytes) -> bool:
    return 1 <= len(s) <= 4 and all(digit(c) >= 0 for c in s)

def group_first(s: bytes, n: int) -> int:
    decreases n
    if n <= 0: return 0
    return 16 * group_first(s, n - 1) + digit(s[n - 1])

def group(s: bytes) -> int:
    return group_first(s, len(s))

# Where the first "::" among the first n bytes begins, or -1.
def gap(s: bytes, n: int) -> at: int:
    decreases n
    check at == -1 or 0 <= at <= n - 2
    if n < 2: return -1
    before = gap(s, n - 1)
    if before >= 0: return before
    return n - 2 if s[n - 2:n] == "::" else -1

# The groups on one side of "::", of which there may be none.
def side(s: bytes) -> list[bytes]:
    if s == "": return []
    return strings.split(s, ':')

# Only the last group of an address can be of version 4.
def is_side(parts: list[bytes], ends: bool) -> bool:
    return all(is_group(parts[i]) or ends and i == len(parts) - 1 and is_four(parts[i]) for i in range(len(parts)))

def side_first(parts: list[bytes], n: int) -> bytes:
    decreases n
    if n <= 0: return ""
    p = parts[n - 1]
    return side_first(parts, n - 1) + ([group(p) // 256, group(p) % 256] if is_group(p) else four(p))

def side_bytes(parts: list[bytes]) -> bytes:
    return side_first(parts, len(parts))

def zeros(n: int) -> bytes:
    decreases n
    if n <= 0: return ""
    return zeros(n - 1) + [0]

def six(s: bytes) -> Parsed:
    at = gap(s, len(s))
    if at < 0:
        parts = strings.split(s, ':')
        if is_side(parts, True) and len(side_bytes(parts)) == 16: return Address(side_bytes(parts))
        return Wrong
    left = side(s[:at])
    right = side(s[at + 2:])
    if not is_side(left, False) or not is_side(right, True): return Wrong
    known = len(side_bytes(left)) + len(side_bytes(right))
    if known > 14: return Wrong
    return Address(side_bytes(left) + zeros(16 - known) + side_bytes(right))

spec parse(s: bytes) -> Parsed:
    return Address(four(s)) if is_four(s) else six(s)

# Version 6 is written after RFC 5952: small letters, no zeros in front, and
# "::" for the longest run of two or more groups of zeros, the first of equals.

def hex_text(n: int) -> bytes:
    decreases n
    last = '0' + n % 16 if n % 16 < 10 else 'a' + n % 16 - 10
    if n < 16: return [last]
    return hex_text(n // 16) + [last]

def group_at(a: bytes, i: int) -> int:
    return a[2 * i] * 256 + a[2 * i + 1]

# How many of the groups from i on are zero before another one comes.
def run(a: bytes, i: int) -> n: int:
    decreases 8 - i
    check 0 <= n and (i > 8 or i + n <= 8)
    if i >= 8 or group_at(a, i) != 0: return 0
    return 1 + run(a, i + 1)

# Where the longest run that begins at one of the first n groups does.
def longest(a: bytes, n: int) -> at: int:
    decreases n
    check at == 0 or 0 <= at < n
    if n <= 1: return 0
    before = longest(a, n - 1)
    return n - 1 if run(a, n - 1) > run(a, before) else before

# The groups from i up to to, with colons between them.
def groups_text(a: bytes, i: int, to: int) -> bytes:
    decreases to - i
    if i >= to: return ""
    if i == to - 1: return hex_text(group_at(a, i))
    return hex_text(group_at(a, i)) + ":" + groups_text(a, i + 1, to)

def four_text(a: bytes) -> bytes:
    return strconv.digits(a[0]) + "." + strconv.digits(a[1]) + "." + strconv.digits(a[2]) + "." + strconv.digits(a[3])

def six_text(a: bytes) -> bytes:
    at = longest(a, 8)
    n = run(a, at)
    if n < 2: return groups_text(a, 0, 8)
    return groups_text(a, 0, at) + "::" + groups_text(a, at + n, 8)

spec format(a: bytes) -> bytes:
    require len(a) == 4 or len(a) == 16
    return four_text(a) if len(a) == 4 else six_text(a)

law four_comes_back(a: bytes):
    require len(a) == 4 and all(0 <= b < 256 for b in a)
    check is_four(four_text(a)) and four(four_text(a)) == a

# Whether the first bits of two addresses of one version are the same, as they
# are when both belong to the network that is written net/length.
def bit(a: bytes, i: int) -> int:
    return a[i // 8] // bits.two(7 - i % 8) % 2

spec within(a: bytes, net: bytes, length: int) -> bool:
    require 0 <= length <= 8 * len(net)
    return len(a) == len(net) and all(bit(a, i) == bit(net, i) for i in range(length))
