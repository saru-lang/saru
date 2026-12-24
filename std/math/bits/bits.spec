# Whole numbers as rows of bits. The last bit of n is n % 2 and the others are
# those of n // 2, so a number below zero begins with ones without end.
#
# These say what the operators mean: a & b is both(a, b), a | b is either(a, b),
# a ^ b is differ(a, b), a << n is a * two(n) and a >> n is a // two(n).

# 1 with n zeros after it.
def two(n: int) -> r: int:
    decreases n
    check r >= 1
    if n <= 0: return 1
    return 2 * two(n - 1)

# The bits that a and b both have.
def both(a: int, b: int) -> int:
    decreases (a if a >= 0 else -a)
    if a == 0: return 0
    if a == -1: return b
    return 2 * both(a // 2, b // 2) + (1 if a % 2 == 1 and b % 2 == 1 else 0)

# The bits that a or b has.
def either(a: int, b: int) -> int:
    decreases (a if a >= 0 else -a)
    if a == 0: return b
    if a == -1: return -1
    return 2 * either(a // 2, b // 2) + (1 if a % 2 == 1 or b % 2 == 1 else 0)

# The bits that only one of a and b has.
def differ(a: int, b: int) -> int:
    decreases (a if a >= 0 else -a)
    if a == 0: return b
    if a == -1: return -1 - b
    return 2 * differ(a // 2, b // 2) + (1 if a % 2 != b % 2 else 0)

# Proofs know the laws that are "for" an operation wherever they meet it.

law two_fits(n: int) for two:
    check n > 8 or two(n) <= 0x100
    check n > 16 or two(n) <= 0x10000
    check n > 32 or two(n) <= 0x100000000
    check n > 62 or two(n) <= 0x4000000000000000

law both_fits(a: int, b: int) for both:
    check a < 0 or 0 <= both(a, b) <= a
    check b < 0 or 0 <= both(a, b) <= b

law either_fits(a: int, b: int) for either:
    check not (0 <= a and 0 <= b) or a <= either(a, b) and b <= either(a, b) and either(a, b) <= a + b
    check not (0 <= a < 0x100 and 0 <= b < 0x100) or either(a, b) < 0x100
    check not (0 <= a < 0x10000 and 0 <= b < 0x10000) or either(a, b) < 0x10000
    check not (0 <= a < 0x100000000 and 0 <= b < 0x100000000) or either(a, b) < 0x100000000
    check not (0 <= a < 0x10000000000000000 and 0 <= b < 0x10000000000000000) or either(a, b) < 0x10000000000000000

law differ_fits(a: int, b: int) for differ:
    check not (0 <= a and 0 <= b) or 0 <= differ(a, b) <= a + b
    check not (0 <= a < 0x100 and 0 <= b < 0x100) or differ(a, b) < 0x100
    check not (0 <= a < 0x10000 and 0 <= b < 0x10000) or differ(a, b) < 0x10000
    check not (0 <= a < 0x100000000 and 0 <= b < 0x100000000) or differ(a, b) < 0x100000000
    check not (0 <= a < 0x10000000000000000 and 0 <= b < 0x10000000000000000) or differ(a, b) < 0x10000000000000000

# The others are used by name, as in proof bits.differ_twice(a, b).

law two_adds(m: int, n: int):
    require m >= 0 and n >= 0
    check two(m + n) == two(m) * two(n)

law two_grows(m: int, n: int):
    require m <= n
    check two(m) <= two(n)

law both_low(a: int, n: int):
    require n >= 0
    check both(a, two(n) - 1) == a % two(n)

law both_turned(a: int, b: int):
    check both(a, b) == both(b, a)

law either_turned(a: int, b: int):
    check either(a, b) == either(b, a)

law differ_turned(a: int, b: int):
    check differ(a, b) == differ(b, a)

law differ_twice(a: int, b: int):
    check differ(differ(a, b), b) == a

law sum_of_bits(a: int, b: int):
    check a + b == either(a, b) + both(a, b)
    check either(a, b) == differ(a, b) + both(a, b)

# Numbers whose bits lie apart are joined by adding them.
law either_apart(a: int, b: int, n: int):
    require n >= 0 and 0 <= b < two(n)
    check either(a * two(n), b) == a * two(n) + b

# Looking at the 64 bits of a word

# The bits needed to write n: none for 0, 3 for 5.
def length(n: int) -> r: int:
    decreases n
    check r >= 0
    if n <= 0: return 0
    return length(n // 2) + 1

spec len64(x: int) -> int:
    require 0 <= x < 0x10000000000000000
    return length(x)

law len64_bounds(x: int) for len64:
    require 0 <= x < 0x10000000000000000
    check 0 <= len64(x) <= 64 and x < two(len64(x)) and (x == 0 or two(len64(x) - 1) <= x)

spec leading_zeros64(x: int) -> int:
    require 0 <= x < 0x10000000000000000
    return 64 - length(x)

# How often 2 divides x, or 64 for 0.
def zeros_after(x: int, n: int) -> r: int:
    decreases n
    check n < 0 or 0 <= r <= n
    if n <= 0 or x % 2 == 1: return 0
    return zeros_after(x // 2, n - 1) + 1

spec trailing_zeros64(x: int) -> n: int:
    require 0 <= x < 0x10000000000000000
    check 0 <= n <= 64
    return zeros_after(x, 64)

# How many of the last n bits are one.
def ones(x: int, n: int) -> r: int:
    decreases n
    check n < 0 or 0 <= r <= n
    if n <= 0: return 0
    return ones(x // 2, n - 1) + x % 2

spec ones_count64(x: int) -> n: int:
    require 0 <= x < 0x10000000000000000
    check 0 <= n <= 64
    return ones(x, 64)

# The last n bits in the opposite order.
def reversed(x: int, n: int) -> r: int:
    decreases n
    check 0 <= r < two(n)
    if n <= 0: return 0
    return x % 2 * two(n - 1) + reversed(x // 2, n - 1)

spec reverse64(x: int) -> y: int:
    require 0 <= x < 0x10000000000000000
    check 0 <= y < 0x10000000000000000
    return reversed(x, 64)
