# Arithmetic with whole numbers of any size modulo an odd number, on which RSA
# and the elliptic curves rest.

use std.math.bits

# The number that the first n bytes give, the largest place first.
def number_first(s: bytes, n: int) -> int:
    decreases n
    if n <= 0: return 0
    return 256 * number_first(s, n - 1) + s[n - 1]

def number(s: bytes) -> int: return number_first(s, len(s))

# x multiplied n times, modulo m.
def power(x: int, n: int, m: int) -> int:
    decreases n
    if n <= 0: return 1 % m
    return power(x, n - 1, m) * x % m

# Euclid's way to the greatest number that divides both a and b. At each step
# a is s times a number x, and b is t times x, up to multiples of m. If the
# greatest is 1, the last s is what x has to be multiplied by to give 1.
def chase(a: int, b: int, s: int, t: int) -> int:
    decreases b
    if b <= 0: return s if a == 1 else 0
    return chase(b, a % b, t, s - a // b * t)

# The number i with x * i % m == 1, or 0 if there is none.
def inverse(x: int, m: int) -> int: return chase(m, x % m, 0, 1) % m

law inverse_undoes(x: int, m: int):
    require m > 1
    check 0 <= inverse(x, m) < m
    check inverse(x, m) == 0 or x * inverse(x, m) % m == 1
