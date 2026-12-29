# Numbers

## Stored sizes

```python spec.sa
fn mix(a: int, b: int) -> int:
    require 0 <= a < 0x10000000000000000 and 0 <= b < 0x10000000000000000
    return (a * 31 + (b ^ a >> 7)) % 0x10000000000000000

fn checksum(data: bytes) -> int:
    ensure 0 <= result < 256
```

```python mix.sa
impl mix(a: u64, b: u64) -> u64:
    return (a * 31 + (b ^ a >> 7)) % 0x10000000000000000

impl checksum(data: bytes) -> int:
    mut sum: u8 = 0
    for c in data:
        sum = (sum + c) % 256
    return sum
```

- Code can store numbers as `u64`, `u32`, `u16` and `u8`, which are never negative, and `bytes` is a list of `u8`. A number becomes one of another type where it is proved to fit. `spec.sa` cannot use these types: it says the range with `require`, or an `invariant`.
- Arithmetic is done in `u64` if one of its two numbers has that type or is written out and too large for an `int`.
- Arithmetic modulo 2^64 is written `(EXPRESSION) % 0x10000000000000000`, or with a `const` of that value. The sums, differences, products and `<<` inside may then have any size, and all numbers in it are of type `u64`. A number that may be negative goes into such an expression as `bits.wrap64(n)`. The upper half of a product is `a * b >> 64`, and turning is `x >> n | (x << 64 - n) % 0x10000000000000000`. Each takes one instruction.
- A shift in code is by 0 to 62 bits, or to 63 for a `u64`. `a << n` doubles `a` `n` times and has to fit, and `a >> n` halves it `n` times and rounds down, for an `a` of at least 0. There is no sign for a power: that of 2 is `1 << n`. The laws of `std::math::bits` relate the operations on bits to arithmetic.
- Whole numbers of any size are `big.Int` of `std::math::big`.

## Floats

```python spec.sa
fn average(xs: List[f64]) -> f64:
    require len(xs) > 0
    return sum(x for x in xs) / f64(len(xs))
```

```python average.sa
impl average(xs: List[f64]) -> f64:
    mut total = 0.0
    for i, x in xs:
        invariant total == sum(y for y in xs[:i])
        total += x
    return total / f64(len(xs))
```

- An `f64` has a point in its literals, as `1.5` and `2.5e-3`. `/` divides floats only, and `//` and `%` integers only. `f64(n)` makes a float of an integer, and `f64.trunc(x)` an integer of a float. The others are `f64.sqrt`, `f64.abs`, `f64.floor`, `f64.ceil`, `f64.fma`, `f64.isNan`, `f64.bits` and `f64.ofBits`, and `std::math` has the rest.
- A proof knows that an operation such as `+` gives one result, and nothing about which one. Code therefore has to take the steps of its promise in the same order: `a + b` and `b + a` are not known to be equal. A `sum` of floats adds from the left, starting at `0.0`.
- Of values that are written, as in `f64.trunc(-2.5) == -2`, a proof knows how they compare and what `f64(n)` and `f64.trunc(x)` give. For others there are laws that a proof calls: `f64.orderIsKept(a, b)` for `a <= b`, `f64.smallAreApart(a, b)` for `a < b` and `f64.intComesBack(n)` for numbers from -2^53 to 2^53, `f64.truncIsWithin(x, 1.0, 12.0)` for the integer of a float between two others, and `f64.wholeIsRounded(n)` and `f64.wholePartIsLeft(x)` for the exact value.
- `==` compares bits, so a NaN equals itself, and `0.0` and `-0.0` differ. `<` and `<=` are false for a NaN.
- What a float is worth can be promised exactly in integers: `math.steps(x)` is its size as a whole number of steps of `math.smallest`.
