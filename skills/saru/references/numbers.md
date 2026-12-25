# Numbers and parallel calls

## Stored sizes

- Code can also store numbers as `u64`, `u32`, `u16` and `u8`, which are never negative. `Bytes` is `List[u8]`. Arithmetic is done in `u64` if one of its two numbers has that type or is written out and too large for an `int`. A number becomes one of another type where it is proved to fit. These types say how a value is stored, so `spec.sa` cannot use them.
- Arithmetic modulo 2^64 is written `(EXPRESSION) % 0x10000000000000000`, or with a `const` of that value. The sums, differences, products and `<<` inside may then have any size, and all numbers in it are of type `u64`. The upper half of a product of two of them is `a * b >> 64`. Each takes one instruction, as does turning, `x >> n | (x << 64 - n) % 0x10000000000000000`.
- A shift in code is by 0 to 62 bits, or to 63 for a `u64`, and one in `spec.sa` or a proof by any number of bits. `a << n` is `a * 2**n` and has to fit in its type, and `a >> n` is `a // 2**n`, so `a` is at least 0. The laws of `std/math/bits` relate the operations on bits to arithmetic; proofs know those about the size of a result on their own.
- A list of numbers written out, as in `keys: view List[u32] = [0x428a2f98, 0x71374491]`, is part of the program, and a view of it takes no time to make.

## Floats

A `float` has 64 bits. Literals have a point, as in `1.5` and `2.5e-3`. `/` divides floats only, and `//` and `%` integers only. `float(n)` makes a float of an integer, and `float.trunc(x)` an integer of a float. The other functions are `float.sqrt`, `abs`, `floor`, `ceil`, `fma`, `isNan`, `bits` and `ofBits`. The bits of a float are a number from 0 to 2^64 - 1.

- A proof knows that an operation that computes, such as `+` or `float.sqrt`, gives one result, and nothing about which one. Code therefore has to take the steps of its promise in the same order: `a + b` and `b + a` are not known to be equal. A `sum` of floats adds from the left, starting at `0.0`.
- `==` compares bits, so a NaN equals itself, and `0.0` and `-0.0` differ. `<` and `<=` are false for a NaN. A proof knows what `isNan`, `<` and `<=` say of the bits, and that `float.bits` and `float.ofBits` undo each other.
- What a float is worth can be promised exactly in integers: `math.steps(x)` is its size as a whole number of steps of `math.smallest`. The promises of `std.math` for rounding and `mod` are examples.

## Calls in parallel

`rows = [parallel rowOf(data, cells, i) for i in range(n)]` gives the results of `n` calls in order, made on all processors. `rowOf` is a function that only reads its arguments and gives a value without views. Each argument is `i` itself or the same for every call. The proof is that of a single call: its `require` must hold for every `i`, and its `ensure` is known of every element. Starting the threads takes about 0.1 ms, so the calls together should take longer than that. Calls in parallel within one of them run one after the other.
