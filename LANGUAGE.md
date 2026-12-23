# The attest language

A package is one directory. Its `.spec` files say what must be true and are what a person reads. Its `.impl` files hold the code that runs and the hints its proof needs. All files of a package, and the modules it uses, share one namespace.

The complete packages in `examples/` are the best models to copy. `examples/ledger` shows the usual shape of a program.

## Specifications

Blocks are read by keywords, not by indentation. Comments start with `#`.

```python
use std.text                                # a module of the standard library
const LIMIT = 1000

type Account(id: int, balance: int)         # a record
type Outcome = Refused | Done(total: int)   # a choice; each case may have fields

def total(xs: list[int], n: int) -> r: int: # a function used by specs
    decreases n                             # needed when it calls itself
    check n > 0 or r == 0                   # optional: true of every result
    if n <= 0: return 0
    return total(xs, n - 1) + xs[n - 1]

spec sum(xs: list[int]) -> int:             # computes the answer
    require len(xs) < LIMIT                 # what callers must respect
    return total(xs, len(xs))

spec largest(xs: list[int]) -> m: int:      # judges an answer
    require len(xs) > 0
    check all(x <= m for x in xs)
    check any(x == m for x in xs)

law order_is_free(a: int, b: int):          # true for all inputs
    check a + b == b + a
```

- Types are `int` without bounds, `bool`, `list[T]`, `bytes` (a list of integers) and declared types. A type may contain itself.
- A body is a series of `name = value`, `if condition: ...` and `match value:` with a `case` for each constructor. Every path ends in `return`. There are no loops; use recursion.
- Expressions: `+ - * // %`, comparisons that may be chained, `and or not`, `a if c else b`, `x is Done`, `r.field`, `xs[i]`, `xs[a:b]`, `xs + ys`, `[a, b]`, `len(xs)`, `set(xs, i, v)`, `"text"`, `'c'`, and `all(...)` and `any(...)` over `range(a, b)` or a list.
- `decreases` gives one or more numbers, compared in order, that get smaller with each recursive call and are not negative. `size(x)` is larger than `size` of any part of `x`.
- A list read outside its range has no defined value, so no proof can rest on it. Guard the read.

- A `def` has no `require`: it gives a value for every input, even one it is not meant for. A `check` can then say `not (sensible input) or (...)`.
- A `spec` that computes its answer can be used by its name in laws and other specs, and may have `decreases`. A `spec` with `check` cannot, because it has no single value.
- `xs[i:]` and `xs[:i]` work, and bounds outside the list stop at its ends.

Every `spec` needs a `fn` that `implements` it. Every `law` needs a `proof fn` with the same parameters that `implements` it.

## Implementations

```rust
use std.text;

struct Account { id: i64, balance: i64 }           # same fields as the spec type
enum Outcome { Refused, Done(total: i64) }

fn sum_all(xs: &[i64]) -> i64
    requires all(0 <= x <= 1000 for x in xs) and len(xs) < 1000
    ensures result == total(xs, len(xs))
{
    let mut sum: i64 = 0;
    for i in range(len(xs))
        invariant sum == total(xs, i)
        invariant 0 <= sum <= 1000 * i
    {
        sum = sum + xs[i];
    }
    return sum;
}
```

- Types are `i64`, `u8`, `bool`, `Vec<T>` and declared types. A type contains itself only through a `Vec`.
- `fn name(...) implements SPEC` takes its contract from the spec and cannot add a `requires`. A spec that returns a new version of its input can be implemented by a function that returns nothing and has one `&mut` parameter.
- Statements: `let`, assignment, `if`/`else if`/`else`, `while` with `invariant` and `decreases`, `for i in range(a, b)`, `match`, `return` and calls. There is no `break`; use `return` or a condition.
- Built in: `len(v)`, `push(&mut v, x)`, `pop(&mut v)`, `replace(&mut place, x)`, `clone(&place)`.
- An `i64` may be stored as a `u8` where it is proved to be from 0 to 255.
- Running code compares only numbers and bools. For bytes, use `equal` from `std.text`.
- Arithmetic must be proved to stay within `i64`, dividends to be at least 0 and divisors above 0.

### Ownership

A value that holds a `Vec` has one owner. Assigning, returning or passing it by value moves it, and it is freed when its owner goes out of scope. There is no garbage collector and nothing to free by hand.

- `&place` lends for reading and `&mut place` for changing, only as an argument of a call. References cannot be stored or returned, so there are no lifetimes. Write `&[T]` for a parameter that reads a `Vec`.
- A call that changes an argument stands alone: `let x: i64 = pop(&mut v);`.
- `match place { ... }` looks inside without moving. `match take x { ... }` and `match call(...) { ... }` move the fields out, so an arm may keep them.

## Proofs

A caller knows only what `requires` and `ensures` say, not the body. After a loop, only its invariants and the negated condition are known about variables that it changed.

- `assert FACT;` proves a step and makes it known afterwards.
- `assert all(P(k) for k in range(n)) { ... }` proves the claim for any one `k` with the steps in the block. The whole claim is known afterwards.
- `proof fn name(...) requires ... ensures ... decreases ... { ... }` is a lemma. `proof name(...);` uses it. It may call itself on a smaller case, which is induction.
- `ghost let x = ...;` names a value for proofs. `def` in an `.impl` file declares a function for proofs.
- `old(p)` is the value a parameter came in with, and `result` is the returned value.

`check` prints `the specs are not approved` until a person has run `attest approve`. That is no error, and an agent should not approve its own specs.

When a claim fails:

1. If there is a counterexample, the code is wrong. Fix it. Claims that wait for it are only counted.
2. Otherwise read the goal and the facts of `check --json`. A missing fact about a loop variable is a missing invariant.
3. Add an `assert` for each step you would write on paper, and see which fails first.
4. If a step needs induction, write a `proof fn`.
5. Split a function that has many branches, best along the functions of its spec. Each path is proved apart, so paths multiply.

## Programs

`attest build DIR FUNCTION` makes an executable of a function that implements a spec. An `i64` parameter is read from an argument, a byte parameter from the file its argument names (`-` is standard input), and a last `[i64]` parameter from all remaining arguments. The result is printed.

A `require` is checked when the program starts, so it may use only comparisons of numbers and lengths.
