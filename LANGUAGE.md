# The attest language

A package is one directory. Its `.spec` files say what must be true and are what a person reads. Its `.impl` files hold the code that runs and the hints its proof needs. A directory inside a package is a module: `use stock` makes the names of `stock/` available as `stock.NAME`. `use std.strings` does the same for a module of the standard library, and `use toml` for a package named in `attest.deps`.

The packages in `examples/` are the best models to copy. `examples/shop` shows a program of several modules.

## Specifications

The syntax is close to Python, but blocks are read by keywords, not by indentation. Comments start with `#`.

```python
const LIMIT = 1000                          # a number or a text

type Account(id: int, balance: int)         # a record
type Outcome = Refused | Done(total: int)   # a choice; each case may have fields
type Entry[K, V](key: K, value: V)          # a type for any K and V
type Table[K, V] = list[Entry[K, V]]        # another name for a type

def total(book: list[Account]) -> int:
    return sum(a.balance for a in book)

def rich(book: list[Account], least: int) -> list[Account]:
    return [a for a in book if a.balance >= least]

def power(n: int) -> r: int:
    decreases n                             # needed when it calls itself
    check r >= 1                            # optional: true of every result
    if n <= 0: return 1
    return 2 * power(n - 1)

spec sum_all(xs: list[int]) -> int:         # computes the answer
    require len(xs) < LIMIT and all(0 <= x <= LIMIT for x in xs)
    return sum(x for x in xs)

spec largest(xs: list[int]) -> m: int:      # judges an answer
    require len(xs) > 0
    check all(x <= m for x in xs) and m in xs

law joining_adds(a: list[Account], b: list[Account]):   # true for all inputs
    both = a + b
    check total(both) == total(a) + total(b)
```

- Types are `int` without bounds, `float`, `bool`, `list[T]`, `bytes` (a list of integers) and declared types. A type may contain itself.
- A body is a series of `name = value`, `if condition: ...` and `match value:` with a `case` for each constructor, where a last `case _` stands for all that are left. Every path ends in `return`. Loops are written as `sum`, `all`, `any` or a list with `for`, each with an optional `if`, over a list or `range(a, b)`. Anything else is recursion. A def that calls itself in such a loop, as one that adds up a tree does, has `decreases size(x)`.
- Expressions: `+ - * // %`, the operations on bits `& | ^ << >>`, comparisons that may be chained, `and or not`, `x in xs`, `a if c else b`, `x is Done`, `r.field`, `r.with(field = v)`, `xs[i]`, `xs[a:b]`, `xs + ys`, `[a, b]`, `len(xs)`, `set(xs, i, v)`, `"text"` and `'c'`.
- Numbers may be written as `0xff`, and a byte in a text as `\xff`. As in Python, `&`, `^` and `|` bind less than a shift, a shift less than `+`, and all of them more than a comparison. They are defined for every integer, one below zero having ones without end at its left.
- `decreases` gives one or more numbers, compared in order, that get smaller with each recursive call and are not negative. `size(x)` is larger than `size` of any part of `x`.
- A `def` has no `require`: it gives a value for every input, even one it is not meant for. A `check` can then say `not (sensible input) or (...)`.
- A list read outside its range has no defined value, so no proof can rest on it. The bounds of a slice stop at the ends of the list.
- A `spec` that computes its answer can be used by its name in laws and other specs. One that judges cannot, because it has no single value.
- A `spec` that computes may have a `check` ahead of its body, as `check len(d) == 32` of a digest. It is proved from the spec itself and known wherever the spec is used.

A law can be for a def: `law twice_grows(n: int) for twice:` has the parameters of `twice` and says something of `twice(n)`. Proofs then use it wherever they meet a call of `twice`. Outside of its module such a def is known by these laws only and is not unfolded, which keeps proofs short. If the def is for any type, as `max[T: cmp.Ordered]` is, the law has the same type parameters.

### Any type that keeps some laws

```python
use std.cmp
use std.slices

type Version(major: int, minor: int)

def Version.before(self, b: Version) -> bool:       # a method: v.before(w)
    return self.major < b.major or self.major == b.major and self.minor < b.minor

spec newest(versions: list[Version]) -> Version:
    require len(versions) > 0
    return slices.max(versions)
```

`slices.max` takes a list of any type `T` that keeps the laws of `cmp.Ordered`. An `interface` in a spec states such laws:

```python
interface Ordered:
    spec before(self, b: Self) -> bool
    law one_way(self, b: Self):
        check not (self.before(b) and b.before(self))
```

A type keeps them if it has the defs of the interface, and its struct says `implements cmp.Ordered` and has the proofs. A `spec` in an interface asks for a def and for a `fn` that computes it. Numbers, `bool` and `bytes` implement `cmp.Ordered` already.

`private` before a `def`, `type`, `const`, `fn`, `struct`, `enum` or `interface` keeps the name within its module, in both kinds of file.

Every `spec` needs a `fn` that `implements` it. Every `law` needs a `proof fn` with the same parameters that `implements` it.

## Implementations

```rust
struct Account { id: i64, balance: i64 }           # declares the spec type again, to be stored
enum Outcome { Refused, Done(total: i64) }

fn sum_all(xs: [i64]) -> i64
    implements sum_all
{
    let mut n = 0
    for i in range(len(xs))
        invariant n == sum(x for x in xs[:i]) and 0 <= n <= LIMIT * i
    {
        n += xs[i]
    }
    return n
}

fn largest(xs: [i64]) -> i64
    implements largest
{
    let mut m = xs[0]
    for i in range(1, len(xs))
        invariant all(x <= m for x in xs[:i]) and m in xs
    {
        if xs[i] > m {
            m = xs[i]
        }
    }
    return m
}

proof fn joining_adds(a: list[Account], b: list[Account])
    implements joining_adds
{
}
```

- Types are `i64`, `u64`, `u32`, `u16`, `u8`, `float`, `bool`, `[T]` (a growing sequence), `bytes` (the same as `[u8]`), `view [T]` and declared types. A type contains itself only through a sequence.
- Arithmetic is done in `i64`, or in `u64` if one of its two numbers has that type or is written out and too large for an `i64`. It must be proved to stay within that type, dividends to be at least 0 and divisors above 0. A number becomes one of another type where it is proved to fit.
- Arithmetic modulo 2^64 is written `(EXPRESSION) % 0x10000000000000000`, or with a `const` of that value. The sums, differences, products and `<<` inside may then have any size, and all numbers in it are of type `u64`. The upper half of a product of two of them is `a * b >> 64`. Each takes one instruction, as does turning, `x >> n | (x << 64 - n) % 0x10000000000000000`.
- `fn name(...) implements SPEC` takes its contract from the spec and cannot add a `requires`. A spec that returns a new version of its input can be implemented by a function that returns nothing and has one `mut` parameter.
- If a module has a function for any type `T` and another that implements the same spec for one type, as `fn sort_ints(mut xs: [i64]) implements sort` next to `fn sort[T: cmp.Ordered](mut xs: [T]) implements sort`, a call of `sort` with that type runs the second. Both do what the spec says, so only the speed differs.
- Statements: `let`, `let mut`, assignment (also `+=` and `-=`), `if`/`else`, `while` with `invariant` and `decreases`, `for i in range(a, b)`, `break`, `match` (its last arm may be `_`), `return` and calls. A line ends a statement.
- A shift is by 0 to 62 bits, or to 63 for a `u64`. `a << n` is `a * 2**n` and has to fit in its type, and `a >> n` is `a // 2**n`, so `a` is at least 0. The laws of `std/math/bits` relate the operations on bits to arithmetic; proofs know those about the size of a result on their own.
- `==` compares values of any type, sequences by their elements.
- A list of numbers written out, as in `let keys: view [u32] = [0x428a2f98, 0x71374491]`, is part of the program, and a view of it takes no time to make.
- Sequences have `push`, `append`, `pop`, `clear` and `reserve`, and `xs.swap(i, j)`, which exchanges two elements of any type. Any place has `clone()`, and `replace(x)`, which gives the old value and leaves `x`. `v.own()` copies a view into a sequence.
- A `def`, `all`, `any`, `sum`, `in`, `a if c else b` and lists with `for` belong to contracts and proofs. Code that runs uses loops, `parallel` and a `fn` that says `ensures result == NAME(...)` for a def it needs.

### Floats

A `float` has 64 bits and is the same type in both kinds of file. Literals have a point, as in `1.5` and `2.5e-3`. `/` divides floats only, and `//` and `%` integers only. `float(n)` makes a float of an integer, and `float.trunc(x)` an integer of a float. The other functions are `float.sqrt`, `abs`, `floor`, `ceil`, `fma`, `is_nan`, `bits` and `of_bits`.

- A proof knows that an operation gives one result, and nothing about which one. Code therefore has to take the steps of its spec in the same order: `a + b` and `b + a` are not known to be equal. A `sum` of floats adds from the left, starting at `0.0`.
- `==` compares bits, so a NaN equals itself, and `0.0` and `-0.0` differ. `<` and `<=` are false for a NaN.

### Calls in parallel

```rust
let rows = [parallel row_of(data, cells, i) for i in range(n)]
```

This gives the results of `n` calls in order, made on all processors. `row_of` is a function that only reads its arguments and gives a value without views. Each argument is `i` itself or the same for every call. The proof is that of a single call: its `requires` must hold for every `i`, and its `ensures` is known of every element. Starting the threads takes about 0.1 ms, so the calls together should take longer than that. Calls in parallel within one of them run one after the other.

### Ownership and views

A value that holds a sequence has one owner and is freed when its owner goes out of scope. There is no garbage collector and nothing to free by hand.

A parameter is lent for reading unless it says otherwise. The caller writes `mut` too, so that a reader sees what a call can change.

| Parameter | Call | What it means |
| --- | --- | --- |
| `xs: [i64]` | `f(xs)` | reads, and also takes a view |
| `mut xs: [i64]` | `f(mut xs)` | changes the caller's value |
| `take xs: [i64]` | `f(xs)` | becomes the owner |

```rust
struct Words { parts: [view bytes] }

fn shorter(a: bytes, b: bytes) -> view bytes from a, b
    ensures len(result) <= len(a) and len(result) <= len(b)
{
    if len(a) < len(b) {
        return a
    }
    return b
}
```

- `xs[a:b]` is a view and copies nothing. Views can be stored and returned. Using one after what it points into has changed or is gone is an error when compiling.
- `from a, b` says which parameters a returned view may point into. It is needed only when there is more than one candidate.
- A part cannot be moved out of its owner; use `replace`, `pop` or `clone`. `match take x { ... }` moves the fields out.
- A call that changes an argument stands alone, as in `let x = next(mut state)`.

### Methods, hidden fields and interfaces

```rust
struct Counter {
    private n: i64
    always self.n >= 0
    model self.n

    fn new() -> Counter
        ensures model(result) == 0
    {
        return Counter(0)
    }

    fn up(mut self)
        requires model(self) < 100
        ensures model(self) == model(old(self)) + 1
    {
        self.n += 1
    }
}

interface Ordered {
    def before(self, b: Self) -> bool
    law total(self, b: Self):
        check self.before(b) or b.before(self)
    fn le(self, b: Self) -> bool
        ensures result == self.before(b)
}

struct Number implements Ordered {
    n: i64
    def before(self, b: Number) -> bool: return self.n <= b.n
    proof fn total(self, b: Number) { }
    fn le(self, b: Number) -> bool { return self.n <= b.n }
}

fn smaller_first[T: Ordered](a: T, b: T) -> bool
    ensures not result or a.before(b)
{
    return a.le(b)
}
```

- `private` fields can be used only by the methods of the struct.
- `always` states what is true of every value outside its methods. It is proved for each method that makes or changes a value and may be used everywhere.
- `model` is what a value stands for in contracts. Callers reason about `model(x)` and never about the fields.
- An interface has functions, their contracts and laws. Generic code is proved once, for every type that keeps the laws. There is no inheritance. Declare an interface in the spec if specs speak of it, and in an `.impl` file otherwise.
- A function without `self` is called on the type, as in `Counter.new()`, or `T.start()` for a type parameter.
- A type that implements an `owned interface` may hold sequences, so a value of type `T` moves and is not copied.

## Proofs

A caller knows only what `requires` and `ensures` say, not the body. After a loop, only its invariants and the negated condition are known about variables that it changed.

- `assert FACT` proves a step and makes it known afterwards. There is no `implies`: write `not A or B`.
- What has no variables in it is computed: `assert 14 ^ 13 == 3`, `assert sha256.sha256("abc")[0] == 0xba` and `assert all(table()[i] == entry(i) for i in range(256))` need no steps, and neither does `f(xs)` where `xs == [1, 2, 3]` is known. A proof never needs a lemma for one number.
- A def that calls itself is otherwise unfolded a few times only. `assert total(xs[:i + 1]) == total(xs[:i]) + xs[i]` names the step that a proof needs.
- `assert all(P(k) for k in range(n)) { ... }` proves the claim for any one `k` with the steps in the block. The whole claim is known afterwards.
- `proof fn name(...) requires ... ensures ... decreases ... { ... }` is a lemma, and `proof name(...)` uses it. It may call itself on a smaller case, which is induction.
- `ghost let x = ...` names a value for proofs. Within a `proof fn`, `let x = ...` does the same. `ghost let mut x: list[int] = []` with `ghost x = x + [1]` follows a loop. `def` in an `.impl` file declares a function for proofs.
- A parameter marked `ghost`, as in `ghost disk: list[int]`, exists only in contracts and proofs.
- `old(p)` is the value a parameter came in with, and `result` is the returned value.

`check` prints `the specs are not approved` until a person has run `attest approve`. That is no error, and an agent should not approve its own specs. Whoever hands out the work can keep the approval where the agent cannot write and pass it with `check --approved FILE`.

When a claim fails:

1. If there is a counterexample, the code is wrong. Fix it. Claims that wait for it are only counted, and so are those of a function after four have failed.
2. Otherwise read the goal and the facts of `check --json`. A missing fact about a loop variable is a missing invariant.
3. Work on one function with `check --only FUNCTION`, and add `--quick` to give up early on claims that are hard to prove. Add an `assert` for each step you would write on paper, and see which fails first.
4. If a step needs induction, write a `proof fn`. A lemma also helps where many facts are known, because its proof sees only what it `requires`.
5. Split a function that has many branches, best along the functions of its spec. Each path is proved apart, so paths multiply.

A loop that goes through a sequence is easiest to follow with an invariant that joins what is done and what is left, as `read_amounts` in `examples/shop/shop.impl` has.

## Packages

`attest.deps` lists the packages from elsewhere that a package uses:

```
toml = github.com/owner/attest-toml 1.2.0 sha256:4f0c...   # from git tag v1.2.0
shapes = ../shapes                                         # on this machine
```

`attest add DIR github.com/owner/attest-toml` writes the first line with the newest version, and `@1.2.0` after the source chooses one. `--as NAME` chooses the name. `use toml` then gives the names of the package's main directory as `toml.NAME`, and `use toml.dates` those of its directory `dates/`.

- Versions with the same first number promise to be compatible, and below 1.0.0 those with the same second number. When several packages need versions of one package that are compatible, all get the newest of these. Versions that are not compatible exist side by side, with types of their own.
- To publish a version, push a tag such as `v1.2.0`. A package that others fetch cannot need a `../` path.
- A package cannot use `std.syscall`, so one that has to do with the outside, such as a database client, describes the conversation: from its state and the bytes that came, it computes the next state and the bytes to send. The program that uses it does the sending through `std.os`.

## Functions as programs

`attest build DIR FUNCTION` makes an executable of a function that implements a spec. An `i64` parameter is read from an argument, a byte parameter from the file its argument names (`-` is standard input), and a last `[i64]` parameter from all remaining arguments. The result is printed.

`attest run DIR FUNCTION ARGUMENTS` builds and runs it in one step, and `attest perf` with the same arguments shows which lines take the time. Time spent in the runtime, such as copying or growing a sequence, counts for the line that caused it. An input that keeps the program busy for 50 ms or more gives the clearest picture.

A `require` is checked when the program starts, so it may use only comparisons of numbers and lengths.

## Programs that use the system

A function of the kind above only computes. A program that reads and writes files, talks over the network or needs the time is declared in a spec, as a function of its state and of what happened last:

```python
use std.os

type State = Fresh | Showing | Ending(code: int)

def start() -> State:
    return Fresh

def step(s: State, e: os.Event) -> os.Next[State]:
    match s:
        case Fresh: return os.Next(Showing, os.Read("notes.txt"))
        case Showing:
            match e:
                case Got(data): return os.Next(Ending(0), os.Print(data))
                case _: return os.Next(Ending(1), os.Warn("cannot read notes.txt\n"))
        case Ending(code): return os.Next(s, os.Done(code))

program notes = os.Program(start, step)
```

`step` gives the next state and one thing to ask of the system. The first event is `Begin` with the arguments, and each later event tells how the last request turned out. `std/os/os.spec` lists all requests and events. Those for the network, the clock and random bytes are in `std.net`, `std.time` and `std.crypto.rand`, as in `os.Net(net.Connect("example.com", 80))`. The implementation is a struct that `implements notes` and has `start` and `step`; its `model` is the state. `examples/tasks` shows one.

Laws can speak of `step`, and of `notes_after(events)`, the state after any events. That is how `examples/tasks` states that no answer of the system makes it lose a task.

`attest run DIR notes ARGUMENTS` passes the arguments on. The program ends with the code in `Done`.

## Services

A line in a spec makes a service of three functions of that spec:

```python
use std.net.http

service online = http.Server(open_shop, look, act)
```

`open_shop()` is the state at the start. `look(state, request)` answers a `GET` or `HEAD` and changes nothing. `act(state, request)` answers any other request and gives an `http.Step` with the new state. The implementation is a struct that `implements online` and has `start`, `look` and `act`; its `model` is the state. `examples/shop/online.spec` and `online.impl` show one.

The server in `std.net.http` adds each request that may change something to the log, and syncs the log before it sends the answer. When it starts, it runs the requests in the log again and drops an incomplete one at the end. Both are proved, on the contracts of `std/syscall`.
