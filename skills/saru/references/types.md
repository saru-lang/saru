# Types, methods, operators, interfaces, mixed values and functions as values

## Storage and methods

A type with fields or cases is stored as it is declared. An `impl` of the type is for its methods, for what is always true of its values, and for storing them in another way than the type describes. This queue is a list in its promises, in `spec.sa`:

```python
type Queue = List[int]:
    fn new() -> Queue:
        ensure result == []

    fn len(self) -> int:
        ensure result == len(self)

    fn add(mut self, x: int):
        ensure self == old(self) + [x]

    fn next(mut self) -> int:
        require len(self) > 0
        ensure result == old(self)[0] and self == old(self)[1:]
```

It is stored with the number of values that were taken already, so that taking one moves nothing:

```python
pub impl Queue:
    items: List[int]
    taken: int

    represents self.items[self.taken:]
    invariant 0 <= self.taken <= len(self.items)

    pub impl new() -> Queue:
        return Queue([], 0)

    pub impl len(self) -> int:
        return len(self.items) - self.taken

    pub impl add(mut self, x: int):
        self.items.push(x)

    pub impl next(mut self) -> int:
        self.taken += 1
        return self.items[self.taken - 1]
```

- `represents` says what the value stands for. Callers reason about that and never about the fields, which only the methods can use. Every type that holds such values, as `Option[Queue]`, `List[Queue]` or `type State = Idle | Busy(work: Queue)`, stands for one that holds what they stand for; it needs no `impl` for that, unless it also contains itself.
- `invariant` states what is true of every value outside its methods. It is proved for each method that makes or changes a value, and may be used wherever code has one. A `law` speaks of every value that can be written down, so it says in `require` what it needs of this. On a type in `spec.sa` it speaks of what the value stands for, and on an `impl` with a line `represents` of the fields.
- Without a line `represents` the `impl` has the fields of its type, which it may store in other sizes. The module can use them all, and [other modules](../SKILL.md#what-other-modules-can-use) those with `pub`. What is true in every state of a value belongs into an `invariant`, which every function of the module has to keep.
- `ghost` before a field keeps it to the proofs, as in `ghost seen: bytes`. See below.
- A method without `self` is called on the type, as in `Queue.new()`, or `T.start()` for a type parameter.
- A method that `spec.sa` does not have is an `fn` of the `impl`, for its module only.

## Fields that only proofs use

A value may stand for more than it stores. This one stands for all numbers that it was given and stores their sum. In `spec.sa`:

```python
type Total(ghost seen: List[int]):
    fn sum(self) -> int:
        return add(self.seen)

    fn push(mut self, x: int):
        require 0 <= x <= 255 and len(self.seen) < 1000
        ensure self.seen == old(self).seen + [x]
```

and in the code:

```python
impl Total:
    now: int
    ghost seen: List[int]

    represents Total(self.seen)
    invariant self.now == add(self.seen)

    impl push(mut self, x: int):
        self.now += x
        proof:
            self.seen = self.seen + [x]
            assert self.seen[:len(self.seen) - 1] == old(self).seen
```

`seen` takes no memory and no time. It has the types of promises, so `List[int]` is a list of any numbers.

- The type says `ghost` too, before each field that comes from such a one. No code has to hold what is in there, so a promise about that field alone shows nothing: a `push` that forgets the number keeps it as well. What counts is a promise about what code gives, as that of `sum`. Without the word the check fails with `ghost-field`. Store what the field says, or ask the person the promise belongs to.
- A value is made with all its fields, as in `Total(0, [])`. What is given for `seen` is an expression of a proof.
- Only a `proof:` block changes the field, and code that runs cannot read it.
- Code that runs cannot compare two such values with `==` or use one as the key of a map, because it cannot see all that they are.

## Any type that keeps some laws

```python
type Version(major: int, minor: int) implements Ordered:
    fn before(self, b: Version) -> bool:        # a method: v.before(w)
        return self.major < b.major or self.major == b.major and self.minor < b.minor

fn newest(versions: List[Version]) -> Version:
    require len(versions) > 0
    return versions.max()
```

`max` of a `List` takes one of any type `T` that keeps the laws of `Ordered`. An `interface` states such laws:

```python
interface Ordered:
    fn before(self, b: Self) -> bool

    law oneWay(self, b: Self):
        ensure not (self.before(b) and b.before(self))
```

A type keeps them if its declaration says `implements` and its `impl` has a proof of each law. `int`, `bool` and `bytes` implement `Ordered` already.

```python
impl Version:
    proof oneWay(self, b: Version):
        pass

    proof leadsOn(self, b: Version, c: Version):
        pass

    proof decides(self, b: Version):
        pass
```

`spec.sa` need not repeat what the interface promises. A method stands there only to promise more, or to have `self` where the interface has `mut self`:

```python
type Zeros(left: int) implements io.Reader:        # so many bytes that are 0
    invariant 0 <= self.left

    fn gave(self, was: Zeros, did: List[outside.Act], got: bytes) -> bool:
        return self.left == was.left - len(got) and all(c == 0 for c in got)

    fn isOver(self, did: List[outside.Act]) -> bool:
        return self.left == 0
```

An interface can also have functions with `ensure`, which only code calls, and a `ghost fn` without a body, which only promises and proofs use. The type gives it a meaning with a `fn` in `spec.sa`, as `Zeros` does for `gave` and `isOver`. The promise of `io.readAll` is made of these two, so a caller that reads a `Zeros(5)` to its end knows that 5 bytes came and that each is 0. One that says only `true` tells its callers nothing. Generic code is proved once, for every type that keeps the laws. There is no inheritance.

## Operators

```python
const most = 0x7fffffffffffffff

type Length(nanos: int) implements Ordered, Times:
    fn times(self, n: int) -> Length:
        require -most <= self.nanos * n <= most
        return Length(self.nanos * n)

    fn before(self, b: Length) -> bool:
        return self.nanos < b.nanos

type Time(nanos: int) implements Minus, Plus:
    fn plus(self, d: Length) -> Time:
        require -most <= self.nanos + d.nanos <= most
        return Time(self.nanos + d.nanos)

    fn minus(self, d: Length) -> Time:
        require -most <= self.nanos - d.nanos <= most
        return Time(self.nanos - d.nanos)

    fn minus(self, b: Time) -> Length:
        require -most <= self.nanos - b.nanos <= most
        return Length(self.nanos - b.nanos)
```

The interfaces of the operators need no `use` line, and neither do `min(a, b)` and `max(a, b)`. A function, a type or an interface that a module declares itself wins over the one with its name: with an `interface Ordered` of your own, `Ordered` means that one in the whole module. A case such as `Plus` in `type Token = Plus | Minus` is a value and takes nothing away. `saru doc Ordered` shows them all.

Now `now + 5 * second` is a `Time`, and `now - began > 30 * second` compares two lengths. Adding two times is refused, because `Time` has no `plus` that takes one. `Time` and `Duration` of [`std::time`](programs.md#time) are made this way, with sums that stop at the ends in place of the `require`.

| Written | Runs | Which the type has with |
| --- | --- | --- |
| `a + b` | `a.plus(b)` | `Plus` |
| `a - b` | `a.minus(b)` | `Minus` |
| `a * b` | `a.times(b)` | `Times` |
| `a / b` | `a.dividedBy(b)` | `Divide` |
| `a // b` | `a.floorDividedBy(b)` | `FloorDivide` |
| `a % b` | `a.remainder(b)` | `Remainder` |
| `-a` | `a.negative()` | `Negative` |
| `a < b`, `a > b` | `a.before(b)`, `b.before(a)` | `Ordered` |
| `a <= b`, `a >= b` | `not b.before(a)`, `not a.before(b)` | `Ordered` |

- The type on the left decides. Where a number stands there, `5 * d` runs `d.times(5)` and `5 + d` runs `d.plus(5)`; the other operators need the declared type on the left.
- A type can have one method for each type on the right, as `minus` above, and each says what it needs with `require`. `==` compares all of two values and cannot be given another meaning.
- `a += b` is `a = a + b`. For a value that holds much memory, a method that changes it in place, such as `add` of `big.Int`, is the cheaper way.
- An operator says with `return` what it gives. It only reads both sides, and cannot use the system or wait. A type that stands for a number or a list has the operators of these in promises, so its methods have to give just that, as `ensure result == self + b`.
- Code for any type gets an operator from an interface of its own that asks for the method, such as `fn plus(self, b: Self) -> Self`, and can state laws about it. Those of the operators leave open what stands on the right, so nothing is known of a `T` by them. The order of a `T` is written `a.before(b)`, because `<` between floats is another one.

## Values in a text

`f"paid {m}"` writes what the type of `m` gives with the method `text` of `strconv.Written`, in promises and code alike:

```python
use std::strconv

type Money(cents: int) implements strconv.Written:
    fn text(self) -> string:
        return f"{self.cents // 100}.{self.cents % 100 // 10}{self.cents % 10}"
```

`bool`, `char`, `time.Time` and `time.Duration` have it, as in `f"took {time.ticks() - began}"`, which writes `took 1m30s`. It is for a type with one obvious text. For the fields of any value there is `fmt.show`.

## Values of different types in one place

The name of an interface is also a type. A variable, field, parameter or list of that type holds values of every type that implements the interface. In `spec.sa`:

```python
interface Discount:
    fn apply(self, price: int) -> int

type HalfPrice(least: int) implements Discount:
    fn apply(self, price: int) -> int:
        return price // 2 if 0 <= self.least <= price else price

type Minus(least: int, off: int) implements Discount:
    fn apply(self, price: int) -> int:
        return price - self.off if 0 <= self.off <= price and self.least <= price else price

fn after(price: int, discounts: List[Discount], n: int) -> int:
    decreases n
    if n <= 0 or n > len(discounts):
        return price
    return discounts[n - 1].apply(after(price, discounts, n - 1))

fn finalPrice(price: int, discounts: List[Discount]) -> int:
    return after(price, discounts, len(discounts))
```

and in the code:

```python
fn offer(price: int) -> int:
    return finalPrice(price, [HalfPrice(100), Minus(50, 5)])
```

A new type that implements `Discount` can be given at once, and nothing that takes a `Discount` changes. Use this when values of different types stand together, and `[T: Discount]` when all are of one type or two of them are compared.

- A value of a type that implements the interface becomes one of the interface where that is wanted, and is moved into it. A value that is only lent has to be cloned and named first: `d: Discount = lent.clone()`. A `List[Minus]` does not become a `List[Discount]`.
- Only the methods of the interface can be used on it. `match` cannot tell what type it was, so what differs between types belongs in a method.
- A proof knows what the interface promises, and nothing of which types there are. That a value made from `Minus(50, 5)` acts as that one does is known. State as a `law` of the interface what callers need of every type.
- An interface that promises something needs at least one type in the program that implements it.
- An interface with a method that has a second `Self`, or none, is not a type of values. `Ordered`, `io.Reader` and `io.Writer` are such.
- A parameter of a method that is a function needs `take`, because one code serves all functions that are given.

A call is a branch on the type, as a `match` written by hand is, and costs the same.

A type can hold values of the interface that it implements, and its methods can call themselves on these:

```python
interface Shape:
    fn area(self) -> int

type Square(side: int) implements Shape:
    fn area(self) -> int:
        return self.side * self.side

type Group(parts: List[Shape]) implements Shape:
    fn area(self) -> int:
        decreases size(self)
        return total(self.parts, len(self.parts))

fn total(shapes: List[Shape], n: int) -> int:
    decreases size(shapes), n
    if n <= 0 or n > len(shapes):
        return 0
    return total(shapes, n - 1) + shapes[n - 1].area()
```

Such a method begins its `decreases` line with `size(self)`, and so does the `impl` of it. Any type of the program may be inside, so only this shows that the calls come to an end. Neither the type nor a part of it can have a `represents` line then, because its size would be that of what it stands for, and not of what it stores.

## Functions as parameters

```python
type Person(name: bytes, age: int)

fn adults(people: List[Person], least: int) -> List[bytes]:
    grown = people.filter(fn(p) = p.age >= least)
    return grown.sortBy(fn(p) = p.age).map(fn(p) = p.name)

fn countIf[T](xs: List[T], wanted: fn(T) -> bool) -> int:
    return sum(1 if wanted(x) else 0 for x in xs)
```

`wanted: fn(T) -> bool` declares such a parameter, and `wanted(x)` calls it. What is given for it is one of three:

- a nameless function, `fn(p) = EXPRESSION`, which can read every variable in reach, such as `least` above
- the name of a `fn`, as in `xs.map(double)`
- a parameter that is a function itself, which is passed on

Each function that is given gets code of its own, so a call costs what it would in a loop written by hand.

- Its expression is proved for every argument, with nothing known of the values that it reads from around it. `fn(x) = x + 1` may not fit in an `int`, so it is refused in code that runs.
- To a proof two nameless functions are the same if they differ only in the names of their parameters. An `impl` therefore passes on the function that its promise names.
- It copies a list or a record that it gives, and it cannot read what the same call changes.

## Functions that are kept

`fn(int) -> int` is also a type of values, for a variable, a field, a list, a case, a result, or a parameter with `take`:

```python
type Request(path: bytes, user: bytes)

type Handler = fn(Request) -> bytes

type Route(path: bytes, run: Handler)

fn greet(r: Request) -> bytes:
    return f"hello {r.user}"

fn tagged(take next: Handler, take tag: bytes) -> Handler:
    return fn(r) = join(next(r), tag)

fn join(text: bytes, tag: bytes) -> bytes:
    return f"{text} {tag}"

fn routes() -> List[Route]:
    return [Route("/", greet), Route("/news", tagged(greet, "today"))]

fn answer(rs: List[Route], r: Request) -> bytes:
    for route in rs:
        if route.path == r.path:
            return route.run(r)
    return "not found"
```

The name of a `fn` or a nameless function becomes such a value where the type is wanted, so a variable needs its type: `f: fn(int) -> int = fn(x) = x + 1`. A call is a branch on which function it is.

- A nameless function that is kept owns what it reads. It copies numbers, also those in fields, and any other variable moves into it as a whole. What is needed afterwards, or is only lent, gets a copy ahead of the function, as in `own = s.clone()`, because a clone within the function would still have to keep `s`. It cannot keep a view, an end of a channel, a `Latest`, a value that is closed when it is given up, such as a file, or a function that is only lent, which is a parameter without `take`.
- What it calls has to say its answer. So it cannot write to a file or wait, and gives the same each time.
- A proof knows of a value from elsewhere only that it gives the same for the same arguments, and of one that was made in sight what its function gives. Where callers rely on more, as on an argument that must be positive or a result that is, an interface with one method states it.
- Two functions are equal to a proof if they are written the same and hold the same. So where a promise gives a function, it and the `impl` leave the work to one named `fn`, as `join` above. Code cannot compare or hash functions, nor values that have one in them.
- A function can call itself through a value that holds it, and a type can hold functions that take the type. `decreases` has to show an end of these calls too, so `type T(f: fn(T) -> int)` is accepted, and `fn(t) = t.f(t)` is refused.

## Laws for a function

A law can be for a function: `law twiceGrows(n: int) for twice:` has the parameters of `twice` and says something of `twice(n)`. Proofs then use it wherever they meet a call of `twice`, also those of modules to which an `opaque fn twice` does not show how it says its answer. If the function is for any type, as `max[T: Ordered]` is, the law has the same type parameters.
