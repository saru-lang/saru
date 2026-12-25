# Types, methods, interfaces, mixed values and functions as parameters

## Structs and methods

A type with fields or cases needs no struct: it is stored as it is declared. A struct is for the methods of a type, for what is always true of its values, and for storing them in another way than the type describes. This queue is a list in its promises, in `spec.sa`:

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
struct Queue:
    items: List[int]
    taken: int

    self = self.items[self.taken:]
    invariant 0 <= self.taken <= len(self.items)

    impl new() -> Queue:
        return Queue([], 0)

    impl len(self) -> int:
        return len(self.items) - self.taken

    impl add(mut self, x: int):
        self.items.push(x)

    impl next(mut self) -> int:
        self.taken += 1
        return self.items[self.taken - 1]
```

- `self = ...` says what the value stands for. Callers reason about that and never about the fields, which only the methods can use. Every type that holds such values, as `Option[Queue]`, `List[Queue]` or `type State = Idle | Busy(work: Queue)`, stands for one that holds what they stand for; it needs no struct for that, unless it also contains itself.
- `invariant` states what is true of every value outside its methods. It is proved for each method that makes or changes a value, and may be used wherever code has one. A `law` speaks of every value that can be written down, so it says in `require` what it needs of this. On a type in `spec.sa` it speaks of what the value stands for, and on a struct with a line `self = ...` of the fields.
- Without a line `self = ...` the struct has the fields of its type. `private` before a field keeps it to the methods.
- `proof` before a field keeps it to the proofs, as in `proof seen: Bytes`. See below.
- A method without `self` is called on the type, as in `Queue.new()`, or `T.start()` for a type parameter.
- A method that the type in `spec.sa` does not list is a `fn` of the struct, and other modules cannot call it.

## Fields that only proofs use

A struct may stand for more than it stores. This one stands for all numbers that it was given and stores their sum. In `spec.sa`:

```python
type Total(proof seen: List[int]):
    fn sum(self) -> int:
        return add(self.seen)

    fn push(mut self, x: int):
        require 0 <= x <= 255 and len(self.seen) < 1000
        ensure self.seen == old(self).seen + [x]
```

and in the code:

```python
struct Total:
    now: int
    proof seen: List[int]

    self = Total(self.seen)
    invariant self.now == add(self.seen)

    impl push(mut self, x: int):
        self.now += x
        proof:
            self.seen = self.seen + [x]
            assert self.seen[:len(self.seen) - 1] == old(self).seen
```

`seen` takes no memory and no time. It has the types of promises, so `List[int]` is a list of any numbers.

- The type says `proof` too, before each field that comes from such a one. No code has to hold what is in there, so a promise about that field alone shows nothing: a `push` that forgets the number keeps it as well. What counts is a promise about what code gives, as that of `sum`. Without the word the check fails with `proof-field`. Store what the field says, or ask the person the promise belongs to.
- A value is made with all its fields, as in `Total(0, [])`. What is given for `seen` is an expression of a proof.
- Only a `proof:` block changes the field, and code that runs cannot read it.
- Code that runs cannot compare two such values with `==` or use one as the key of a map, because it cannot see all that they are.

## Any type that keeps some laws

```python
use std.cmp
use std.slices

type Version(major: int, minor: int):
    fn before(self, b: Version) -> bool:        # a method: v.before(w)
        return self.major < b.major or self.major == b.major and self.minor < b.minor

fn newest(versions: List[Version]) -> Version:
    require len(versions) > 0
    return slices.max(versions)
```

`slices.max` takes a list of any type `T` that keeps the laws of `cmp.Ordered`. An `interface` states such laws:

```python
interface Ordered:
    fn before(self, b: Self) -> bool

    law oneWay(self, b: Self):
        ensure not (self.before(b) and b.before(self))
```

A type keeps them if its struct says `implements` and has a proof of each law. `int`, `bool` and `Bytes` implement `cmp.Ordered` already.

```python
struct Version implements cmp.Ordered:
    proof oneWay(self, b: Version):
        pass

    proof leadsOn(self, b: Version, c: Version):
        pass

    proof decides(self, b: Version):
        pass
```

`spec.sa` may say it instead, and then need not repeat what the interface promises. A method stands there only to promise more, or to have `self` where the interface has `mut self`:

```python
type Zeros(left: int) implements io.Reader:        # so many bytes that are 0
    invariant 0 <= self.left

    fn gave(self, was: Zeros, did: List[outside.Act], got: Bytes) -> bool:
        return self.left == was.left - len(got) and all(c == 0 for c in got)

    fn isOver(self, did: List[outside.Act]) -> bool:
        return self.left == 0
```

An interface can also have functions with `ensure`, which only code calls, and a `proof` function without a body, which only promises and proofs use. The type gives it a meaning with a `fn` in `spec.sa`, as `Zeros` does for `gave` and `isOver`. The promise of `io.readAll` is made of these two, so a caller that reads a `Zeros(5)` to its end knows that 5 bytes came and that each is 0. One that says only `true` tells its callers nothing. Generic code is proved once, for every type that keeps the laws. There is no inheritance.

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
- An interface with a method that has a second `Self`, or none, is not a type of values. `cmp.Ordered`, `io.Reader` and `io.Writer` are such.
- A method cannot call the method of the same name of an interface value that it holds, as a group of shapes that adds up its parts would. A type that contains itself does that: `type Shape = Square(n: int) | Group(parts: List[Shape])`.

A call is a branch on the type, as a `match` written by hand is, and costs the same.

## A function as a parameter

```python
use std.slices

type Person(name: Bytes, age: int)

fn adults(people: List[Person], least: int) -> List[Bytes]:
    grown = slices.filter(people, fn(p) = p.age >= least)
    return slices.map(slices.sortBy(grown, fn(p) = p.age), fn(p) = p.name)

fn countIf[T](xs: List[T], wanted: fn(T) -> bool) -> int:
    return sum(1 if wanted(x) else 0 for x in xs)
```

`wanted: fn(T) -> bool` declares such a parameter, and `wanted(x)` calls it. What is given for it is one of three:

- a nameless function, `fn(p) = EXPRESSION`, which can read every variable in reach, such as `least` above
- the name of a `fn`, as in `slices.map(xs, double)`
- a parameter that is a function itself, which is passed on

Each function that is given gets code of its own, so a call costs what it would in a loop written by hand.

- Its expression is proved for every argument, with nothing known of the values that it reads from around it. `fn(x) = x + 1` may not fit in an `int`, so it is refused in code that runs.
- To a proof two nameless functions are the same if they differ only in the names of their parameters. An `impl` therefore passes on the function that its promise names.
- It copies a list or a record that it gives, and it cannot read what the same call changes.
- A function is a parameter and nothing else: no variable, field or list keeps one, and an interface cannot ask for a method that takes one.

## Code for one type among many

A list of numbers written out, as in `keys: view List[u32] = [0x428a2f98, 0x71374491]`, is part of the program, and a view of it takes no time to make.

## Laws for a function

A law can be for a function: `law twiceGrows(n: int) for twice:` has the parameters of `twice` and says something of `twice(n)`. Proofs then use it wherever they meet a call of `twice`. Outside of its module such a function is known by these laws only and is not unfolded, which keeps proofs short. If the function is for any type, as `max[T: cmp.Ordered]` is, the law has the same type parameters.
