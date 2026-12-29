# Types

## Methods and storage

A type with fields or cases is stored as it is declared, and has its methods in its block. An `impl` of the type is for methods that are computed in another way, and for storing the values otherwise than the type describes. In its promises, this queue is a list:

```python spec.sa
type Queue = List[int]:
    fn new() -> Queue:
        ensure result == []

    fn len(self) -> int:
        ensure result == len(self)

    fn add(mut self, number: int):
        ensure self == old(self) + [number]

    fn next(mut self) -> int:
        require len(self) > 0
        ensure result == old(self)[0] and self == old(self)[1:]
```

It is stored with the number of values that were taken already, so that taking one moves nothing:

```python queue.sa
pub impl Queue:
    items: List[int]
    taken: int

    represents self.items[self.taken:]
    invariant 0 <= self.taken <= len(self.items)

    pub impl new() -> Queue:
        return Queue([], 0)

    pub impl len(self) -> int:
        return len(self.items) - self.taken

    pub impl add(mut self, number: int):
        self.items.push(number)

    pub impl next(mut self) -> int:
        self.taken += 1
        return self.items[self.taken - 1]
```

- `represents` says what the value stands for. Callers reason about that and never about the fields, which only the methods can use. A type that holds such values, as `Option[Queue]`, needs no `impl` for that, and may contain itself, as `type Value = Null | Object(members: Map[string, Value])` does. If a type has one field and stands for what is in it, also in a `Shared`, proofs take the two for one, so it costs nothing to prove.
- `invariant` is true of every value outside its methods. It is proved wherever a value is made, may be used wherever code has one, and lets only methods change a field. A `lemma`, a `law` and its `proof` know it of their parameters and of the elements of a list, as `slots: List[Slot]`, but not where an interface asks for the law (see below). A function of code knows it of a `ghost` parameter too. In turn, whoever calls one for a value that a proof puts together, as `Slot(n, n + 1)`, has to show it. What they need of a field, of the value in an `Option` or of the bytes of a `string`, they say in `require`. A lemma that is true of any value takes the fields it speaks of, and not the whole.
- `==` and `hash` in code go by what `represents` names, so two maps with the same entries are equal. Where it computes something, as in `represents Sum(self.a + self.b)`, `==` compares all fields, so two that stand for the same may differ. Code for any type, such as `xs.index(x)` or a `Map` with such a key, is refused for these. Compare what their methods give, or use the `Map` of `std::collections::sorted`, which finds a key by its order.
- Without `represents` the `impl` has the fields of its type, which it may store in other sizes, as `count: u32`. Other modules read those that have `pub`.
- `Queue.new()` calls a method without `self`, and `T.start()` one of a type parameter. A method that `spec.sa` does not have is an `fn` of the `impl`, for its module only.

## Fields that only proofs use

This type stands for all numbers that it was given, and stores their sum:

```python spec.sa
type Total(ghost seen: List[int]):
    fn sum(self) -> int:
        return add(self.seen)

    fn push(mut self, value: int):
        require 0 <= value <= 255 and len(self.seen) < 1000
        ensure self.seen == old(self).seen + [value]

fn add(xs: List[int]) -> int:
    decreases len(xs)
    if len(xs) == 0:
        return 0
    return add(xs[:len(xs) - 1]) + xs[len(xs) - 1]
```

```python total.sa
impl Total:
    now: int
    ghost seen: List[int]

    represents Total(self.seen)
    invariant self.now == add(self.seen) and 0 <= self.now <= 255 * len(self.seen)

    impl sum(self) -> int:
        return self.now

    impl push(mut self, value: int):
        self.now += value
        proof:
            self.seen = self.seen + [value]
            assert self.seen[:len(self.seen) - 1] == old(self).seen
```

`seen` takes no memory. The type says `ghost` too, because a promise about that field alone shows nothing: a `push` that forgets the number keeps it as well. What counts is a promise about what code gives, as that of `sum`. Only a `proof:` block changes the field, and code cannot read it, or compare two such values with `==`.

## Interfaces and any type

An `interface` says what a type has to offer and which laws it keeps, and `[T: NAME]` takes any type that does:

```python spec.sa
interface Priced:
    fn price(self) -> int

    law isNeverFree(self):
        ensure self.price() > 0

type Book(pages: int) implements Priced:
    invariant self.pages >= 0

    fn price(self) -> int:
        return 5 + max(self.pages, 0) // 100

fn cheapest[T: Priced](things: List[T]) -> int:
    require len(things) > 0
    ensure all(result <= t.price() for t in things) and result > 0
```

```python cheapest.sa
impl Book:
    proof isNeverFree(self):
        pass

impl cheapest[T: Priced](things: List[T]) -> int:
    mut least = things[0].price()
    proof:
        things[0].isNeverFree()
    for i, thing in things:
        invariant least > 0 and all(least <= t.price() for t in things[:i])
        proof:
            thing.isNeverFree()
        least = min(least, thing.price())
    return least
```

- The proof of a law that an interface asks for does not know the `invariant` of `self`, since generic code uses the law for any value. So what the law says has to follow without it, as `price` does here with `max(self.pages, 0)`.
- `spec.sa` need not repeat what the interface promises. A method stands there only to promise more, or to have `self` where the interface has `mut self`.
- An interface can also have functions with `ensure`, which only code calls, and a `ghost fn` without a body, which only promises and proofs use. The type gives it a meaning with an `fn` in `spec.sa`. One that says only `true` tells its callers nothing.
- Generic code is proved once, for every type that keeps the laws. A type may have parameters too: `type Entry[K, V](key: K, value: V)`. There is no inheritance.

## Operators

An operator between values of declared types is a call of a method, in promises and code alike:

```python spec.sa
const most = 0x7fffffffffffffff

type Length(meters: int) implements Ordered, Plus, Times:
    fn plus(self, b: Length) -> Length:
        require -most <= self.meters + b.meters <= most
        return Length(self.meters + b.meters)

    fn times(self, n: int) -> Length:
        require -most <= self.meters * n <= most
        return Length(self.meters * n)

    fn before(self, b: Length) -> bool:
        return self.meters < b.meters

fn isFar(way: Length) -> bool:
    return way > 3 * Length(1000) + Length(500)
```

```python length.sa
impl Length:
    proof oneWay(self, b: Length):
        pass

    proof leadsOn(self, b: Length, c: Length):
        pass

    proof decides(self, b: Length):
        pass
```

| Written | Runs | Interface |
| --- | --- | --- |
| `a + b`, `a - b`, `-a` | `a.plus(b)`, `a.minus(b)`, `a.negative()` | `Plus`, `Minus`, `Negative` |
| `a * b`, `a / b` | `a.times(b)`, `a.dividedBy(b)` | `Times`, `Divide` |
| `a // b`, `a % b` | `a.floorDividedBy(b)`, `a.remainder(b)` | `FloorDivide`, `Remainder` |
| `a < b`, `a >= b` | `a.before(b)`, `not a.before(b)` | `Ordered`, which also gives `min`, `max` and sorting |

- These interfaces need no `use` line. A function, a type or an interface that a module declares itself wins over the one with its name.
- The type on the left decides. Where a number stands there, `5 * d` runs `d.times(5)` and `5 + d` runs `d.plus(5)`. A type can have one method for each type on the right. `==` compares all of two values and cannot be given another meaning.
- An operator says with `return` what it gives, only reads both sides, and cannot use the system or wait. `a += b` is `a = a + b`.
- Code for any `T` gets an operator from an interface of its own that asks for the method. The order of a `T` is written `a.before(b)`, because `<` between floats is another one.

A type that `implements Written` says with `fn text(self) -> string` how `f"paid {money}"` writes it.

## What can be copied

A value has one owner, unless its type says `implements Clone`:

```python spec.sa
type Config(name: string, port: int) implements Clone

type Ticket(code: string)

fn both[T: Clone](x: T) -> List[T]:
    ensure result == [x, x]

fn redeem(ticket: Ticket) -> int:
    ensure result == ticket.code.countBytes()
```

```python copies.sa
impl both[T: Clone](x: T) -> List[T]:
    return [x.clone(), x.clone()]

impl redeem(move ticket: Ticket) -> int:
    return ticket.code.countBytes()
```

- The compiler writes the code, so no `fn clone` follows. Each field has to be of a type that can be copied too, and `check` names one that is not.
- `ticket.clone()` is refused, so a `Ticket` is used once by a function that takes it with `move`. Leave the line out for whatever does harm when it is there twice, such as a key, and say it for plain values. `check` names all types of the package that lack it, with the line to write.
- `[T: Clone]` stands in `spec.sa` and at the `impl`. `[T: Ordered + Clone]` asks for an interface as well.
- The name of a parameter of its type in the brackets of a method is that parameter, and asks more of it for this method alone, as `fn all[T: Clone](self) -> List[T]` of a `type Pool[T]`.
- An interface asks for it with `fn clone(self) -> Self` among its functions. A type then writes `implements Clone` and the interface.
- The keys of a `Map` and the values of a `Set` can always be copied.
- With the line, a type that holds only numbers, as `type Point(x: int, y: int) implements Clone`, is copied where it is used again, without `clone()`. A type whose cases have no fields, as `type Color = Red | Blue`, needs no line for that.
- A value that is known by its interface alone, as a `Discount` below, cannot be copied, and neither can a function that is kept.
- `clone()` of a `Shared` makes one more owner of the same value, whatever is in it. A change of `s.value` copies what others own as well, so the type has to say `Clone`.
- Promises and proofs can use a value as often as they like.

## Values of different types in one place

The name of an interface is also a type, whose values are those of every type that implements it:

```python spec.sa
interface Discount:
    fn apply(self, price: int) -> int

type HalfPrice(least: int) implements Discount:
    fn apply(self, price: int) -> int:
        return price // 2 if 0 <= self.least <= price else price

type Voucher(worth: int) implements Clone, Discount:
    fn apply(self, price: int) -> int:
        return price - self.worth if 0 <= self.worth <= price else price

fn after(price: int, discounts: List[Discount], n: int) -> int:
    decreases n
    if n <= 0 or n > len(discounts):
        return price
    return discounts[n - 1].apply(after(price, discounts, n - 1))
```

```python offer.sa
fn offer(price: int, extra: Voucher) -> int:
    last: Discount = extra.clone()
    return after(price, [HalfPrice(100), Voucher(5), last], 3)
```

- Use this when values of different types stand together, and `[T: Discount]` when all are of one type or two of them are compared.
- A value becomes one of the interface where that is wanted, and is moved into it. A `List[Voucher]` does not become a `List[Discount]`.
- `match` cannot tell what type it was, so what differs between types belongs in a method. A proof knows what the interface promises: state as a `law` of it what callers need of every type.
- An interface with a method that has a second `Self`, or none, is not a type of values, as `Ordered`.
- A type can hold values of the interface that it implements, as `type Group(parts: List[Shape]) implements Shape`. Its methods that call themselves on these begin with `decreases size(self)`.

## Functions as parameters

```python spec.sa
fn countIf[T](xs: List[T], wanted: fn(T) -> bool) -> int:
    return sum(1 if wanted(x) else 0 for x in xs)

fn countBetween(xs: List[int], low: int, high: int) -> int:
    return countIf(xs, fn(x) = low <= x <= high)
```

```python count.sa
impl countIf[T](xs: List[T], wanted: fn(T) -> bool) -> int:
    mut found = 0
    for i, x in xs:
        invariant found == countIf(xs[:i], wanted) and 0 <= found <= i
        if wanted(x):
            found += 1
    return found
```

- What is given is a nameless function, `fn(x) = EXPRESSION`, which can read every variable in reach, the name of a `fn`, or a parameter that is a function itself. A call costs what it would in a loop written by hand.
- The expression is proved for every argument, with nothing known of the values that it reads from around it. `fn(x) = x + 1` may not fit in an `int`, so it is refused in code that runs.
- In an `impl`, `wanted: fn(move T) -> bool` gets to own what it is given, so it can take that apart instead of copying it. `wanted(x)` moves `x` then. A function that only looks fits too, while one that owns its parameter does not fit a `fn(T)`. `spec.sa` says `fn(T) -> bool` for both.
- To a proof two nameless functions are the same if they differ only in the names of their parameters. An `impl` therefore passes on the function that its promise names.

## Functions that are kept

`fn(int) -> int` is also a type of values, for a variable, a field, a list, a result, or a parameter with `move`:

```python handlers.sa
type Request(path: string, user: string)

type Handler = fn(Request) -> string

type Route(path: string, run: Handler)

fn greet(request: Request) -> string:
    return f"hello {request.user}"

fn tag(move next: Handler, move word: string) -> Handler:
    return fn(request) = join(next(request), word)

fn join(text: string, word: string) -> string:
    return f"{text} {word}"

fn makeRoutes() -> List[Route]:
    return [Route("/", greet), Route("/news", tag(greet, "today"))]

fn respond(routes: List[Route], request: Request) -> string:
    for route in routes:
        if route.path == request.path:
            return route.run(request)
    return "not found"
```

- A variable needs its type: `f: fn(int) -> int = fn(x) = x + 1`.
- A nameless function that is kept owns what it reads: numbers are copied, and any other variable moves into it as a whole. What is needed afterwards gets a copy ahead of the function, as in `own = s.clone()`. It cannot keep a view, an end of a channel, an `Atomic`, a value that is closed when it is given up, or a function that is only lent.
- What it calls has to say its answer, so it cannot write to a file or wait. A handler that does is a type that implements an interface.
- A proof knows of a value from elsewhere only that it gives the same for the same arguments. Where callers rely on more, an interface with one method states it. Two functions are equal to a proof if they are written the same and hold the same, so a promise that gives one and its `impl` leave the work to one named `fn`, as `join`. Code cannot compare or hash functions.
