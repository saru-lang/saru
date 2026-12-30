# The guide to Saru

Saru looks like Python and means something else. `spec.sa` says what must be true, the other files say how to compute it, and `saru check` proves that the second does the first for every input. This guide belongs to the `saru` that printed it.

## How to work

1. Write `spec.sa` from what is wanted, before any code. It belongs to the person who asked, who approves it. Run `saru check DIR` on it alone: under `to write` it lists each type, function and law that needs an `impl` or a `proof`, why, and the lines that they begin with.
2. Write all of the code beside it. The spec says what the answer is, in the way that is easiest to read, and not how to get it. Choose the fastest algorithm and data structures that you know for the task, and prove that they give the same. Code that copies the spec is easy to prove and often slow (`saru doc guide performance`).
3. Write all of the proofs with it, before the first check: the invariants of each loop, each step that you would write on paper as an `assert`, the cases, and the calls of lemmas with what they are given (`saru doc guide proofs`). A proof may be longer than its code. One that leaves out steps passes only if the search finds them, and nobody knows that beforehand.
4. Run `saru check DIR`, read all that it says, and repair all of it at once, together with whatever has the same cause elsewhere. Then check again, until it ends with `0 failed`. That takes seconds, also for a program of thousands of lines, but checking after each line, or trying forms in a small package, takes many times as many rounds.
5. Run `saru fmt DIR`, which gives each file its order and layout. Settle what `check` lists below its last line: `unsaid` is a function whose promise allows any result, `outside` one of `spec.sa` that reads where a list has nothing, so that no `impl` can do the same, `no impl` counts those that cannot run and that neither code nor anything `pub` uses, `not code` is a helper that could not be called, with the reason, `style` is code that is hard to read, `slow` is a function that takes far more steps than it needs, and `a change elsewhere can end these` names the functions of which steps are not written yet.
6. If people run it, write a test for each thing that somebody does with it (`saru doc guide testing`), and run `saru test DIR`.

A failed claim is settled in the code or the proof. When the promise itself is wrong or cannot be kept, tell the person instead of changing it: a weaker promise is proved more easily and says less.

## A whole program

A directory is a module. Its `spec.sa` has the promises, and all its other files, under any names, the code and the proofs. With a file `main.sa` it is a program.

```python spec.sa
const most = 1_000_000

type Order(price: int, count: int) implements Clone:
    invariant 0 <= self.price <= most and 0 <= self.count <= 1000

type Problem = NoOrders | TooMany

fn total(orders: List[Order]) -> Result[int, Problem]:
    if len(orders) == 0:
        return Err(NoOrders)
    if len(orders) > most:
        return Err(TooMany)
    return Ok(sum(o.price * o.count for o in orders))

law pricesAreMultipliedAndAdded():
    ensure total([Order(3, 2), Order(5, 1)]) == Ok(11)

fn readOrder(text: bytes) -> Option[Order]:
    price = int.parse(text)
    if price is Err or not 0 <= price.value <= most:
        return None
    return Some(Order(price.value, 1))
```

```python shop.sa
impl total(orders: List[Order]) -> Result[int, Problem]:
    if len(orders) == 0:
        return Err(NoOrders)
    if len(orders) > most:
        return Err(TooMany)
    mut total = 0
    for i, order in orders:
        invariant total == sum(o.price * o.count for o in orders[:i])
        total += order.price * order.count
    return Ok(total)

proof pricesAreMultipliedAndAdded():
    pass
```

```python main.sa
use std::os

fn main(args: List[bytes]) -> int:
    mut orders: List[Order] = []
    for arg in args:
        order = readOrder(arg)
        if order is None:
            return 2
        orders.push(order.value)
    match total(orders):
        case Ok(sum): return 0 if os.stdout().write(f"{sum}\n") is Ok else 1
        case Err(_): return 1
```

`saru run DIR 3 5` proves it, runs it and prints 8. `readOrder` has no `impl`, because a function whose promise says its answer runs as it is written there. That is right where its steps are few, as here. `main` promises nothing, so keep it to reading, calling and writing.

## The spec decides what the code does

No function has a test, because an implementation that does anything else than its spec is not proved. Whatever the spec leaves open, some code will do. Only a program as a whole has tests, which start it and look at it from outside.

- **Say when there is a result and when there is none.** The first of these lets the code give `None` always:

  <!-- a.sa
  impl findWeak(xs: List[int], wanted: int) -> Option[int]:
      return None

  impl find(xs: List[int], wanted: int) -> Option[int]:
      return xs.index(wanted)
  -->
  ```python spec.sa
  fn findWeak(xs: List[int], wanted: int) -> Option[int]:
      ensure result is None or 0 <= result.value < len(xs) and xs[result.value] == wanted

  fn find(xs: List[int], wanted: int) -> Option[int]:
      ensure result is None implies not wanted in xs
      ensure result is Some implies 0 <= result.value < len(xs) and xs[result.value] == wanted
  ```

- **What a comment would say is a promise, a law with an example, or a name.** Saru is written without comments, because nobody proves one. The only comment stands in `spec.sa` and names what a promise cannot say yet, such as how much time something takes.

  <!-- a.sa
  proof wordsAreJoinedByDashes():
      pass
  -->
  ```python spec.sa
  fn slug(title: string) -> string:
      return string.join(title.toLowerAscii().words(), "-")

  law wordsAreJoinedByDashes():
      ensure slug(" Hello  big World ") == "hello-big-world"
  ```

- **A standard gives its words and its rules.** What HTTP calls a response is a `Response`, and each rule of the RFC is a promise, as this one of RFC 9110:

  ```python spec.sa
  fn canHaveBody(method: string, status: int) -> bool:
      return method != "HEAD" and status >= 200 and status != 204 and status != 304
  ```

`saru doc std::cli` shows a module that is written this way.

## Declarations

| In `spec.sa` | In the other files |
| --- | --- |
| `fn` says what a function gives | `impl` with the same name computes it. `fn` is a helper of its own, for code or for proofs, that only this module knows |
| `type` says what a value is | `impl` with the same name has its methods, and may store it in another way |
| `law` says what holds for all inputs | `proof` with the same name proves it, often with `pass`. `lemma` is a claim that other proofs use |

- `const`, `type` and `interface` may stand in every file. A promise can use only what a `spec.sa` declares.
- An `fn` either says its answer with a body, or judges one with `ensure` alone. The second kind always needs an `impl`, the first where there is a faster way or where code cannot run the promise, as a `sum`.
- A body in `spec.sa` becomes code once other code calls it, and only then `check` asks that its numbers fit in 64 bits. So a call in a new `main.sa` can lead to messages about `spec.sa`, which an `impl` that computes the same another way settles.
- `require` says for which inputs the code has to work, and each call has to show it. An `impl` repeats the parameters, and `decreases` if it calls itself, but neither `require` nor `ensure`. So what it has to know of its input stands in `spec.sa`.
- Types: `int`, `f64`, `bool`, `string`, `char`, `bytes`, `List[T]`, `Map[K, V]`, `Set[T]`, `Option[T]`, `Result[T, E]` and your own: `type A(x: int)` is a record, `type B = Red | Gray(level: int)` a choice, `type C = List[A]` another name. Types and constructors begin with a capital, all other names do not.
- An `int` has no bounds in promises and 64 bits in code. That sums and products fit has to be proved, so a `require`, an `invariant` of a type or a test has to give the limit.

`use stock` makes the names of the directory `stock/` available as `stock.NAME`, and `use std::uuid` those of a module of the library, as `uuid.parse`. Others see only what has `pub`:

```python stock/spec.sa
pub const shelfSize = 100

pub type Item(id: int, count: int)

pub fn isFull(item: Item) -> bool:
    return item.count >= shelfSize

fn isEmpty(item: Item) -> bool:
    return item.count == 0
```

```python stock/stock.sa
pub impl isEmpty(item: Item) -> bool
```

`pub impl` gives a function to code, and without a body it runs what the promise says. `pub fn` gives one to promises and proofs alone.

## Code

```python spec.sa
type Reading(place: string, degrees: int):
    invariant -100 <= self.degrees <= 100

fn warmest(readings: List[Reading]) -> int:
    require len(readings) > 0
    ensure all(r.degrees <= result for r in readings) and any(r.degrees == result for r in readings)

fn commonDivisor(a: int, b: int) -> int:
    require a >= 0 and b >= 0
    decreases b
    return a if b <= 0 else commonDivisor(b, a % b)
```

```python code.sa
impl warmest(readings: List[Reading]) -> int:
    mut most = readings[0].degrees
    for i, reading in readings:
        invariant all(r.degrees <= most for r in readings[:i])
        invariant any(r.degrees == most for r in readings)
        if reading.degrees > most:
            most = reading.degrees
    return most

impl commonDivisor(a: int, b: int) -> int:
    mut large = a
    mut small = b
    while small > 0:
        invariant large >= 0 and small >= 0
        invariant commonDivisor(large, small) == commonDivisor(a, b)
        decreases small
        large, small = (small, large % small)
    return large
```

- `name = value` names a value for good, and `mut name = value` makes a variable for `=`, `+=` and the like. A name ends with its block. One that nothing reads is an error, so write `_` for it.
- After a loop its `invariant` lines and the negated condition are known. They say what is true of the part that is done, `xs[:i]`. Write all of them. One that is forgotten is often found, since `check` asks what the claims behind the loop say of that part. Of two lists, `xs[:i] == ys[:i]` says that they are equal so far. A `while` has `decreases`, and so has a function that calls itself.
- `for x in xs`, `for i, x in xs`, `for i in range(a, b)`, `for i, key, value in map`. What a loop goes through cannot change in it, and only the loop changes `i`. There are `break`, `continue`, `elif` and `pass`.
- `sum(…)` and `+` for lists belong to promises. Code adds in a loop and joins with `xs.append(ys)`. `all`, `any`, `in` and `[f(x) for x in xs if p(x)]` run as they are written.
- `//` rounds down, `%` is never negative, and what divides has to be above 0. `/` is for floats. There is no `null`, no exception and no inheritance.
- `const patience = 30` may be a list, a text or a record too. `fn wait(host: string, port: int = 5432)` has a value for what a call leaves out, and a call can name arguments: `wait("a", port = 80)`.
- `fn bounds(xs: List[int]) -> (low: int, high: int)` gives several values, and `low, high = bounds(xs)` takes them.
- Methods stand in the block of a type, `fn area(self) -> int:`, and are called as `r.area()`. `r.with(count = 3)` is `r` with another field.

### Cases

```python spec.sa
type Payment = Cash | Card(number: int, isForeign: bool)

fn fee(payment: Payment, day: Option[int]) -> int:
    base = match payment:
        case Cash: 0
        case Card(1 | 2, _): 5
        case Card(_, isForeign) if isForeign: 10
        case _: 7
    match day:
        case Some(n): return base + n
        case None: return base
```

The first case that fits is taken, and together they have to cover all. After `if day is None: return base`, `day.value` can be read too. So can `payment.number` behind `payment is Card and`, `payment is Card implies`, `if payment is Card:` or a `require payment is Card`. Cases may have fields of the same name, and such a test says which one is meant.

### Failures

What may fail gives a `Result`, and what may not be there an `Option`, never a number such as -1. A module has a type of its own with a case for each way to fail. Dropping a result is an error.

```python settings.sa
use std::errors
use std::fs

type Problem = Unreadable(why: errors.Problem) | NoNumber | OutOfRange(port: int)

fn readPort(path: bytes) -> Result[int, Problem]:
    text = try fs.read(path) else why: Err(Unreadable(why))
    port = try int.parse(text.trim()) else Err(NoNumber)
    if not 0 < port < 65536:
        return Err(OutOfRange(port))
    return Ok(port)

fn savePort(path: bytes, port: int) -> Result[Void, errors.Problem]:
    try fs.write(path, f"{port}\n")
    return Ok
```

`try` gives the value, or returns the `Err` or `None` from the function. `else` says what to return in its place, where the caller's type is another one.

### Text

- A `string` is valid UTF-8, and a `char` one character. What comes from outside is `bytes`: files, their names, arguments, connections. `string.from(b)` gives an `Option[string]`, and a `string` can be given where `bytes` are wanted.
- `f"{name}: {count}\n"` writes numbers, strings, `bool`, times and types that implement `Written` (`saru doc guide types`). `b.quote()` shows any `bytes` as text.
- A string has no `s[i]`, `s[a:b]` or `len(s)`: use `s.countChars()`, `for c in s`, `s.split(",")`, `s.trim()`, `s.startsWith("a")`, or work on `s.bytes`.

### Maps and sets

```python count.sa
fn countWords(text: string) -> Map[string, int]:
    mut counts: Map[string, int] = Map.new()
    for word in text.words():
        counts.put(word, min(counts.getOr(word, 0), 1_000_000) + 1)
    return counts

fn show(counts: Map[string, int]) -> string:
    mut out: string = ""
    for word, count in counts:
        out.append(f"{word}: {count}\n")
    return out
```

There is no `m[key]`: `m.get(key)` gives an `Option`. `{"a": 1}` is a `Map` and `{1, 2}` a `Set`, and the empty ones are `Map.new()` and `Set.new()`. A loop goes in the order in which the keys were first put. When one is removed, the last one takes its place.

### Ownership

A value has one owner, and is freed when that goes out of scope. A parameter is lent for reading unless its `impl` says otherwise:

```python spec.sa
fn join(queue: List[string], name: string) -> List[string]:
    return queue + [name]

fn rename(mut queue: List[string], i: int, name: string):
    require 0 <= i < len(queue)
    ensure queue == set(old(queue), i, name)

fn longer(a: string, b: string) -> string:
    ensure result == a or result == b
```

```python queue.sa
impl join(move queue: List[string], name: string) -> List[string]:
    mut next = queue
    next.push(name.clone())
    return next

impl rename(mut queue: List[string], i: int, name: string):
    queue[i] = name.clone()

impl longer(a: string, b: string) -> view string from a, b:
    return a if a.countBytes() >= b.countBytes() else b
```

- `mut` changes the caller's value. The promise says it too, `old(queue)` is what it was, and the call is `rename(mut names, 0, "ann")`.
- `move` makes the function the owner, and the caller cannot use the value afterwards. Like `view` and `from`, it is about memory, so only an `impl` has it.
- What is only lent cannot be moved: `x.clone()` copies it, and `name: view T = x.field` gives a part of it a name. A type of your own, also one that holds only numbers, can be copied if it says so, as in `type Tree(name: string) implements Clone`, and code for any type if it says `[T: Clone]`. Numbers, `bool` and texts can, and a list, a `Map` or a `Set` if what is in it can. `xs.pop()` and `place.replace(x)` take a value out of a list or a variable.
- `for x in move xs` and `[f(x) for x in move xs if p(x)]` take the elements out of a list of one's own, so each can be moved on. `xs` is gone afterwards, and invariants still speak of it as it was.
- A field moves out of a record of one's own, as in `Tree(parsed.items)`. After that the other fields can still be used, and the record as a whole cannot. Out of a type with several cases, such as a `Result`, a part moves with `match move x:`, where `case other` has the whole value of all the cases that are left. `try` gives the value as one's own, and `x.value.clone()` a copy of it. In code `r.with(count = 3)` moves the other fields too, so write `r.clone().with(count = 3)` where `r` is lent.
- `xs[a:b]` and `view T` point into a value and copy nothing. It cannot change while a view of it is in use. Which parameters a result looks into follows from the body, and `saru doc` says it where it is less than the signature allows.

## When a check fails

Each line of `check` names the file, the line and the claim. A mistake of form, as a wrong name, type or sign, is named as well, all of them at once and with what to write instead. The function that has it waits, with those that go by what it gives, while everything else is proved. This `largest` does not say why its loop ends:

```python spec.sa
fn largest(xs: List[int]) -> int:
    require len(xs) > 0
    ensure result in xs and all(x <= result for x in xs)
```

```python largest.sa
impl largest(xs: List[int]) -> int:
    mut most = xs[0]
    mut i = 1
    while i < len(xs):
        most = max(most, xs[i])
        i += 1
    return most
```

```text
largest.sa:4:5: termination: a loop needs a decreases line
with these lines it passes:
  ahead of largest.sa:5
            decreases len(xs) - i
```

And of this `spread`, which gives the difference of two elements, `check` does not find by itself what `low` and `high` are:

```python spec.sa
fn spread(xs: List[int]) -> int:
    require len(xs) > 0 and all(0 <= x < 1000 for x in xs)
    ensure any(any(result == x - y for x in xs) for y in xs)
```

```python spread.sa
impl spread(xs: List[int]) -> int:
    mut low = xs[0]
    mut high = xs[0]
    for x in xs:
        low, high = (min(low, x), max(high, x))
    return high - low
```

```text
spread.sa:6:5: unproved: cannot prove that a check of spec spread (spec.sa:3:12)
  goal: any(any(high - low == xs[j] - xs[i] for j in range(len(xs))) for i in range(len(xs)))
```

With `invariant low in xs and high in xs` as the first line of the loop it passes.

1. `with these lines it passes` shows lines that `check` has tried. The numbers are those of the files as they are, before any of them. In `check --json` they are the `edits` of each problem, and `enough` says that the package passes with all of them. Lines under `all of these, or none` are one edit, and in `check --json` these have the same number as `together`: a part of them does not pass. Read a `require` among them: whoever calls the function has to show it.
2. With a `counterexample`, the code is wrong for that input. Repair the code.
3. `lacks a require` shows an input that a function of `spec.sa` allows and for which what it says goes wrong: a number outgrows 64 bits, a place lies outside of a list, a divisor is 0, or a call does not meet a `require`. Trying to get around that in the code costs rounds and does not work. Tell whoever owns the spec, with the `require` that the message proposes. Where it has none, the message names the parameters that need a limit.
4. `too weak` shows an answer that a function may give by its promise and that makes the claim false. No proof helps then: its `ensure` has to say more. If that stands in `spec.sa`, tell whoever writes it.
5. `to write` lists all that `spec.sa` needs and that is not there yet, also the proofs of the laws of an interface, and how it begins. `cannot run` names a line that a promise may say and code may not, and `runs only if` one that code can run for some inputs alone. Begin a proof with `pass`.
6. `fits in int` asks for a limit, in a `require` or in an `invariant` of the type that holds the number.
7. Otherwise the proof lacks a step. The goal is about the values at that place, where `f(…)` is what the call of `f` gave. If it has two values of one variable, numbers tell them apart, as in `most@1 <= most@2`. A note says what was found of the loops ahead of it, where `round` counts the rounds that are done, and `check --json` has all of that under `loops`. What is missing there is an invariant.
8. Write `assert FACT` for each step that you would write on paper, and see which one fails first. A note `nothing shows it where …` names the case that is left: say what holds there, or why it cannot be. With `within the limit of steps`, move the claim into a `lemma`, whose proof sees only what it requires. `check --only largest DIR` proves one function, and `check --json DIR` lists what is known at each failure. `saru doc guide proofs` has the rest.

## Names and length

- A type is a noun, `Request`. A function that does something begins with a verb, `readHeader`, and a property, a field, a constant or a variable is a noun, `size`. What gives a `bool` begins with `is`, `has`, `can` or `are`.
- One act has one word: `get` by a key, `index` of an element, `add` to a set, `put` under a key, `push` to a list, `remove` one, `clear` all, `count`, `toX` and `fromX`, `text()` and `parse`, `new` in memory and `open` from the system, `close`.
- A name is understood without a comment: `retriesLeft`, not `left2`. One letter is for `i` and `j` as places, `n` as a count, `s` for any text, `x` in `for x in xs`, and within one line. An acronym is a word, `toJson` and `HttpUrl`. No name ends with `_`.
- A function has at most 40 lines of code without its invariants and proofs, and at most four levels within each other. A part that does one thing becomes a function, and a long proof a lemma.
- `a if c else b` is for two values on one line. Whatever is more is an `if` or a `match`.

`check` lists as `style` what of this can be counted, for a parameter where `spec.sa` names it, and `check --strict` fails with it, and with what it lists as `slow`. With `--strict` both are listed while proofs still fail too.

## Commands

| | |
| --- | --- |
| `saru check DIR` | proves the package with all modules in it. `--only FUNCTION` proves one function |
| `saru fmt DIR` | gives order and layout. `--check` changes nothing and fails if something is out of place |
| `saru doc std` | lists the modules of the library, each with what it is for |
| `saru doc std::fs`, `saru doc Option` | what a module, or a type of the language, offers, each as it is called. Look before you use one: names of Python or Go are often others here |
| `saru doc DIR` | the same for a package, and `saru doc DIR MODULE` for a module that it uses |
| `saru run DIR ARGUMENTS` | proves a program and runs it |
| `saru build -o FILE DIR` | proves it and writes an executable |
| `saru test DIR` | proves a package and runs the tests in its `tests/` |
| `saru perf DIR ARGUMENTS` | runs it and shows which lines take the time |

## The other pages

`saru doc guide PAGE` prints one of these. Read it when

| Page | |
| --- | --- |
| `proofs` | a claim is not proved, or a proof needs a lemma |
| `code` | a promise, a pattern, a text, a list or a constant needs a form that is not here |
| `types` | a type gets methods, operators, an invariant or another way of storing it, code is for any type, one list holds different types, or functions are values |
| `formats` | values come from or go to JSON, XML, a database or a format of your own |
| `performance` | you write an `impl`, or decide that a function needs none |
| `numbers` | code uses floats, bits or stored sizes such as `u8` |
| `coroutines` | something runs beside the rest, waits, or is shared |
| `programs` | you write a command with options, use files, time, a log or another package, keep passwords, encrypt something, publish a package, or promise what a function does outside of the program |
| `testing` | a program is there and somebody will use it, or a test fails |
| `http` | you write a server, a web application or a client for HTTP |
| `grammar` | you want to know every form that a file can take |
