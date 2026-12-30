# Forms of promises and code

What the first page says is not repeated here.

## Expressions

Promises and code share them, and they mean the same in both.

- `+ - * // %`, the bits `& | ^ << >>`, comparisons that may be chained, `and or not`, `x in xs`, `a if c else b`, `x is Card`, `x is not None`, `xs[i]`, `xs[a:b]`, `[a, b]`, `len(xs)`. `&`, `^` and `|` bind less than a shift, a shift less than `+`, and all of them more than a comparison.
- `byte in ",;"` says whether a byte is one of those of a text. Of a `string` with a name it is `byte in name.bytes`.
- Only in promises and proofs: `sum(f(x) for x in xs if p(x))`, `xs + ys` for lists, `set(xs, i, v)`, `old(p)`, `result`, `size(x)`, and `all(p(n) for n in int)` over every whole number. An `fn` of `spec.sa` may say these too. Code can call it once it has an `impl`, but never one that speaks of every whole number.
- `p implies q` is `not p or q`. It binds less than `or` and reads from the right, so `p implies q implies r` needs both `p` and `q` for `r`.
- Numbers may be written `1_000_000`, `0xff`, `0b101` and, to the base 8, `0o644`. A byte in a text is `"\xff"`.
- A literal is what its place wants: `"a"` a `string` or `bytes`, `'a'` a `char` or a number, `[1, 2]` a list or `bytes`. Where nothing says it, `x = "a"` is a `string`, and `x: bytes = "a"` says otherwise.
- In code, an `a if c else b` within a statement is for values that are copied, such as numbers. For a list or a string write an `if`, or put it behind `return`.
- A line has up to 100 columns. A longer one goes on within brackets, or with an operator at the beginning of the next line.

## Promises

```python spec.sa
type Tree = Leaf | Node(left: Tree, value: int, right: Tree)

fn count(tree: Tree) -> int:
    decreases size(tree)
    match tree:
        case Leaf: return 0
        case Node(left, _, right): return count(left) + 1 + count(right)

opaque fn isLeap(year: int) -> bool:
    ensure result implies year % 4 == 0
    return year % 4 == 0 and (year % 100 != 0 or year % 400 == 0)

fn lookUp(xs: List[int], i: int) -> int:
    require 0 <= i < len(xs)
    return xs[i]
```

- `decreases` gives one or more numbers, compared in order, that get smaller with each call of itself and are not negative. `size(x)` is larger than that of any part of `x`. A function of `spec.sa` has to end for every input, also outside of its `require`: a call with `xs[n - 1]` stands behind `if n <= 0 or n > len(xs)`. Only where a call goes on from what a function with a `require` promises, as `count(s, end + 1)` does after `end = afterSpaces(s, at)`, does the `require` of `count` hold too, and then nothing is known of `count` outside of it.
- A list that is read outside its range has no defined value, so no proof can rest on it. In a promise the bounds of a slice stop at the ends of the list. Code has to show that they are within it and in order, so where the promise has `s[n:]`, code writes `s[min(n, len(s)):]`.
- `opaque fn` hides how a function says its answer from other modules, which know its `ensure` lines and laws alone. In the other files it hides the code from whatever calls it. This keeps proofs short where the way is long.
- Of a function that judges, a proof knows what `ensure` says, and that it gives the same whenever it is given the same. So its `impl` cannot depend on the system or on chance, unless `ensure` speaks of nothing that would then differ.
- `pub` stands before a type, a constant, an interface or a law in `spec.sa`, and before the `impl` of a type that is stored in another way. What is given to others speaks only of types that they can know. A `pub impl` has its promise in `spec.sa`, which has no `pub` of its own.
- `ensure false` is the promise of a function that never returns. `check` names each promised function that may wait for ever in a loop, because what it promises may then never come.
- `law twiceGrows(n: int) for twice:` belongs to a function: proofs use it wherever they meet a call of `twice`, which says its answer with a body. An `ensure` next to a body in `spec.sa` is shown without it, and has no place for steps, so what needs either is a `law` instead.

## Patterns

```python shape.sa
type Shape = Circle(radius: int) | Box(width: int, height: int) | Dot

fn name(shape: Shape, more: Option[Shape]) -> string:
    match (shape, more):
        case (Dot, None): return "a dot"
        case (Box(a, b), _) if a == b: return "a square"
        case (Circle(1 | 2), _) | (Dot, Some(_)): return "small"
        case _: return "large"
```

- A pattern is a constructor with a pattern for each field, a whole number, a text, `true` or `false`, a new name for whatever is there, `_`, several values in brackets, or some of them with `|`, which then all give the same names. A name is never compared with: that is `case n if n == limit`.
- A case that nothing is left for is an error. What it does stands in a block, or behind the colon if it is one statement.
- Behind `=` each case gives a value, or leaves the function with `return`: `case None: return 0`.
- `match (a, b):` looks at each of them and takes neither, as `match a:` does.
- `match move x:` moves the parts out of `x` instead of looking at them, and `match move (a, b):` out of both.

## Text

```python text.sa
fn initial(name: string) -> Option[char]:
    return Some(name.chars()[0]) if len(name.chars()) > 0 else None

fn countLetters(text: string) -> int:
    mut found = 0
    for i, letter in text:
        invariant 0 <= found <= i
        if letter.isLetter():
            found += 1
    return found

fn host(address: bytes) -> bytes:
    match address.cut("://"):
        case None: return address.clone()
        case Some(parts): return parts.after.clone()
```

- `string.fromValid(b)` gives a string without a test where `string.isText(b)` is proved. `char.from(n)` and `char.fromValid(n)` do for a number what those of `string` do for `bytes`, and `c.code` is the number of a `char`.
- Being given where `bytes` are wanted holds for one `string` and not within another value: a `List[string]` is no `List[bytes]`. A `List[bytes]` can be given where a `List[view bytes]` is wanted.
- `f"{{"` is one brace. `bytes` stand only in an `f"…"` that is `bytes` itself. A float has no one way to be written, so write `x.text()`, the shortest that reads back as `x`, or `x.formatFixed(2)`.
- What gives a place, as `find`, is there for `bytes` alone: `s.bytes.find("x")`. What has `Ascii` in its name changes and compares the letters of ASCII alone, as protocols want it: `s.toLowerAscii()`, `s.isSameIgnoringAsciiCase(t)`.
- `mut out: string = ""` grows with `out.append(text)`, `out.push('c')` and `out.appendInt(n)`.
- Promises know a string by `s.bytes`, and a `law` for all strings that needs them to be valid says `require string.isText(s.bytes)`.
- `int.parse(s)` gives an `Ok`, or an `Err` with `int.TooLarge` or `int.NotNumber`; `f64.parse` and `bool.parse` are alike, and `int.parseUnsigned(s)` reads what a `u64` holds. `n.format(16)` writes to another base.

## Lists

```python spec.sa
type Person(name: string, age: int)

fn adults(people: List[Person], least: int) -> List[string]:
    return people.filter(fn(p) = p.age >= least).sortBy(fn(p) = p.age).map(fn(p) = p.name)

fn ranked(scores: List[int]) -> List[int]:
    return scores.sort()
```

```python code.sa
impl ranked(move scores: List[int]) -> List[int]:
    mut ordered = scores
    ordered.sort()
    return ordered
```

- `saru doc List` shows the methods. One that changes the list, as `sort` and `insert` do, stands alone on a variable, and gives the changed list on where the value has no name yet, as after `filter`. In promises it always gives the list as it is then: `ensure xs == old(xs).sort()`.
- `xs.truncate(n)` leaves the first `n`, and `xs.swap(i, j)` changes the places of two. `xs.append(ys)` copies the elements of `ys`, faster than a loop, and `ys` may be a part of `xs`.
- `for` also goes through a value whose type has a method `receive` that gives an `Option`, as a channel or a connection.
- `==` compares values of any type, lists by their elements. No type can have a method `clone(self)` or `replace(self, x)` of its own: it says `implements Clone`.
- Laws go by the type, as `List.sortHas(xs, y)`, and so do those of `Map`, `Set`, `string` and `bytes`.

## Maps and sets

```python spec.sa
fn ageOf(ages: Map[string, int], name: string) -> int:
    return ages.getOr(name, 0) if name in ages else -1

fn birthday(mut ages: Map[string, int], name: string):
    require ages.getOr(name, 0) < 200
    ensure ages == old(ages).put(name, old(ages).getOr(name, 0) + 1)
```

```python code.sa
impl birthday(mut ages: Map[string, int], name: string):
    ages.put(name.clone(), ages.getOr(name, 0) + 1)

fn oldest(ages: Map[string, int]) -> int:
    ensure all(e.value <= result for e in ages)
    mut most = 0
    for i, _, age in ages:
        invariant all(e.value <= most for e in ages[:i])
        most = max(most, age)
    return most

fn addLine(mut notes: Map[string, string], name: string, line: string):
    match notes.index(name):
        case Some(at):
            mut text = notes.replaceValue(at, "")
            text.append(line)
            notes.setValue(at, text)
        case None:
            notes.put(name.clone(), line.clone())
```

- To promises, a `Map` is the list of its entries, each with `key` and `value`, and a `Set` the list of its values. So a promise says `all(e.value > 0 for e in m)`, and code `for e in m.entries()`. `==` asks for the same order too, and `m.isSame(b)` compares the entries alone.
- `m.replaceValue(at, value)` gives the value that was there, so that it can be changed without a copy and put back, as in `addLine`. `m.index(key)` says where it is.
- `m.remove(k)` puts the last entry in the place of the one that goes. `s.add(x)` and `s.remove(x)` say whether something changed.
- In braces no key can be there twice, and where keys are no literals that has to be proved. Where it cannot be known, use `put` or `Set.from(xs)`.
- `{}` could be a `Map` or a `Set`, so an empty one takes its types from its place or names them: `Set[int].new()`. A key or a value is moved in, so one that is only lent needs `clone()`.
- `sorted.Map` of `std::collections::sorted` has its keys in order.

## Several values, constants, arguments

```python spec.sa
const day = 24 * 60 * 60
const colors = ["red", "green", "blue"]
const squares: List[int] = [n * n for n in range(256)]
const usual = Limits(10, 30 * day)

type Limits(most: int, seconds: int) implements Clone

fn bounds(xs: List[int]) -> (low: int, high: int):
    require len(xs) > 0
    ensure low in xs and high in xs and all(low <= x <= high for x in xs)

fn halves(s: bytes) -> (bytes, bytes):
    ensure result.first + result.second == s
    return (s[:len(s) // 2], s[len(s) // 2:])

fn wait(limits: Limits = usual, times: int = 1) -> int:
    require 0 < times <= 10 and 0 <= limits.seconds <= 100 * day
    return limits.seconds * times

fn waitTwice() -> int:
    return wait(times = 2)
```

```python code.sa
impl bounds(xs: List[int]) -> (int, int):
    mut low = xs[0]
    mut high = xs[0]
    for i, x in xs:
        invariant low in xs and high in xs and all(low <= y <= high for y in xs[:i])
        low, high = (min(low, x), max(high, x))
    return (low, high)
```

- There are at most four values. A caller that takes nothing apart writes `bounds(xs).first`. `case (a, b):` looks at them, also within `Ok(…)`. `Result[(int, int), Problem]` can fail as a whole. A field or a parameter cannot have several types: declare a type with named fields.
- Each name in front of `=` is a new one, with `mut` ahead of it if it is to change, or a variable that changes.
- A constant is anything that promises can compute from other constants, in about a second. A type behind its name says what the value does not, as for `[]` or `None`. Code reads it as a view, so `colors.clone()` gives a list of one's own. It cannot hold a `Map` or a `Set`, whose hashes differ in each run: write a list, or make the table in a function. What is closed when it is given up, such as a file, is no constant.
- Parameters with a value stand last, and only the promise says the value.

## Failures

```python prices.sa
type Problem = Unknown | TooDear(by: int)

fn price(prices: List[int], id: int) -> Result[int, Problem]:
    ensure result is Err or result.value <= 1000
    if not 0 <= id < len(prices):
        return Err(Unknown)
    return Ok(prices[id]) if prices[id] <= 1000 else Err(TooDear(id))

fn dearer(prices: List[int], a: int, b: int) -> Result[int, Problem]:
    ensure result is Err or result.value <= 1000
    return Ok(max(try price(prices, a), try price(prices, b)))
```

- `x.value` is what `x` has where `x is Some` or `x is Ok`, and `x.why` the reason where `x is Err`.
- The `else` of a `try` also stands where an `Option` meets a `Result`: `try find(id) else Err(Missing)`.
- What a statement tries runs before the rest of it, from left to right. So `try` cannot stand where it may not run: on the right of `and` or `or`, in one side of an `if` within a statement but that of `return`, or in the condition of a loop.
- A call whose list, text or record the statement only looks at runs ahead of the rest as well. `check` refuses a statement in which two calls that do something outside of the program would so run in another order than they stand, as in `count() + len(readNames())` or `xs[next()] = read()`. Give the first one a name in a line of its own: `n = count()`, and then `n + len(readNames())`.
- `errors.Other(number)` is a failure of the system that has no name of its own. The number is that of macOS, or for a failure that only Linux has, 1000 more than its number there.
- `Void` is a type without a value to write: the success of a `Result[Void, E]` is `Ok` alone, as in `return Ok`, `case Ok:` and `r == Ok`. `try f(x)` stands alone when `f` gives one.

## Ownership

```python forest.sa
type Tree(height: int, birds: List[string])

fn tallest(forest: List[Tree]) -> Option[view Tree]:
    mut best: Option[view Tree] = None
    for tree in forest:
        if best is None or tree.height > best.value.height:
            best = Some(tree)
    return best

fn takeBirds(mut tree: Tree) -> List[string]:
    return tree.birds.replace([])
```

- `view Tree` is a view of one value, whose fields and methods work as those of the value, and `view T` serves any type. Views can be stored and returned. Where a `List[view string]` is wanted, `[p.name for p in people]` makes views of the names and copies none. The promise of such an `impl` says `Tree`, and `List[bytes]` where the `impl` takes a `List[view bytes]`.
- A view that is read out of a list, a record or a choice looks where it did before, so it stays when that goes. A view of an element, or of a part that an element owns, ends with the list.
- `from a, b` says which parameters a returned view may point into, and is needed only when there is more than one candidate.
- A call that changes an argument stands alone, as in `x = next(mut state)` or `x = try next(mut state)`.

## Order and layout

`saru fmt` puts right what is out of place and changes nothing else. It says which declaration went from which line to which. Because lines move, run it when a piece of work is done and not between edits. The order is:

1. `use` lines by the alphabet, and then each `const`.
2. In `spec.sa` types and interfaces, then each `fn`, the most important first. A `law` stands below the last declaration that it mentions, and a helper below the first that uses it.
3. In the other files the `impl` of each type and function in the order of `spec.sa`, each with its proofs and then its helpers below it.

## What no module declares

`saru doc NAME` shows what a type can do, also for `Option`, `Shared`, `Channel` and `Coroutine`. A few things are part of the language, and only this guide has them:

| | |
| --- | --- |
| types | `u8` to `u64`, `view T`, `fn(A) -> B` |
| of every value | `x.clone()`, `x.replace(y)`, and `r.with(name = y)` of a record |
| of a list | `push`, `append`, `pop`, `truncate`, `clear`, `reserve`, `swap` |
| of an `f64` | what `saru doc guide numbers` lists |
| ahead of a bracket | `len`, `range`, and `sum`, `all`, `any`, `size`, `set`, `hash`, `embed`, `old` |
