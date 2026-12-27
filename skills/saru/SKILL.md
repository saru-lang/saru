---
name: saru
description: Write, change, prove, run or review programs in the Saru language, whose files end in .sa. Use it when a repository has .sa files or a saru.toml, when the saru command reports a claim that is not proved, or when somebody asks for a program whose behavior is proved.
---

# Saru

A program in Saru says what must be true and how to compute it. `saru check` proves that the second does the first for every input, so there are no tests to write. A person reads and approves the promises. The code and the proofs are the agent's.

A directory is a module. Its file `spec.sa` holds the promises. All its other files hold the code that keeps them and the proofs that it does, in any number and under any names, so a file that grows is split by subject, and a module that grows becomes several directories. A directory with a file `main.sa` is a [program](references/programs.md#programs), which begins at the `main` of that file.

`use stock` makes the names of `stock/` available as `stock.NAME`, `use std::uuid` does the same for the standard library, and `use toml` for a package named in `saru.toml`. `use std::net::url as address` gives a module another name, which it needs where two end alike. `::` stands in `use` lines and where a command takes a module. Code writes a dot: `uuid.parse(s)`.

A failed claim is settled in the code or the proof. When the promise itself is wrong or cannot be kept, say so to the person it belongs to, because a weaker promise is proved more easily and says less.

| When | Read |
| --- | --- |
| A claim is not proved, or a proof needs a lemma | [proofs](references/proofs.md) |
| A type needs methods, operators such as `+`, an invariant or another way of storing it, code is for any type, values of different types stand in one list, or a function is given to another one or kept, as the key to sort by or the handler of a route | [types](references/types.md) |
| Values of a program's own types come from or go to JSON, XML, a database, the arguments or a person, or a package has a format of its own | [formats](references/formats.md) |
| Code uses floats, unsigned numbers or bits | [numbers](references/numbers.md) |
| Something runs beside the rest, waits without holding it up, splits its work among the processors, or sends messages to it; many own one large value, or it is replaced while they read it | [coroutines](references/coroutines.md) |
| The result is a command, a program that uses files or the network, a server, or a package for others | [programs](references/programs.md) |

`saru doc DIR` lists what a module offers to others, and `saru doc std::uuid` does so for one of the library, whose modules `std/README.md` in the repository of Saru lists. [The grammar](references/grammar.md) has every form that a file can take.

## The words of a declaration

| In `spec.sa` | In the other files |
| --- | --- |
| `fn` says what a function gives | `impl` with the same name computes it, and `fn` is a function that only this module knows |
| `type` says what a value is | `impl` with the same name says how it is stored, and has the methods |
| `law` states what holds for all inputs | `proof` with the same name proves it, and `lemma` is a claim that only other proofs use |

`const`, `interface` and `type` may stand in every file. `impl`, `proof` and `lemma` in `spec.sa` are errors.

## What other modules can use

A name belongs to its module. `pub` before a declaration gives it to others, and stands where they find what they use:

| What | Where `pub` stands | Who can use it |
| --- | --- | --- |
| a function that code can call | `pub impl` | code, with the types of the `impl` and the `require` and `ensure` of the promise. Promises and proofs can use the `fn` if the promise says its answer |
| an idea, which only promises and proofs speak of | `pub fn` in `spec.sa` | promises and proofs |
| a type that is stored as it is declared, a constant, an interface, a law | before the declaration in `spec.sa` | all |
| a type that is stored in another way | `pub impl` of the type | all |

```python
pub impl half(n: int) -> int
```

- A `pub impl` without a body runs what its promise says. It takes the place of the one line that would repeat it, and is refused where code cannot run the promise. An `fn` that only its own module uses runs without any `impl`.
- A `pub impl` needs a promise in `spec.sa`. That one has no `pub` of its own, so there is one place to look for what code can call.
- What is given to others speaks only of types that they can know, and its `require` of functions that they can know.
- A reader of a promise sees the names of its module that have no `pub`, and a proof can unfold them, but nobody outside can write them.
- The fields of a type that is stored as it is declared can be read by all who know the type. Those of an `impl` belong to the module, except where `pub` stands before one.
- A module below a directory named `internal` is for its own package only.

A promise can use only names that a `spec.sa` declares, so nothing that it says depends on the other files.

## Order and layout

Every file has one order and one layout, so that a reader finds a declaration without a search, and the code in the order of the promises. They change nothing for the compiler. Write in this order from the start. `saru fmt` puts right what is out of place, and says which declaration went from which line to which. Because lines move, run it once when a piece of work is done, and not between edits.

| `spec.sa` | The other files |
| --- | --- |
| 1. `use`, by the alphabet | 1. `use`, by the alphabet |
| 2. `const` | 2. `const` |
| 3. `type` and `interface` | 3. `type` and `impl` of a type: fields, invariants, the methods that `spec.sa` has, then the others |
| 4. each `fn` that is no helper, the most important first | 4. each `impl`, in the order of `spec.sa` |

The rest stands with what it belongs to:

- A `law` stands below the last declaration that it mentions, so everything it speaks of has been read by then. This may be a type, which a law also mentions by a constructor. A `const` does not count, and a law that mentions nothing else of its file stands below the last function. Its `proof` stands below the code of that same declaration.
- A helper stands below the first declaration that uses it, after the laws or proofs of that one. In `spec.sa` it is an `fn` without `pub` and without an `impl` that another one uses, unless nothing in the module has `pub`; elsewhere it is an `fn` or a `lemma`. Several of them stand in the order in which they are mentioned, each with its own helpers below it. The first that uses a helper may be a law or a proof. What nothing in the file uses stands at the end.
- Write no comments. What one would say is a promise in `spec.sa` or a better name. The only reason for one is a promise that Saru cannot express yet: it stands in `spec.sa` and says what is missing.
- A comment stands directly above what it explains, and moves with it. A comment with an empty line below it, as a heading has, moves with the next declaration. Those at the head of the file stay there.

A line has up to 100 columns, not counting a comment at its end, and what fits on one line is on one line. A longer one is broken at its outermost operators, each of which begins a line, or inside its largest brackets:

```python
    return first + second + third == limit and all(0 <= x <= limit for x in book)
        or first == second and second == third
    return Outcome(
        shop.with(shelves = map.put(shop.shelves, id, stock.Product(price, count, 0))), Ok(Stocked)
    )
```

Elements that do not fit on the one line inside the brackets get a line each, and numbers alone form a table. One empty line stands between declarations. Lines of `use`, `const` and fields, and those within a body, are grouped by empty lines as the author likes.

## Promises

```python
const limit = 1000                          # a constant

type Account(id: int, balance: int)         # a record
type Payment = Cash | Card(number: int)     # a choice; each case may have fields
type Entry[K, V](key: K, value: V)          # a type for any K and V
type Table[K, V] = List[Entry[K, V]]        # another name for a type

fn total(book: List[Account]) -> int:
    return sum(a.balance for a in book)

fn rich(book: List[Account], least: int) -> List[Account]:
    return [a for a in book if a.balance >= least]

fn power(n: int) -> int:
    decreases n                             # needed when it calls itself
    ensure result >= 1                      # optional: true of every result
    if n <= 0:
        return 1
    return 2 * power(n - 1)

fn sumAll(xs: List[int]) -> int:            # says the answer
    require len(xs) < limit and all(0 <= x <= limit for x in xs)
    return sum(x for x in xs)

fn largest(xs: List[int]) -> int:           # judges an answer
    require len(xs) > 0
    ensure all(x <= result for x in xs) and result in xs

fn addAll(mut xs: List[int], more: List[int]):   # changes what it is given
    ensure xs == old(xs) + more

law joiningAdds(a: List[Account], b: List[Account]):   # true for all inputs
    both = a + b
    ensure total(both) == total(a) + total(b)
```

Whatever a promise allows, some code will do, so it has to exclude each result that would be wrong. The same goes for what a function does outside of the program: [effects](references/programs.md#what-a-call-did-outside) tells how often a connection was opened and what was sent.

- Types are `int`, `f64`, `bool`, `string`, `char`, `bytes`, `List[T]` and declared types. A type may contain itself, in a list or directly as in `Neg(of: Term)`, and such a part lies in memory of its own.
- In promises and proofs an `int` has no bounds.
- `bytes` and `List[int]` are two types, in promises as in code, though an element of `bytes` is an `int` in promises. `[1, 2]` is what its place asks for, which a name says with its type: `head: bytes = [1, 2]`. Where one is meant as the other, write `[c for c in s]`.
- A body is a series of `name = value`, `if` and [`match`](#cases). Every path ends in `return`. Loops are written as `sum`, `all`, `any` or a list with `for`, as in `[x * 2 for x in xs if x > 0]`, each with an optional `if`, over a list or `range(a, b)`. Anything else is recursion. A function that calls itself in such a loop, as one that adds up a tree does, has `decreases size(x)`.
- Expressions: `+ - * // %`, the operations on bits `& | ^ << >>`, comparisons that may be chained, `and or not`, `p implies q`, `x in xs`, `a if c else b`, `x is Card`, `x is not None`, `r.field`, `r.with(field = v)`, `xs[i]`, `xs[a:b]`, `xs + ys`, `[a, b]`, `len(xs)`, `set(xs, i, v)`, `"text"` and `'c'`. `x.clone()` is `x` itself there, so a function whose code needs the copy can still be used in promises and proofs. What code cannot copy, such as an end of a channel, has no `clone()` there either.
- An operator between values of declared types is a call of a method, in promises and code alike. `a + b` is `plus` of the type of `a`, or of `b` where `a` is a number, and `a < b` is `before`. [The table](references/types.md#operators) has all of them, and `saru doc` shows which ones a type has.
- `f"order {id} costs {total}"` is a `string` with values in it, or `bytes` where these are wanted. The values are whole numbers, strings, `char`, `bool`, `time.Time`, `time.Duration` and what [implements `Written`](references/types.md#values-in-a-text). `bytes` stand only in one that is `bytes` itself. It means the same in promises and in code. A `{` of the text itself is written `{{`. A float has no one way to be written, so write `x.text()`, the shortest that reads back as `x`, or `x.formatFixed(2)`.
- Numbers may be written as `1_000_000`, `0xff`, `0b101` or, to the base 8, `0o644`, and a byte in a text as `\xff`. As in Python, `&`, `^` and `|` bind less than a shift, a shift less than `+`, and all of them more than a comparison. They are defined for every integer, one below zero having ones without end at its left.
- A name ends with the block that it is made in. A value that depends on a condition is `x = a if c else b`.
- A name that nothing reads is an error, in code too, because it is often a misspelled one. `_` stands for a value that is not wanted: `_ = f(x)`, `for _ in range(n)`, `case Some(_)`.
- `fn bounds(xs: List[int]) -> (low: int, high: int)` gives [several values](#several-results).
- Arguments can be named after those without a name, in any order: `area(3, high = 4)`, `Order(id = 1, paid = true)`. The names are those of the promise.
- `decreases` gives one or more numbers, compared in order, that get smaller with each recursive call and are not negative. `size(x)` is larger than `size` of any part of `x`. A function of `spec.sa` has to end for every input, so `require` does not count there: a call with `xs[n - 1]` stands behind `if n <= 0 or n > len(xs)`, also when `require n <= len(xs)` is there.
- A list read outside its range has no defined value, so no proof can rest on it. The bounds of a slice stop at the ends of the list.
- Promises and proofs can speak of what a function gives by its name, for every input. Of one that says its answer they know this answer and what its `ensure` adds. Of one that only judges, they know what `ensure` says, and that it gives the same whenever it is given the same. So its `impl` cannot depend on anything else, such as the system or chance, and its parameters cannot be maps or other values that may be equal and yet be stored in different ways.
- `p implies q` is `not p or q`. It binds less than `or`, and reads from the right, so `p implies q implies r` needs both `p` and `q` for `r`.
- `require` says for which inputs the code has to work, and `ensure` what is true of the result for these, in whichever order they stand. A `require` that no input meets is an error. What is true for every input is a `law`.
- `opaque fn` hides how a function says its answer: outside of its module it is known by its `ensure` lines and [its laws](references/types.md#laws-for-a-function) alone. The same word ahead of an `fn` in the other files hides its code from whatever calls it. This keeps proofs short where the way is long, as in a table or a faster variant, and what is true of the result is all that matters.

A function that says its answer needs an `impl` if there is a faster way than the one it is written in, such as a loop in place of recursion. The compiler says when it cannot turn the promise itself into code.

## Text

```python
fn initial(name: string) -> Option[char]:
    return Some(name.chars()[0]) if len(name.chars()) > 0 else None

fn parsed(line: bytes) -> Option[string]:       # what comes from outside is bytes
    text = try string.from(line)
    return Some(f"read {text}, {text.countChars()} characters")
```

- A `string` is always valid UTF-8, and a `char` is one Unicode scalar value. What a person sees as one sign can be several, such as a letter and its accent.
- What stands for text is a `string`. Files and their names, the arguments of a program and what a connection brings are `bytes`, because nothing promises that they are valid. The standard library gives and takes strings for text and `bytes` for the rest, and `saru doc` shows which. `log.print` takes a string, so what comes from outside stands in it as `path.quote()`.
- A literal is what its place wants: `"a"` a `string` or `bytes`, and `'a'` a `char` or a number. `x = "a"` is a `string`. `x: bytes = "a"` says otherwise, and `"\xff"` is never a `string`.
- A `string` can be given where `bytes` are wanted, at no cost, and `string.from(b)` gives an `Option[string]` of `bytes`. This holds for one value and not within another: a `List[string]` is no `List[bytes]`.
- `s[i]`, `s[a:b]` and `len(s)` are refused, because a character takes 1 to 4 bytes. `s.countBytes()` and `s.countChars()` are the two lengths. `for c in s` goes over the characters, `for i, c in s` counts them too, and invariants speak of them as `s.chars()[:i]`. For work byte by byte, name the bytes: `b: view bytes = s`.
- Code builds one with `+`, `f"…"`, or `append`, `push` of a `char` and `appendInt` on a `mut` one. `==` and `<` compare. `c.code` is the number of a `char`, and `char.from(n)` gives an `Option[char]`. `c.isLetter()`, `c.isDigit()` and `c.toLower()` know all of Unicode, and so do `s.toLower()`, `s.toUpper()` and `s.isSameIgnoringCase(t)`.
- `s.split(", ")`, `string.join(parts, ", ")`, `s.cut(":")` with what is `before` and `after`, `s.replace(a, b)`, `s.cutLast(":")`, `s.splitAtMost(",", 2)`, `s.trim()`, `trimStart`, `trimEnd`, `trimPrefix`, `trimSuffix`, `words()`, `lines()`, `s.repeat(3)`, `s.padStart(8)` and `padEnd(8, '.')`, `toLowerAscii` and `toUpperAscii` give strings, so nothing is left to show. `s.contains("x")`, `startsWith`, `endsWith`, `countOf` and `isSameIgnoringAsciiCase` ask about one. What has `Ascii` in its name leaves all letters but those of ASCII as they are, and names of headers, hosts and the like are compared by it. White space is what Unicode says it is for a string, and that of ASCII for `bytes`, in `trim`, `trimStart`, `trimEnd` and `words`. `bytes` have the same methods but for `padStart` and `padEnd`, and those that speak of places, such as `b.find("x")`, which `saru doc bytes` shows; those of a string are at `s.bytes.find("x")`. `b.quote()` shows any `bytes` as text, with `\xff` for what is none. A regular expression searches any `bytes`, and its `replace` and `split` take a string and give strings.
- Promises know a string by `s.bytes`. That these are valid is known wherever code has the string. `string.isText(b)` says it of any `bytes`, and where that is proved, `string.fromValid(b)` makes a string without a test, as `char.fromValid(n)` does where `bytes.isCode(n)` is. A `law` for all strings that needs it says `require string.isText(s.bytes)`. The laws about it go by the type too, such as `string.joinedIsText(a, b)`, and `saru doc string` shows them.

## Maps and sets

`Map[K, V]` and `Set[T]` need no `use` line:

```python
fn ageOf(ages: Map[string, int], name: string) -> int:
    ensure result == (ages.getOr(name, 0) if name in ages else -1)

impl listed(ages: Map[string, int]) -> string:
    mut out: string = ""
    for name, age in ages:
        out.append(f"{name}: {age}\n")
    return out

ages = {"ann": 30, "bob": 25}
seen = {1, 2, 3}
mut counts: Map[bytes, int] = Map.new()
```

- `{}` could be either, so the empty ones are `Map.new()` and `Set.new()`. Their types come from the place, or stand in brackets: `Set[int].new()`.
- No key can be there twice in braces. Where a key is no literal, that has to be proved, as `a != b` for `{a: 1, b: 2}`. Where it cannot be known, use `put`, or `Set.from(xs)`, which has each value of a list once. A key or a value is moved in, as into a list, so one that is only lent needs `clone()`.
- `k in m`, `x in s` and `len(m)` work in code and in promises. There is no `m[k]`, because `k` may be missing: `m.get(k)` gives an `Option` of the value, which code looks at in its place, `m.getOr(k, missing)` says what it gives for a key that is not there, and `m.index(k)` gives an `Option` of the place.
- `m.put(k, v)` and `m.remove(k)` change a `mut` map. In promises they give the map as it is then: `ensure m == old(m).put(k, v)`. `s.add(x)` and `s.remove(x)` say whether something changed. `saru doc DIR std::builtin::map` has the rest.
- A loop goes in the order in which the keys were first put, but `remove` puts the last one in the place of the one that goes. `for i, k, v in m` and `for i, x in s` have the place too, which invariants need, as in `invariant all(e.value <= most for e in m[:i])`. The map cannot change in the loop.
- To promises, a `Map` is the list of its entries, each with `key` and `value`, and a `Set` the list of its values. `==` asks for the same order too, and `m.isSame(b)` compares the entries alone.
- `sorted.Map` of `std::collections::sorted` has its keys in order, with the same methods, `in`, `len` and loops. Its entries are `sorted.Entry`. A loop goes over a `deque.Deque` as well.
- Laws and other names go by the type, such as `Map.putGives(m, k, v, other, missing)`, `Map.Entry` and `Map.isUnique(m)`.

## Code

```python
impl sumAll(xs: List[int]) -> int:
    mut n = 0
    for i in range(len(xs)):
        invariant n == sum(x for x in xs[:i])
        n += xs[i]
    return n

impl largest(xs: List[int]) -> int:
    mut m = xs[0]
    for i in range(1, len(xs)):
        invariant all(x <= m for x in xs[:i]) and m in xs
        if xs[i] > m:
            m = xs[i]
    return m

impl addAll(mut xs: List[int], more: List[int]):
    xs.append(more)

proof joiningAdds(a: List[Account], b: List[Account]):
    pass
```

- An `impl` has the parameters of its `fn`, by the same names. It takes the `require` and `ensure` from there and has to work for all that they allow, so it cannot add a `require`, and where it stores a parameter as `u32`, the promise has a `require` that keeps the number in that range. A `fn` that gives a new version of its input can have an `impl` that returns nothing and changes that parameter, marked `mut`.
- `name = value` names a value for good, and `mut name = value` makes a variable, which `=`, `+=`, `-=`, `*=`, `//=` and `%=` change. The other statements are `if`, `elif` and `else`, `while` with `decreases` and the loops with `for`, both with `invariant` lines ahead of what they do, `break`, `continue`, `match`, `return`, `pass` and calls.
- `for i in range(a, b)` counts, `for x in xs` goes over the elements of a list, [and of a map or a set](#maps-and-sets), and `for i, x in xs` has the index too, which the invariants need: `invariant n == count(xs[:i])`. An element is seen in its place and not copied, so the list cannot change in the loop. One that changes it goes over the indexes.
- `x in xs`, `all`, `any` and a list with `for` run as they are written, over a list or a range, and mean what they do in promises. `sum` and `+` for lists belong to promises and proofs: code adds in a loop, where [limits of the parts and of their number](references/proofs.md#ranges-in-loops) show that no sum gets too large, and joins with `append` or `f"{a}{b}"`. Strings have `+` in both.
- A loop `while true:` needs no `decreases` if it waits in its turns for something outside of the program, another coroutine, or a type that is not known, because nobody can show that this comes. It ends by `break` or `return`. Its `invariant` lines hold as in any loop. `check` names each promised function that may wait in such a loop for ever, because what it promises may then never come. One that surely never returns has to promise `ensure false`.
- An `int` is stored in 64 bits. Arithmetic must be proved to stay within them, and divisors to be above 0. `//` rounds down and `%` is never negative, so `-7 // 2` is -4 and `-7 % 2` is 1. `bytes` hold `u8`; the other stored sizes are in [numbers](references/numbers.md).
- `int.parse(s)` and `f64.parse(s)` read a number, with an `Err(int.TooLarge)` or `Err(int.NotNumber)`, `bool.parse(s)` reads `true` and `false`, with an `Err(bool.NotBool)`, and `n.format(base = 16)` writes one. Promises speak of the digits as `n.decimal()`, which are `bytes`.
- `==` compares values of any type, lists by their elements.
- `xs.sort()`, `xs.index(x)`, `xs.insert(0, x)`, `people.filter(fn(p) = p.age > 17)` and the other methods of a list need no `use` line, and `bytes` have them too. `saru doc List` shows them all. One that changes the list, as `sort`, `replaceRange` and `removeRepeats` do, stands alone on a variable, and `ys = xs.clone().sort()` leaves `xs` as it is. On a value that has no name yet it gives the value on, so `people.filter(f).sortBy(g).map(h)` is code as well. In promises it always gives the list as it is then: `ensure xs == old(xs).sort()`. Laws go by the type: `List.sortHas(xs, y)`.
- Lists have `push`, `append`, `pop`, `truncate`, `clear` and `reserve`, and `xs.swap(i, j)`, which exchanges two elements of any type. `xs.append(ys)` copies the elements of `ys`, all at once where they hold no memory of their own, so it is faster than a loop that pushes them. They may be a part of `xs` itself, as in `xs.append(xs[a:b])`. `xs.truncate(n)` leaves the first `n` elements. Any place has `clone()`, which copies what is there, also behind a view, and `replace(x)`, which gives the old value and leaves `x`. They mean this for every type, so no type can have a method `clone(self)` or `replace(self, x)` of its own.

## Cases

`match` looks at what a value is, in promises, code and proofs alike:

```python
fn cost(p: Payment, day: Option[int]) -> int:
    fee = match p:
        case Cash: 0
        case Card(1 | 2): 5
        case Card(n) if n > 1000: 10
        case _: 7
    match day:
        case Some(0): return fee
        case Some(d): return fee + d
        case None:
            return fee + 100
```

- A pattern is a constructor with a pattern for each field, a whole number, a text, `true` or `false`, a new name for whatever is there, `_`, or several of them with `|`, which then all give the same names. A name is never compared with: that is `case n if n == limit`.
- The first case that fits is taken. All together have to cover every value, and a case that nothing is left for is an error.
- What a case does stands in a block, or behind the colon if it is one statement without a block of its own.
- With `=` or `return` ahead, each case gives a value. Behind `=`, a case can have `return` instead, which leaves the function: `case None: return 0`.
- `match move x:` moves the parts out of `x` in place of looking at them.

## Several results

```python
fn bounds(xs: List[int]) -> (low: int, high: int):
    require len(xs) > 0
    ensure low in xs and high in xs and all(low <= x <= high for x in xs)

fn spread(xs: List[int]) -> int:
    require len(xs) > 0 and all(0 <= x <= 1000 for x in xs)
    low, high = bounds(xs)
    return high - low

fn halves(s: bytes) -> (bytes, bytes):
    ensure result.first + result.second == s
    return (s[:len(s) // 2], s[len(s) // 2:])
```

- The names behind the arrow are for the `ensure` lines. An `impl` need not repeat them. A caller that takes nothing apart, such as another promise, writes `bounds(xs).first`, and so on up to `fourth`, for there are at most four.
- `(a, b)` makes several values, and `case (a, b):` looks at them, also within `Ok(...)`. `Result[(int, int), Problem]` can fail as a whole, and `low, high = try safe(xs)` names what went well.
- Each name in front of `=` is a new one, with `mut` ahead of it if it is to change, or a variable that is there and changes, as both do in `a, b = (b, a)`. `_` leaves one out. The values move to their names, so they can be views or own memory.
- The type of a field or a parameter cannot be several types. A type with named fields says what each value is wherever it is kept.

## Constants and parameters with a value

```python
const day = 24 * 60 * 60
const colors = ["red", "green", "blue"]
const squares: List[int] = [n * n for n in range(256)]
const usual = Limits(10, 30 * day)

type Limits(most: int, seconds: int)

fn connect(host: bytes, port: int = 5432, limits: Limits = usual) -> int:
    require 0 < port < 65536
    ensure 0 <= result < 100

fn both(host: bytes) -> int:
    return connect(host) + connect(host, limits = Limits(1, day))
```

- A constant is a number, a text, a list, a record or a case, and anything that promises can compute from these with functions, operators and other constants. A type behind its name says what the value does not, as for `[]`, `None` or a `List[u32]`.
- A list, a text or a value that has one lies in the program once. Code reads it as a view, so `colors.clone()` gives a list to change or to own. A table that a function computes belongs in a constant: it is worked out when the program is built, for which there is about a second. What is closed or counted when it is given up, such as a file or a `Share`, is no constant.
- A proof knows of a constant what it knows of a function that gives its value.
- `port: int = 5432` in the promise of a function lets a call leave `port` out. Such parameters stand last, and the value is that of a constant. The `impl` does not repeat it. For a method that an interface asks for, the interface says it, and no type that implements the interface does.

## Failures

What may fail gives a `Result`, and what may not be there an `Option`. The language has both, and `Void` for a `Result` that has no value to give:

```python
type Option[T] = Some(value: T) | None
type Result[T, E] = Ok(value: T) | Err(why: E)
type Void
```

A module declares a type with a case for each way in which it can fail, and gives it for `E`. `try` gives the value of an `Ok` or a `Some`. Otherwise it returns the `Err` or the `None` from the function at hand:

```python
type Problem = Unknown | TooDear(by: int)

fn price(prices: List[int], id: int) -> Result[int, Problem]:
    ensure result is Err or result.value <= 1000
    if not 0 <= id < len(prices):
        return Err(Unknown)
    return Ok(prices[id]) if prices[id] <= 1000 else Err(TooDear(prices[id] - 1000))

fn dearer(prices: List[int], a: int, b: int) -> Result[int, Problem]:
    ensure result is Err or result.value <= 1000
    first = try price(prices, a)
    second = try price(prices, b)
    return Ok(first if first > second else second)

fn shown(prices: List[int], id: int) -> int:
    match price(prices, id):
        case Ok(value): return value
        case Err(Unknown): return 0
        case Err(_): return 1000
```

- `x.value` and `x.why` can be read where it is known which case `x` is, as after `if x is None: return`. This holds for the fields of every choice.
- `try` hands on failures of one type only. Where the caller's type is another, or an `Option` meets a `Result`, `else` says what to return in place of the failure: `data = try find(id) else Err(Missing)`, or `try read(path) else why: Err(Unreadable(why))` where the failure itself is of use.
- Everything that a statement tries runs before the rest of it, from left to right. `try` stands in the body of a `fn` or an `impl`, where it runs exactly once, so not on the right of `and` or `or`, in one side of an `if` within a statement, or in the condition of a loop.
- `return` with `if` and `else` runs only the side that it gives, and `try` may stand in it.
- The success of a `Result[Void, E]` is `Ok` alone, as in `return Ok`, `case Ok:` and `r == Ok`.
- A call whose result is dropped is an error. `try f(x)` stands alone when it gives a `Result[Void, E]`.
- What the system answers is an `errors.Problem` of `std::errors`, such as `NotFound` or `Refused`, for files and connections alike.

A number such as -1 never stands for a failure or for nothing, because it can be mistaken for a value. A type of one's own is right where the cases are answers, such as that a parser needs more input. A `Result` and `try` cost what a `match` written by hand does.

## Ownership and views

A value that holds a list has one owner and is freed when its owner goes out of scope. There is no garbage collector and nothing to free by hand.

A parameter is lent for reading unless it says otherwise. The caller writes `mut` too, so that a reader sees what a call can change.

| Parameter | Call | What it means |
| --- | --- | --- |
| `xs: List[int]` | `f(xs)` | reads, and also takes a view |
| `mut xs: List[int]` | `f(mut xs)` | changes the caller's value |
| `move xs: List[int]` | `f(xs)` | becomes the owner |

`move` is about memory, so an `impl` says it and the promise does not.

```python
fn shorter(a: bytes, b: bytes) -> view bytes from a, b:
    ensure len(result) <= len(a) and len(result) <= len(b)
    if len(a) < len(b):
        return a
    return b
```

- `xs[a:b]` is a view and copies nothing. `view Tree` is a view of one value of a declared type, whose fields, methods and `match` work as those of the value do, and in generic code `view T` serves any type. Views can be stored and returned, as in `Option[view Tree]` or `List[view Tree]`. The promise of such an `impl` says `Tree`. Using one after what it points into has changed or is gone is an error when compiling.
- `from a, b` says which parameters a returned view may point into. It is needed only when there is more than one candidate.
- A part cannot be moved out of its owner. A function that finds one returns a view of it; to own it, use `replace`, `pop` or `clone`.
- A call that changes an argument stands alone, as in `x = next(mut state)` or `x = try next(mut state)`.

## Commands

| Command | What it does |
| --- | --- |
| `saru check DIR` | Proves the package, and lists as `style` what makes its code hard to read. `--json` gives the goal, the known facts and a counterexample of each failure. `--strict` also fails if there is such a line, as a repository's CI needs it |
| `saru check --only FUNCTION DIR` | Proves one function; `--quick` gives up early on claims that are hard |
| `saru doc DIR [MODULE]` | Lists what others can use of the package, or of a module that a `use` line of it names: the types that code takes and gives, what is required and promised, the laws, and which functions may give something else each time |
| `saru fmt DIR` | Gives the files their order and layout, and writes what older versions of Saru wrote in another way as it is written now. `--check` changes nothing, and fails if something is out of place, as a repository's CI needs it |
| `saru run DIR ARGUMENTS` | Proves the program, then runs it. Without a `main.sa`, a function of `spec.sa` is named after `DIR`, here and below |
| `saru build -o FILE DIR` | Proves, then writes an executable |
| `saru run --without all DIR ARGUMENTS` | Runs without optimizations. A result that is wrong only without this flag shows a mistake of the compiler, to be reported. `build` takes the flag too |
| `saru perf DIR ARGUMENTS` | Proves, then shows which lines take the time |
| `saru add PACKAGE` | Lets the package in the current directory use another one. This, `remove`, `update` and `pkg deps` are described in [programs.md](references/programs.md#packages) |

The work is done when `fmt` has run and `check` ends with `0 failed`. Below that it may list functions as `unsaid`: no promise mentions their result, a parameter that they change, or their `effects`, so any code at all would pass there. Say what is meant, or tell the person whom the promise belongs to that only a test covers it. A line with `style` says what to change in the code: a name, a function that is too long, or steps too deep within each other. No setting or comment turns one off.
