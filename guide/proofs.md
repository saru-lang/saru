# Proofs

A caller knows only what `require` and `ensure` say, not the body. The one exception is an `fn` outside of `spec.sa` that has neither and does no more than compute a value: that value is known. After a loop, its invariants, what `check` found besides them, such as ranges (see below), and the negated condition are known of the variables that it changed, and nothing else.

## Steps

```python spec.sa
fn total(xs: List[int]) -> int:
    decreases len(xs)
    if len(xs) == 0:
        return 0
    return xs[0] + total(xs[1:])

law totalOfJoined(a: List[int], b: List[int]):
    ensure total(a + b) == total(a) + total(b)
```

```python total.sa
proof totalOfJoined(a: List[int], b: List[int]):
    joined(a, b)

lemma joined(a: List[int], b: List[int]):
    ensure total(a + b) == total(a) + total(b)
    decreases len(a)
    if len(a) > 0:
        assert (a + b)[1:] == a[1:] + b
        joined(a[1:], b)

lemma totalOfThree(a: List[int], b: List[int], c: List[int]):
    ensure total(a + b + c) == total(a) + total(b) + total(c)
    pass
```

- `assert FACT` proves a step and makes it known afterwards. `assert all(P(k) for k in range(n)):` proves the claim for any one `k` with the steps in the block below it.
- `lemma name(…):` is a claim that a call `name(…)` in another proof makes known. It may call itself on a smaller case, with `decreases`, which is induction.
- A proof speaks of all values, also of numbers that no `int` holds. What a function says with `return` or `ensure result == …` is known of all of them. What else its `ensure` lines promise, such as `result > 0`, is known only of values that code can have, so a law or a lemma that calls `half(n)` may need `require 0 <= n < 1000` for it. A `note` says where that is so.
- `proof:` in code begins a block of steps, such as calls of lemmas and names for values, as `before = xs`. A `mut seen: List[int] = []` in it, changed by later blocks, follows a loop. Nothing of it is there when the program runs.
- A parameter marked `ghost`, as in `ghost disk: List[int]`, exists only in promises and proofs.
- What has no variables in it is computed: `assert 14 ^ 13 == 3` needs no steps, and neither does `f(xs)` where `xs == [1, 2, 3]` is known.
- A function that calls itself is otherwise unfolded a few times only. `assert total(xs[:i + 1]) == total(xs[:i]) + xs[i]` names the step that a proof needs.
- Two sums, or two lists made with `for`, that go over equally many elements are found equal if what they do with each is. Where the elements agree only by a step of their own, assert that for all of them first.
- What maps and sets do is known without a step: what `put` left for a key, that no other key changed, and that what was removed is gone. In a `law` or a `lemma` a `Map` can be any list of entries, so say `require Map.isUnique(m)` where it matters that each key is there once. `Map.areSame(a, b)` compares the entries without their order. In a map that was written with keys that are no literals, `Map.found(m, 0)` says where the first one is.

## Steps that check finds

**Inductions.** Where a lemma has `decreases`, does not call itself and fails without it, `check` looks for the calls that could stand at its beginning. So begin with `pass`:

```python power.sa
fn power(n: int) -> int:
    decreases n
    if n <= 0:
        return 1
    return 2 * power(n - 1)

lemma powerGrows(n: int):
    require n >= 0
    ensure power(n) > n
    decreases n
    pass
```

If it fails, write the steps that it lacks, mostly equal lists such as `(a + b)[1:] == a[1:] + b`, and the calls of itself too if it still fails: once there is one, no others are looked for.

Functions that call each other take a lemma for each, and these call each other in the same places:

```python nested.sa
type Item = Leaf | Box(items: Items)

type Items = End | Next(first: Item, rest: Items)

fn leaves(item: Item) -> int:
    decreases size(item)
    match item:
        case Leaf: return 1
        case Box(items): return leavesOf(items)

fn leavesOf(items: Items) -> int:
    decreases size(items)
    match items:
        case End: return 0
        case Next(first, rest): return leaves(first) + leavesOf(rest)

lemma leavesCount(item: Item):
    ensure leaves(item) >= 0
    decreases size(item)
    if item is Box:
        leavesOfCount(item.items)

lemma leavesOfCount(items: Items):
    ensure leavesOf(items) >= 0
    decreases size(items)
    if items is Next:
        leavesCount(items.first)
        leavesOfCount(items.rest)
```

A lemma tells of the smaller case only what it says of every one. If a function gets something else there, such as a longer text around what it reads, then the lemma speaks of any text around it: `read(before + write(x) + after, len(before))`.

**Calls of lemmas.** Where a claim fails, `check` tries it again with the lemmas of the same module, as `totalOfThree` above uses `joined`, and with each `pub law` of the modules that it uses.

- No two lemmas may prove each other, so each is used only for what comes after it. Code comes after all lemmas, and a lemma after those about the functions that its own call, whatever file they are in. Among lemmas about the same functions, one comes after those above it, or in a file whose name comes first, unless one of them calls the other.
- What it says has to tell what its parameters are, as `total(a + b)` does. One that speaks of them only by `+`, `*` or `<=` is called by hand, and so, mostly, is one whose `require` takes a proof of its own.
- A law of another module is only used if one term of it, such as `down(n)`, names all its parameters. A lemma of another module is not looked for, nor a lemma for any type `T` that nothing calls for the type at hand.

## Ranges in loops

An invariant says what a loop computes, and leaves out how large its numbers get:

```python spec.sa
type Line(price: int, count: int):
    invariant 0 <= self.price <= 1_000_000 and 0 <= self.count <= 1000

fn total(lines: List[Line]) -> int:
    require len(lines) <= 1_000_000
    return sum(line.price * line.count for line in lines)
```

```python total.sa
impl total(lines: List[Line]) -> int:
    mut out = 0
    for i, line in lines:
        invariant out == sum(x.price * x.count for x in lines[:i])
        out += line.price * line.count
    return out
```

Where a comparison of sizes fails, `check` multiplies the most that a number changes by in one round with the number of rounds. Both need a limit, from a `require` or the invariant of a type, and the message names the one that is missing. This is found only for a variable that is a number itself, not for a field such as `self.total`, and only where a fixed amount per round bounds it. Any other, such as `h < 1000` after `h = mix(h)`, takes an invariant. Where a loop multiplies, as in `out = out * 2`, an invariant with what is left to do, such as `power(n) == out * power(left)`, limits `out` once lemmas show `1 <= power(left)` and a limit of `power(n)`.

## Loops that write

`out.hasTaken(was, did, data)` says that the calls since `was`, which had the effects `did`, wrote just `data`. In a loop, `was` is `old(out)`, the value at the beginning of the function:

```python spec.sa
use std::errors
use std::io

fn joined(parts: List[bytes], n: int) -> bytes:
    decreases n
    return "" if n <= 0 or n > len(parts) else joined(parts, n - 1) + parts[n - 1]

fn writeAll[W: io.Writer](mut out: W, parts: List[bytes]) -> Result[Void, errors.Problem]:
    ensure result is Err or out.hasTaken(old(out), effects, joined(parts, len(parts)))
```

```python pieces.sa
impl writeAll[W: io.Writer](mut out: W, parts: List[bytes]) -> Result[Void, errors.Problem]:
    proof:
        out.tookNone()
    for i, part in parts:
        invariant out.hasTaken(old(out), effects, joined(parts, i))
        proof:
            before = out
            did = effects
        try out.write(part)
        proof:
            out.tookMore(old(out), before, did, joined(parts, i), effects[len(did):], part)
    return Ok
```

- `old(out)` is never the value of one round before. A name in a `proof:` block keeps that, as `before` and `did` do here, and costs nothing in the program.
- `tookNone` and `tookMore` are laws of `io.Writer`. A proof calls the laws of an interface by name, since `check` uses none by itself: one for no data, and one that joins what was written before with what is new. `check` proposes these calls, with the names that they need, for a loop that has none of them, so write the loop first and take the edit. An interface of your own gets the same if its laws say what holds after one more step. `io.Reader` has `gaveNone` and `gaveMore` for reading.

## When a claim fails without a counterexample

With `too weak`, no proof exists. A proof knows of a call only what the function promises, and `check` found an answer that the promise allows and that makes the claim false:

```python spec.sa
fn half(n: int) -> int:
    require 0 <= n <= 100
    ensure 0 <= result <= n

law halfOfTen():
    ensure half(10) == 5
```

```python half.sa
impl half(n: int) -> int:
    return n // 2

proof halfOfTen():
    pass
```

```text
half.sa:4:1: unproved: cannot prove that a check of spec halfOfTen (spec.sa:6:21)
  goal: half(10) == 5
  too weak: half(10) may give 3 by what half promises, and then the check at spec.sa:6:21 fails, which is half(10) == 5. No proof can show this before spec.sa:1 says more of half. That is for whoever writes the spec, since no impl and no proof can make up for it
```

For a helper outside of `spec.sa`, add to its `ensure` lines what the message shows to be missing. In all other cases:

1. Read the goal, the `note` below it, which is what the library says of the promise, and the facts of `check --json`. Of a loop the note says what `check` found, and a fact that is missing there is an invariant. A `…` stands for the inner parts of a value that is too long to show. Claims that wait for others that failed are only counted.
2. Work on one function with `check --only FUNCTION DIR`. It takes the lemmas and promises that the proof rests on at their word and names them. Add an `assert` for each step that you would write on paper, and see which fails first.
3. If a step needs induction, write a lemma.
4. A search ends after a number of steps that is the same on every machine, for each claim and for all claims of a function together. `within the limit of steps` says that a claim may be true, but that its proof is too long to find. A note below it names the functions that the search unfolded most. Move the step into a lemma first: its proof sees only what it requires, and neither the other facts nor what the values in the function are made of, such as a heap. An `assert` on the way to the claim also makes two short proofs of it.
5. If the proofs of a function `need more than one check can spend`, move a part of it into a function or a lemma of its own, first the claim that the message names. A function with many branches splits best along the functions of its promise. Each path is proved apart, so paths multiply.
6. A loop that goes through a list is easiest to follow with an invariant that joins what is done and what is left: `f(xs) == done + f(xs[i:])`.
