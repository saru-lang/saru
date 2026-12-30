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

- `assert FACT` proves a step and makes it known afterwards. `assert all(P(k) for k in range(n)):` proves the claim for any one `k` with the steps in the block below it. With `… for k in range(n) if C(k)`, the block begins with `C(k)` known and has to show only `P(k)`, and afterwards `P(k)` is known where `C(k)` holds.
- `lemma name(…):` is a claim that a call `name(…)` in another proof makes known. It may call itself on a smaller case, with `decreases`, which is induction.
- Among the claims of a law, a lemma or a `fn`, `rest = xs[1:]` gives a value a name for the claims behind it and for the body, as `now` does in `stock` below. Whoever calls it knows the claims with the value in place, and an `impl` or a `proof` elsewhere does not know the name. A name for something at the end, such as `result` or a `mut` parameter without `old`, has only `ensure` lines behind it.
- A proof speaks of all values, also of numbers that no `int` holds. What a function says with `return` or `ensure result == …` is known of all of them. What else its `ensure` lines promise, such as `result > 0`, is known only of values that code can have, so a law or a lemma that calls `half(n)` may need `require 0 <= n < 1000` for it. A `note` says where that is so.
- `proof:` in code begins a block of steps, such as calls of lemmas and names for values, as `before = xs`. A `mut seen: List[int] = []` in it, changed by later blocks, follows a loop. Nothing of it is there when the program runs.
- What moved can still be spoken of as it was. In `case Fork(kids, name):` of a `match move tree:`, `tree == Fork(kids, name)` is known. If `kids` changes there, `was = kids` in a `proof:` block ahead of that keeps the old one.
- A parameter marked `ghost`, as in `ghost disk: List[int]`, exists only in promises and proofs.
- What has no variables in it is computed: `assert 14 ^ 13 == 3` needs no steps, and neither does `f(xs)` where `xs == [1, 2, 3]` is known.
- A function that calls itself is otherwise unfolded a few times only. `assert total(xs[:i + 1]) == total(xs[:i]) + xs[i]` names the step that a proof needs.
- Two sums, two lists made with `for`, or the lengths of such lists are equal by rule 9 below, if they go over equally many elements. Where the elements agree only by a step of their own, assert that for all of them first, as `assert all(rows[k].tally == counted(names[k]) for k in range(len(rows))):` ahead of a claim about `sum(row.tally.points for row in rows)`.
- What maps and sets do is known without a step: what `put` left for a key, that no other key changed, and that what was removed is gone. In a `law` or a `lemma` a `Map` can be any list of entries, so say `require Map.isUnique(m)` where it matters that each key is there once. `Map.areSame(a, b)` compares the entries without their order. In a map that was written with keys that are no literals, `Map.found(m, 0)` says where the first one is.

## Steps that always pass

`check` first decides each claim by the rules below, before it searches. A step that keeps to them passes at once, whatever its names are, however long the proof is and whatever else is known. It may use all that is known at its line. Only where that is hundreds of facts can it be too much, and then the search takes over, and at last the rules once more with only what is known of the values in the claim. `check` names the functions that needed one, the costliest first, and `check --json` lists each of their claims under `searched`: those may fail after a change elsewhere, until their steps are written. The message then says what the search went by.

1. **A call stands for what it returns, once.** That goes for each call in the claim, and for each known fact that is a call or is made of calls with `and`, `or` and `not`. The calls inside of what it returns stay as they are: a known `canJoin(l, r)` that returns `isSound(l) and isSound(r)` says no more than these two, and `assert isSound(l)` opens the next one.
2. **Equals take each other's place**, also within calls, values and lists, and along a chain `a == b == c`.
3. **Linear arithmetic**, with `//` and `%` by a number: sums, multiples by a number, and comparisons of them. What is less than such a multiple stays apart from it, so `9 * row + column` tells both, and `max(x, 1)` is `x` where `x >= 1`.
4. **The only case left.** Of `if`, `match` and a known `or`, the case that remains when all others are ruled out.
5. **A claim in parts.** Each side of an `and`, both directions of an equality of truths, and each case where one side of the claim is an `if` or a `match`.
6. **Induction** by a call of the lemma itself for something smaller, below `decreases`.
7. **For all**, proved for any one with a block below `assert all(…):`. A known `all(…)` holds for each term that the claim or a known fact names, and `any(…)` is shown by one that they name, and for each number of a range of at most 16 whose ends are known, also where a variable is one of these.
8. **Lists** are equal if they are joined from the same pieces, as `(a + b)[1:]` and `a[1:] + b`, where it is known in which piece each cut is, or if the same places are replaced, in any order.
9. **What goes through a list** goes through its pieces: `sum`, `all`, `any`, `[f(x) for x in xs if p(x)]`, and a function that returns one of these. So for `xs + [x]`, `a + b`, `xs[:k + 1]`, `xs[1:]` and `xs[i:]` beside `xs[i + 1:]` it is what the pieces give, joined, and for `set(xs, i, x)` a sum, or a list without `if`, changes by that element. An element is found in the piece where it then stands, so what is in `xs` and is not `xs[i]` is in `xs[:i] + xs[i + 1:]`, and what holds for all of the one holds for all of the other. The same goes for a list that a function cuts and joins, as `sorted.put(xs, k, v)` and `sorted.remove(xs, k)` do, also as a field of a record that another function gives. Two sums, or two lists made with `for`, that go over equally many elements are equal where what each takes of its elements is known to be: the elements themselves, a value in them or a field of it, also where one of the lists was made with `for` itself. The lengths of two lists made with `for … if …` are equal where the conditions agree, whatever the elements are, and such a length is `sum(1 for … if …)`.
10. **What has no variables is computed**, also where the values of its variables are known. Of `f64` that is comparing, `-x`, `f64(n)` and `f64.trunc(x)`, and no other arithmetic.

```python spec.sa
type Shape = Dot | Line(length: int) | Box(width: int, height: int)

fn total(xs: List[int]) -> int:
    decreases len(xs)
    if len(xs) == 0:
        return 0
    return xs[0] + total(xs[1:])

fn sides(shape: Shape) -> int:
    match shape:
        case Dot: return 0
        case Line(length): return length
        case Box(width, height): return width + height

fn added(xs: List[int]) -> int:
    return sum(x for x in xs)

fn doubled(xs: List[int]) -> List[int]:
    return [2 * x for x in xs]

fn arePositive(xs: List[int]) -> bool:
    return all(x > 0 for x in xs)

fn isEven(x: int) -> bool:
    return x % 2 == 0
```

```python steps.sa
lemma openedOnce(xs: List[int]):
    require len(xs) == 2
    ensure total(xs) == xs[0] + xs[1]
    assert total(xs[1:][1:]) == 0
    assert total(xs[1:]) == xs[1] + total(xs[1:][1:])
    assert total(xs) == xs[0] + total(xs[1:])

lemma equals(a: List[int], b: List[int]):
    require a == b
    ensure Line(total(a)) == Line(total(b))
    pass

lemma linear(a: int, b: int):
    require a < b and 3 * b <= a + 7
    ensure a <= 2
    pass

lemma onlyCaseLeft(shape: Shape):
    require not shape is Box and not shape is Dot
    ensure sides(shape) == shape.length
    pass

lemma inParts(shape: Shape, n: int):
    ensure (sides(shape) if shape is Dot else n) == (0 if shape is Dot else n)
    pass

lemma smaller(xs: List[int]):
    require all(x >= 0 for x in xs)
    ensure total(xs) >= 0
    decreases len(xs)
    if len(xs) > 0:
        smaller(xs[1:])

lemma forEach(xs: List[int]):
    require all(x >= 1 for x in xs)
    ensure all(2 * x >= 2 for x in xs)
    assert all(2 * xs[i] >= 2 for i in range(len(xs))):
        assert xs[i] >= 1

lemma forEachOfSome(xs: List[int]):
    ensure all(x // 2 * 2 == x for x in xs if isEven(x))
    assert all(x // 2 * 2 == x for x in xs if isEven(x)):
        assert isEven(x)

lemma samePieces(a: List[int], b: List[int]):
    require len(a) > 0
    ensure (a + b)[1:] == a[1:] + b
    pass

lemma sameChanges(xs: List[int], i: int, j: int):
    require 0 <= i < len(xs) and 0 <= j < len(xs) and i != j
    ensure set(set(xs, i, 1), j, 2) == set(set(xs, j, 2), i, 1)
    pass

lemma oneMore(xs: List[int], x: int):
    ensure added(xs + [x]) == added(xs) + x
    ensure doubled(xs + [x]) == doubled(xs) + [2 * x]
    ensure arePositive(xs + [x]) == (arePositive(xs) and x > 0)
    pass

lemma firstAndRest(xs: List[int]):
    require len(xs) > 0
    ensure added(xs) == xs[0] + added(xs[1:])
    pass

lemma cutHead(xs: List[int], i: int):
    require 0 <= i < len(xs)
    ensure [2 * x for x in xs[i:]] == [2 * xs[i]] + [2 * x for x in xs[i + 1:]]
    pass

lemma cutsBehind(xs: List[int], ys: List[int], i: int):
    require 0 <= i <= len(ys) and arePositive(xs) and arePositive(ys[i:])
    ensure arePositive(xs + ys[i:])
    pass

lemma sameForEach(shapes: List[Shape], lengths: List[int]):
    require len(shapes) == len(lengths)
    require all(shapes[k] == Line(lengths[k]) for k in range(len(shapes)))
    ensure sum(sides(shape) for shape in shapes) == sum(sides(Line(length)) for length in lengths)
    pass

lemma sameLengths(a: List[int], b: List[int]):
    require len(a) == len(b) and all(isEven(a[k]) == isEven(b[k]) for k in range(len(a)))
    ensure len([x for x in a if isEven(x)]) == len([x for x in b if isEven(x)])
    ensure len([x for x in a if isEven(x)]) == sum(1 for x in a if isEven(x))
    pass

lemma oneReplaced(xs: List[int], i: int, x: int):
    require 0 <= i < len(xs)
    ensure added(set(xs, i, x)) == added(xs) - xs[i] + x
    ensure doubled(set(xs, i, x)) == set(doubled(xs), i, 2 * x)
    pass

lemma oneTakenOut(xs: List[int], i: int, x: int):
    require 0 <= i < len(xs) and x in xs and x != xs[i]
    ensure x in xs[:i] + xs[i + 1:]
    pass

lemma places(row: int, column: int, other: int, place: int):
    require 0 <= column < 9 and 0 <= place < 9 and column != place
    ensure 9 * row + column != 9 * other + place
    pass

lemma computed():
    ensure total([1, 2, 3]) == 6
    pass
```

No rule does these, so write them:

| What the step needs | What to write |
| --- | --- |
| A call that a call returns | an `assert` ahead of it that says what the inner one is, as in `openedOnce`. For `xs.sortBy(f)` that is `xs.map(f)` |
| What a known `f(x) is Ok` says of `x`, where the claim does not name `f(x)` | `if` with each case that it rules out, and in it an `assert` that says what `f(x)` is then |
| A `Map` that changes at a place, by `index`, `replaceValue` or `setValue` | an `assert` that `put` changes it there, as in `stock` below |
| One of several cases that are all possible | `if`, `elif` and `else`, or `match`, with the steps of each |
| Lists with replaced elements that are equal by more than that | `assert all(a[k] == b[k] for k in range(len(a))):` with `if k == i:`, `elif k == j:` and `else:` in its block, for each place that is replaced |
| A lemma, a law, or what an interface promises | a call of it with its values |
| Something smaller of the same kind | a call of the lemma itself |
| A known `all(…)` or a claimed `any(…)` for a term that nothing names yet | an `assert` that says it of this term, such as `assert xs[i] >= 1` |
| A product of two unknowns | a call of `int.productIsNotNegative(a, b)`, `int.productGrows(less, more, by)` or `int.productIsWithin(a, b, mostA, mostB)`, or of a lemma |
| The value of a function of which only `ensure` lines are known | an `assert` that follows from these lines, since nothing computes it |

```python spec.sa
type Shelf(items: List[int], ghost sold: List[int])

fn stocked(shelves: Map[string, Shelf], name: string, item: int) -> Map[string, Shelf]:
    have = shelves.getOr(name, Shelf([], []))
    return shelves.put(name, Shelf(have.items + [item], have.sold))
```

```python steps.sa
fn stock(mut shelves: Map[string, Shelf], name: string, item: int):
    have = old(shelves).getOr(name, Shelf([], []))
    now = Shelf(have.items + [item], have.sold)
    ensure shelves == stocked(old(shelves), name, item)
    match shelves.index(name):
        case Some(at):
            proof:
                assert shelves.put(name, now) == set(shelves, at, Map.Entry(name, now))
            mut here = shelves.replaceValue(at, Shelf([], []))
            here.items.push(item)
            shelves.setValue(at, here)
        case None:
            shelves.put(name, Shelf([item], []))
```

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
4. A search ends after a number of steps that is the same on every machine, for each claim apart. `within the limit of steps` says that a claim may be true, but that its proof is too long to find. A note below it names the functions that the search unfolded most. Write the steps so that each keeps to the rules above. A lemma helps too: its proof sees only what it requires, and neither the other facts nor what the values in the function are made of, such as a heap.
5. Each path through a function is proved apart, so paths multiply. If its proofs `need more than one check can spend`, move a part of it into a function of its own, best along the functions of its promise.
6. A loop that goes through a list is easiest to follow with an invariant that joins what is done and what is left: `f(xs) == done + f(xs[i:])`.
