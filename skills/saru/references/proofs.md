# Proofs

A caller knows only what `require` and `ensure` say, not the body. If a function in another file than `spec.sa` has neither and does no more than compute a value, that value is known. After a loop, only its invariants, the negated condition and [the ranges that are found](#ranges-in-loops) are known about variables that it changed.

- `assert FACT` proves a step and makes it known afterwards.
- What has no variables in it is computed: `assert 14 ^ 13 == 3`, `assert sha256.sha256("abc")[0] == 0xba` and `assert all(table()[i] == entry(i) for i in range(256))` need no steps, and neither does `f(xs)` where `xs == [1, 2, 3]` is known. A proof never needs a lemma for one number.
- A function that calls itself is otherwise unfolded a few times only. `assert total(xs[:i + 1]) == total(xs[:i]) + xs[i]` names the step that a proof needs.
- Two sums, or two lists made with `for`, that go over equally many elements are found equal if what they do with each is, as in `sum(x for x in xs[a:b]) == sum(xs[i] for i in range(a, b))`. Where the elements agree only by a step of their own, assert that for all of them first.
- `assert all(P(k) for k in range(n)):` proves the claim for any one `k` with the steps in the block below it. The whole claim is known afterwards.
- `lemma name(...):` with `require` and `ensure` is a claim that a call `name(...)` in another proof makes known. It may call itself on a smaller case, with `decreases`, which is induction. [Many such calls](#inductions-without-steps) can be left out.
- `proof:` in code begins a block of steps for the proof, such as calls of lemmas and names for values, as `before = xs`. A `mut seen: List[int] = []` in it, changed by later blocks, follows a loop. Nothing of it is there when the program runs.
- A parameter marked `ghost`, as in `ghost disk: List[int]`, exists only in promises and proofs.
- `old(p)` is the value a parameter came in with, and `result` is the returned value.

## Inductions without steps

A lemma that follows by the induction of the definitions it speaks of needs its `decreases` line and no more:

```python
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

Where a lemma has `decreases`, does not call itself and fails without it, `check` looks for the calls that could stand at its beginning. It takes them from how the definitions in its promise call themselves, here `powerGrows(n - 1)` for `n > 0`, or else from the measure, which gets smaller by one, or a list by its first or last element. Each has to show what a call that is written has to show. So begin with `pass`. If the lemma fails, write the steps that it lacks, and the calls of itself too if it still fails: once there is one, no others are looked for. The steps that are mostly missing are calls of other lemmas, which are never made by themselves, and equal lists such as `(a + b)[1:] == a[1:] + b`.

## Ranges in loops

An invariant says what a loop computes, and leaves out how large its numbers get:

```python
type Line(price: int, count: int):
    invariant 0 <= self.price <= 1000000 and 0 <= self.count <= 1000

fn total(xs: List[Line]) -> int:
    require len(xs) <= 1000000
    ensure result == sum(x.price * x.count for x in xs)

impl total(xs: List[Line]) -> int:
    mut n = 0
    for i, x in xs:
        invariant n == sum(y.price * y.count for y in xs[:i])
        n += x.price * x.count
    return n
```

Where a claim that compares sizes, such as `<=`, fails without it, `check` looks for the most that a number grows or falls by in one round, and multiplies it by the number of rounds. Both need a limit, from a `require` or the invariant of a type, and the message names the one that is missing. A range is found only for a variable that is a number itself, not for a field such as `self.total`, and only where a fixed amount per round bounds it. Any other, such as `h < 1000` after `h = mix(h)`, takes an invariant.

## When a claim fails

1. If there is a counterexample, the code is wrong. Fix it. Claims that wait for it are only counted, and so are those of a function after four have failed.
2. Otherwise read the goal and the facts of `check --json`. A missing fact about a loop variable is a missing invariant, or a missing limit if the message names one. A `…` stands for the inner parts of a value that is too long to show, such as a list after many updates.
3. Work on one function with `check --only FUNCTION`, and add `--quick` to give up early on claims that are hard to prove. Add an `assert` for each step you would write on paper, and see which fails first.
4. If a step needs induction, write a lemma, at first with `decreases` and `pass`. One also helps where many facts are known, because its proof sees only what it requires.
5. Split a function that has many branches, best along the functions of its promise. Each path is proved apart, so paths multiply.

A loop that goes through a list is easiest to follow with an invariant that joins what is done and what is left, as `readAmounts` in `examples/shop/shop.sa` has.
