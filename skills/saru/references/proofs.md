# Proofs

A caller knows only what `require` and `ensure` say, not the body. If a function in another file than `spec.sa` has neither and does no more than compute a value, that value is known. After a loop, only its invariants and the negated condition are known about variables that it changed.

- `assert FACT` proves a step and makes it known afterwards. There is no `implies`: write `not A or B`.
- What has no variables in it is computed: `assert 14 ^ 13 == 3`, `assert sha256.sha256("abc")[0] == 0xba` and `assert all(table()[i] == entry(i) for i in range(256))` need no steps, and neither does `f(xs)` where `xs == [1, 2, 3]` is known. A proof never needs a lemma for one number.
- A function that calls itself is otherwise unfolded a few times only. `assert total(xs[:i + 1]) == total(xs[:i]) + xs[i]` names the step that a proof needs.
- `assert all(P(k) for k in range(n)):` proves the claim for any one `k` with the steps in the block below it. The whole claim is known afterwards.
- `proof name(...):` with `require` and `ensure` is a lemma, which a call `name(...)` uses. It may call itself on a smaller case, with `decreases`, which is induction.
- `proof:` in code begins a block of steps for the proof, such as calls of lemmas and names for values, as `before = xs`. A `mut seen: List[int] = []` in it, changed by later blocks, follows a loop. Nothing of it is there when the program runs.
- A parameter marked `proof`, as in `proof disk: List[int]`, exists only in promises and proofs.
- `old(p)` is the value a parameter came in with, and `result` is the returned value.

## When a claim fails

1. If there is a counterexample, the code is wrong. Fix it. Claims that wait for it are only counted, and so are those of a function after four have failed.
2. Otherwise read the goal and the facts of `check --json`. A missing fact about a loop variable is a missing invariant. A `…` stands for the inner parts of a value that is too long to show, such as a list after many updates.
3. Work on one function with `check --only FUNCTION`, and add `--quick` to give up early on claims that are hard to prove. Add an `assert` for each step you would write on paper, and see which fails first.
4. If a step needs induction, write a lemma. One also helps where many facts are known, because its proof sees only what it requires.
5. Split a function that has many branches, best along the functions of its promise. Each path is proved apart, so paths multiply.

A loop that goes through a list is easiest to follow with an invariant that joins what is done and what is left, as `readAmounts` in `examples/shop/shop.sa` has.
