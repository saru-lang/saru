# How to read a spec.sa

A program in Saru is as good as its promises, and those are in the files named `spec.sa`. An agent writes the code that keeps them, and the compiler sees to it that it does. What nobody but you can tell is whether they are the right ones. This page is all of the language that you need for that.

## Four words

```python
fn largest(xs: List[int]) -> int:
    require len(xs) > 0
    ensure all(x <= result for x in xs) and result in xs
```

- **`fn`** names something the module can do, with what it takes and what it gives.
- **`require`** says when it may be used. Here, the list may not be empty. Whoever calls it has to prove that.
- **`ensure`** says what is true afterwards. `result` is what the function gives.
- **`law`** says something about several functions together, or about one of them used twice.

In words: given a list that is not empty, `largest` gives a number that no element exceeds and that is itself in the list.

Some functions have no `ensure` and say their answer outright. This one is from [the shop](../examples/shop/spec.sa):

```python
fn earned(orders: List[Order]) -> int:
    return sum(o.total for o in orders if not o.refunded)
```

It reads as a definition: what was earned is the sum of the totals of all orders that were not refunded. The real code may compute this in another and faster way, and has to come to the same.

## What else you will meet

| Written | Read |
| --- | --- |
| `all(P for x in xs)`, `any(P for x in xs)` | P is true of every x; of at least one |
| `[f(x) for x in xs if P]` | the list of f(x) for each x with P |
| `xs[a:b]`, `xs[:n]` | the elements from place a up to but not b; the first n |
| `p implies q` | whenever p is true, so is q |
| `old(xs)` | `xs` as it was before the call |
| `mut xs` | the call may change `xs` |
| `a.with(paid = true)` | `a` with only this field changed |
| `Ok(x)`, `Err(why)` | it worked and gave x; it failed, and why |
| `Some(x)`, `None` | there is one; there is none |
| `x is Err` | which of the cases x is |
| `effects` | what the call did outside of the program, in order |
| `invariant` in a `type` | what is true of each value of the type at any time |
| `pub` | other modules can use it |
| `decreases` | why a definition that uses itself comes to an end; you can skip it |

Everything after `#` is a comment. The compiler does not read it, so a promise that stands only in a comment is none.

## What to look for

A wrong promise is easier to see than a missing one, and the compiler can tell you little about either. These questions help:

1. **Would you accept every answer that it allows?** Leave out half of the promise above:

   ```python
   fn largest(xs: List[int]) -> int:
       require len(xs) > 0
       ensure result in xs
   ```

   Code that always gives the first element keeps this promise, and `saru check` accepts it without a word. For each `ensure`, think of a lazy answer and see whether it would pass.
2. **Is there a law for what you care about most?** Ask for the sentence you would say to a colleague: nobody goes into debt, nothing is sold twice, undo gives back what was there. The shop has `law booksAlwaysAgree` for its own.
3. **What happens when it fails?** Each kind of failure should have a name, and the promise should say that nothing has changed then.
4. **What does `require` keep out?** Each one moves work to the caller. At the edge of the program, where input comes from people or the network, there should hardly be any.
5. **What does it do outside?** A function that writes files or calls a server should speak of `effects`. Without that it may do it twice, or not at all.
6. **What is in `main`?** Often no promise covers it. It should be short, with all that matters in functions that have one.

If you cannot read a promise, do not approve it. Ask the agent to say it more simply, or to split it into laws of one line. That a person can read it is what `spec.sa` is for.

## What check tells you

At its end, `saru check` may list functions as `unsaid`. No promise says anything about what they give, change or do outside, so any code would pass there. Ask for a promise, or accept that only trying the program will show whether it is right.

Two more lines are about functions of `spec.sa` that neither code nor anything `pub` uses yet, though a law or a lemma may. `outside` names one that reads an element which a list does not have, with an input for which it does. The promise has no meaning there, so ask for a `require` or a condition that keeps such inputs out. `no impl` counts those that only say what is wanted, while no code computes it. Ask whether that code is still to come.

`not code` names a function in one of the other files that cannot run and that no proof uses either, with the reason. Whoever calls it will be refused.

## Keeping it that way

Once you have approved a `spec.sa`, a change to it is a change to what the program is. Let the repository ask you. On GitHub, this line in `CODEOWNERS` does so, together with a branch rule that requires a review from code owners:

```text
spec.sa @your-name
```

A pull request that touches no `spec.sa` keeps every promise that you approved, however much code it changes. [How the compiler holds an agent to a promise](proving.md) explains why.
