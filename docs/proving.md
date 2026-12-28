# How the compiler holds an agent to a promise

An agent that writes code can make any mistake, and it can also write a test that passes in spite of it. In Saru it has to get past a proof about the very code that will run, and it does not choose what is to be proved. This page follows one small module through the compiler to show how that works.

## A promise and its code

A program that talks over a connection has to find out where one message ends and the next begins. In this protocol, a message comes after its length in two bytes, and the sum of its bytes shows whether it arrived undamaged. A person approves this `spec.sa`:

```python
type Next = Got(message: bytes, used: int) | More

# The message that s begins with, or More while a part of it is still to come.
fn next(s: bytes) -> Next:
    if len(s) < 2:
        return More
    n = s[0] * 256 + s[1]
    if len(s) < 2 + n:
        return More
    return Got(s[2:2 + n], 2 + n)

fn checksum(message: bytes) -> int:
    require len(message) < 65536
    return sum(c for c in message)
```

The agent writes the code, in another file:

```python
impl next(s: bytes) -> Next:
    if len(s) < 2:
        return More
    n = s[0] * 256 + s[1]
    if len(s) < 2 + n:
        return More
    return Got(s[2:2 + n].clone(), 2 + n)

impl checksum(message: bytes) -> int:
    mut total = 0
    for i in range(len(message)):
        total += message[i]
    return total
```

Here `next` looks almost like its promise, because the promise is already a good way to compute it. `checksum` does not: the promise says what the sum is, and the code goes through the bytes one by one. In larger programs the two are further apart. The shop in [examples/shop](../examples/shop) promises what an order does to the books, and its code changes the stock in place and puts it back when the customer has too little money.

## The compiler sets the questions

The compiler goes through the code of each function and works out what is known at every point. From that it makes claims, each of which has to be proved. At the second `return More` of `next` the claim is:

- **Known**, from the code on the way there: `s` has at least two bytes, and fewer than `2 + s[0] * 256 + s[1]`.
- **To be proved**, from the promise: `More` is what `spec.sa` gives for such an `s`.

There is a claim for each way through the function, so together they cover every input. Others need no promise. Wherever the code reads `s[0]`, the index has to be in range. Wherever it adds, the result has to fit. Recursion and loops have to end, except for a loop that waits for something outside of the program, such as the next connection.

The code decides what is known, and the promise decides what is to be proved. If the agent swaps the two bytes of the length, the claims change with the code:

```text
frames.sa:7:5: unproved: cannot prove that the result equals spec next
```

## The prover looks for the answers

The prover searches for a proof of each claim by itself, and finds all of those for `next`. A separate, much smaller program, the kernel, then checks every step of what it found. A mistake in the search can therefore cost a proof but cannot let a false claim through.

A loop is harder, because it can run any number of times. Its proof rests on what is true each time around, its invariant. For `checksum` the compiler finds that by asking what the claim behind the loop says of the part that is done: the result has to be the sum of all bytes, so `total` is the sum of the bytes so far. Where the promise says less about what the code does, the agent writes the invariant itself, in a line of the loop. `saru check` names what it found, so the agent sees what is missing.

Such help is a hint and never a permission. The compiler makes claims of an invariant too, whoever found it: that it holds before the loop, and that one more round keeps it. The same goes for an `assert`, which names a step on the way, and for a `lemma`, which is a fact proved apart and used by name. A wrong hint is one more claim that fails.

So a claim that is not proved has one of two causes. The code is wrong, and often the compiler finds an input that shows it. Or the code is right and a hint is missing. The compiler cannot always tell which, and refuses the program in both cases. The agent changes the code or adds a hint and checks again, until nothing is left.

## Why the proof cannot be about something else

There is no second version of the program that the proof speaks of. The claims come from the code itself, and once all of them are proved, the compiler turns that same code into the executable and leaves the proofs out. An agent that wants to get a wrong `next` through can try this:

| Attempt | Why it is refused |
| --- | --- |
| Keep the proofs and change the code | The claims are made anew from the changed code |
| Give a wrong result for a few inputs only | The way to that `return` has a claim of its own |
| Prove a correct function and return something else | The claim is about what `next` returns |
| Add a `require` that leaves out the hard inputs | Only `spec.sa` can say which inputs count |
| Write a `lemma` that claims what is false | It has to be proved before it is used |
| Prove a fact by itself, in a circle | Recursion in a proof has to end as well |
| Never return | A loop that waits for nothing outside has to end |

What is left is to change `spec.sa`, and that is the file a person reviews.

## What a promise can speak of

Promises are not only about calculations. A function can promise what it does outside of the program, as a list of its effects on files and the network. The HTTP client in [std/net/http](../std/net/http/spec.sa) promises never to repeat a call that changes something when the connection breaks before an answer, since the server may have done it already. A `POST` that places an order is not sent twice, and code that would do so in some rare case is refused.

A program with a window can promise how its state follows from what a person does: that undo gives back what was there, or that closing with unsaved work asks first. What the window looks like is for people to judge.

## Where the guarantee ends

- **A promise that says the wrong thing, or too little, is kept as it stands.** If the spec of a shop does not say who may ask for a refund, code that lets anybody do it is proved. This is what a review of `spec.sa` is for.
- **Code that no promise covers can do the wrong thing.** Its indexes are in range and its sums fit, and that is all. This is often the code that joins the parts, such as `main`. The one in [examples/tasks](../examples/tasks) stops when it cannot read the list of tasks. Had it gone on with an empty list, `check` would have passed, and the next task would have replaced all the others. So `main` should be short, and what matters belongs in a function with a promise.
- **The compiler, the system and the processor have to be right.** [What a proof rests on](trust.md) lists these parts and how they are tested.
