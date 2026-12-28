# Coroutines

A coroutine is a call that runs beside the code that started it. `spawn` starts it, `wait` gives its result, and the program runs all of them on all processors:

```python spec.sa
fn mostLines(first: string, second: string) -> int:
    return max(linesIn(first), linesIn(second))

fn linesIn(text: string) -> int:
    return len(text.lines())
```

```python lines.sa
impl mostLines(first: string, second: string) -> int:
    before = spawn linesIn(first)
    after = linesIn(second)
    return max(before.wait(), after)
```

Any function can be started, and none is written differently for it. One that starts itself has `decreases`, as for a call. A million that are started and waited for take about 20 ms. `xs.mapParallel(f)` gives what `xs.map(f)` does and computes it on all processors. Promises say nothing of coroutines: `spawn` and `wait` belong to code.

## What is known of a coroutine

In invariants and proofs a coroutine is its result, and a list of coroutines a list of results. The `require` of the function has to hold at `spawn`:

```python team.sa
fn double(n: int) -> int:
    require 0 <= n <= 1000
    ensure result == 2 * n
    return 2 * n

fn doubles(count: int) -> List[int]:
    require 0 <= count <= 1000
    ensure len(result) == count and all(0 <= n <= 2000 for n in result)
    mut team: List[Coroutine[int]] = []
    for i in range(count):
        invariant len(team) == i and all(team[k] == 2 * k for k in range(i))
        team.push(spawn double(i))
    mut out: List[int] = []
    for i in range(count):
        invariant len(team) == count - i and all(team[k] == 2 * k for k in range(count - i))
        invariant len(out) == i and all(0 <= n <= 2000 for n in out)
        last = team.pop().wait()
        out.push(last)
    return out
```

A function that may never end, because it waits for the system or for a message, promises nothing until its coroutine was waited for. After `t.wait()` its `ensure` is known if `t` is the variable that it was started in. Out of a list, only what the type of the result says is known, so give such a function a result with an `invariant`.

## What a coroutine may use

Coroutines share nothing that can change, so there are no locks and no races.

| Argument | What happens |
| --- | --- |
| a number, or a record without lists | is copied |
| lent for reading | stays lent until the coroutine was waited for |
| `move` | moves into the coroutine |
| an end of a channel | belongs to the coroutine as well while it runs |
| `mut` | is refused |

- The result cannot be a view.
- A coroutine ends within the function that started it: one that nobody has waited for is waited for at the end of its scope. Work that goes on after a call is a coroutine of the caller, who hands it over through a channel or starts the function with `spawn`.
- `spawn f(x)` on a line of its own starts a coroutine without a name, for an `f` that gives nothing. The function waits for it at its end, not at that of a loop around it. A server starts one for each connection.
- `Coroutine[T]` is its type, and `Coroutine` that of one that gives nothing. It stands in a variable, in a list, or in a `move` parameter, and can be waited for once.

## Channels

Coroutines talk through channels, which have an end to send and an end to receive:

```python spec.sa
fn sumOfShares(count: int) -> int:
    ensure result >= 0
```

```python pool.sa
use std::errors

type Job(id: int, share: int):
    invariant 0 <= self.share <= 100

impl sumOfShares(count: int) -> int:
    out, todo = Channel[Job].new(16)
    done, results = Channel[int].new(16)
    _ = spawn feed(out, count)
    out.close()
    mut team: List[Coroutine[Result[Void, errors.Problem]]] = []
    for _ in range(4):
        team.push(spawn work(todo, done))
    done.close()
    mut total = 0
    for share in results:
        invariant 0 <= total <= 1_000_000
        total = min(max(total + min(max(share, 0), 200), 0), 1_000_000)
    return total

fn feed(out: Sender[Job], count: int) -> Result[Void, errors.Problem]:
    for i in range(count):
        try out.send(Job(i, i % 101))
    return Ok

fn work(todo: Receiver[Job], done: Sender[int]) -> Result[Void, errors.Problem]:
    for job in todo:
        try done.send(job.share * 2)
    return Ok
```

The number in `Channel[T].new(n)` is how many messages may lie in it. With 0, a sender waits until somebody takes the message.

| Call | Result |
| --- | --- |
| `out.send(x)` | `Ok`, or `Err(Closed)` when nobody can receive any more |
| `inbox.receive()` | `Some(x)`, or `None` when the channel is empty and nobody can send any more |
| `for x in inbox:` | receives until that `None` |
| `out.sendWithin(x, d)`, `inbox.receiveWithin(d)` | a `Result` that waits for the `time.Duration` `d` at most, and is `Err(TimedOut)` after that. With `time.zero` it does not wait |
| `out.clone()`, `inbox.clone()` | the same end for another owner |
| `out.close()`, `inbox.close()` | gives up an end that a variable owns |

`Closed` and `TimedOut` are cases of `Problem` in `std::errors`.

- A side is closed when the last one that had it is done with it. So the owner closes its end as soon as the coroutines have theirs, as `sumOfShares` does with `out` and `done`: the loop over `results` would otherwise wait for messages that `sumOfShares` itself could still send. A program in which every coroutine waits for another says so and exits with 7.
- Messages move. One can be any value that is no view and holds no coroutine and no `Receiver`. It can hold a `Sender`, for the answer. A value with an end in it cannot be cloned or compared, and `spec.sa` says nothing of channels.
- Of a message the `invariant` of its type is known, which every sender had to prove, as that of `Job`. Which message comes, and whether one comes, is not known.

### The usual programs

- **Waiting for several others at once** is one channel whose type is a choice, such as `type Event = Line(text: bytes) | Stop`.
- **Something at regular times** is a `receiveWithin`: `Err(TimedOut)` is the tick.
- **All stop when one fails** once the receiver leaves: each `send` of the others then says `Closed`.
- **State that many use** belongs to one coroutine, and each question brings the end for its answer. It shuts down when nobody can ask any more:

  ```python last.sa
  use std::errors
  use std::time

  type Ask(id: int, reply: Sender[int])

  fn answer(asks: Receiver[Ask]):
      mut last = 0
      for ask in asks:
          _ = ask.reply.send(last)
          last = ask.id

  fn previous(asks: Sender[Ask], id: int) -> Result[int, errors.Problem]:
      reply, back = Channel[int].new(1)
      try asks.send(Ask(id, reply))
      return back.receiveWithin(time.second)
  ```

## Values with many owners

`Shared.new(x)` moves `x` to where many can own it, and `s.clone()` makes one more owner, which costs the same however large the value is. The value is `s.value`:

```python settings.sa
type Settings(names: List[bytes], most: int) implements Clone

type Job(id: int)

fn names():
    mut mine = Shared.new(Settings(["one"], 5))
    other = mine.clone()
    mine.value.names.push("two")
    assert len(mine.value.names) == 2 and len(other.value.names) == 1

fn work(settings: Atomic[Settings], todo: Receiver[Job]):
    for job in todo:
        by = settings.get()
        run(job, by.value)

fn run(job: Job, by: Settings):
    pass

fn begin(todo: Receiver[Job]):
    settings = Atomic.new(Settings(["one"], 5))
    _ = spawn work(settings, todo)
    settings.set(Settings(["one", "two"], 8))
```

- An owner that changes its value gets a copy of its own first, unless it is the only one. So no owner sees a change of another, and proofs know a `Shared` as nothing but its value. The copy ends where there is another `Shared` in it, so a large table that changes while others read it is a tree with one between its parts.
- `Atomic.new(x)` makes a place whose value coroutines replace while others read it, such as the settings of a server. `get()` gives a `Shared` of what is there at that moment, and `set(x)` replaces it at once. When a new value depends on the one before, only one coroutine sets it. For owners that outlive each other it is a `Shared[Atomic[T]]`, read with `s.value.get()`.
- What is in a `Shared` holds no view, no coroutine and no end of a channel. Unlike an end of a channel, an `Atomic[T]` can be a parameter or a field in `spec.sa`.

## When a coroutine fails

A program that needs more memory or stack than there is says so and ends with 4 or 5. A coroutine has a stack of 8 MB, and `main` one of 512 MB, so what goes deep is best done by `main`. In a coroutine, this reaches whoever waits for it, and nobody else. All that it owned is freed and closed by then.

| The coroutine | What happens |
| --- | --- |
| `x = t.wait()` | whoever waits fails as well, up to the program |
| `r = t.result()` | `r` is a `Result`, whose only `Err` is `Exhausted`, a case of `Problem` in `std::errors` |
| has a name, and nobody waited for it | the end of its scope waits for it, as `wait` does |
| has no name | it ends alone, and nobody is told |

To a receiver, a sender that failed looks like one that is done. So whoever takes what came for all there is has to wait for the sender too, and a coroutine without a name must not get an end to send. The exception is one in a loop over connections or messages, where each stands for itself.
