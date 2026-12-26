# Coroutines

A coroutine is a call that runs beside the code that started it. `spawn` starts it and `wait` gives its result:

```python
impl order(xs: List[int]) -> List[int]:
    if len(xs) < 2:
        return xs.clone()
    middle = len(xs) // 2
    left = spawn order(xs[:middle])
    right = order(xs[middle:])
    first = left.wait()
    return merged(first, right)
```

Any function can be started, and none is written differently for it. A coroutine costs little: a million that are started and waited for take about 20 ms, and one that waits takes from a few hundred bytes. The program runs them on all processors. While a coroutine waits for a time, a connection, a message or another coroutine, its processor does something else.

Promises say nothing of coroutines: `spawn` and `wait` belong to code. `slices.mapParallel(xs, f)` gives what `slices.map(xs, f)` does and computes it on all processors.

## What is known of a coroutine

In invariants and proofs a coroutine is its result. `t = spawn square(x)` tells of `t` what `square(x)` promises, and its `require` must hold at `spawn`. A list of coroutines is a list of results:

```python
    mut ts: List[Coroutine[int]] = []
    for i in range(n):
        invariant len(ts) == i and all(ts[k] == k * k for k in range(i))
        ts.push(spawn square(i))
```

A function that spawns itself has `decreases`, as for a call.

A function that may never end, because it waits for the system or for a message, or calls one that does, promises nothing until its coroutine was waited for. After `t.wait()` its `ensure` is known if `t` is the variable that it was started in. Out of a list, only what the type of the result says is known, so give such a function a result with an `invariant`.

## What a coroutine may use

Coroutines share nothing that can change, so there are no locks and no races. They hand values to each other through [channels](#channels), and [own large ones together](#values-with-many-owners).

| Argument | What happens |
| --- | --- |
| a number, or a record without lists | is copied |
| lent for reading | stays lent until the coroutine was waited for; changing, moving or freeing it before that is an error |
| `take` | moves into the coroutine |
| an end of a channel | belongs to the coroutine as well while it runs |
| `mut` | is refused |

The result cannot be a view.

A coroutine ends within the function that started it. One that nobody has waited for is waited for at the end of its scope, on every path, and when another value takes its place. So what it reads outlives it.

This is on purpose: no function leaves anything running that its caller does not know of. Work that goes on after a call is a coroutine of the caller, who hands it over through a channel or starts the function with `spawn`. A library that needs such work says so, and its user starts it.

`spawn f(x)` on a line of its own starts a coroutine that has no name, for an `f` that gives nothing. The function waits for it at its end, not at that of a loop around it, and its memory is free as soon as it is done. A [server](programs.md#servers) starts one for each connection.

`Coroutine[T]` is the type of a coroutine, and `Coroutine` that of one that gives nothing. It stands in a variable, in a list that is a variable, or in a `take` parameter. It can be moved and waited for once, and nothing else can be done with it. It comes out of a list by `x = ts.pop().wait()` or `t = ts[i].replace(spawn f(x))`.

## Channels

Coroutines talk through channels. A channel has an end to send and an end to receive, each with its own type:

```python
type Job(id: int, share: int):
    invariant 0 <= self.share <= 100

fn work(todo: Receiver[Job], done: Sender[int]) -> Result[Void, errors.Problem]:
    for job in todo:
        try done.send(job.share * 2)
    return Ok

impl pool(n: int) -> int:
    out, todo = channel[Job](16)
    done, results = channel[int](16)
    _ = spawn feed(out, n)
    out.close()
    mut team: List[Coroutine[Result[Void, errors.Problem]]] = []
    for _ in range(4):
        team.push(spawn work(todo, done))
    done.close()
    return count(results)
```

The number in `channel[T](n)` is how many messages may lie in it. With 0, a sender waits until somebody takes the message.

| Call | Result |
| --- | --- |
| `out.send(x)` | `Ok`, or `Err(Closed)` when nobody can receive any more |
| `inbox.receive()` | `Some(x)`, or `None` when the channel is empty and nobody can send any more |
| `for x in inbox:` | receives until that `None` |
| `out.send(x, d)`, `inbox.receive(d)` | a `Result` that waits for the [`time.Duration`](programs.md#time) `d` at most, as in `inbox.receive(200 * time.millisecond)`, and is `Err(TimedOut)` after that. With `time.zero` or less it does not wait |
| `out.clone()`, `inbox.clone()` | the same end for another owner, such as a value that outlives the call. That side is closed when all of them are given up |
| `out.close()`, `inbox.close()` | gives up an end that a variable owns |

`Closed` and `TimedOut` are cases of `Problem` in `std::errors`.

An end that is lent to a coroutine belongs to that coroutine as well until it is done. So the owner may close its end, or give it away with `take`, while coroutines still use theirs, and a side is closed when the last one that had it is done with it. Every scope gives up its ends before it waits for its coroutines. This is why `pool` closes `out` and `done` as soon as the coroutines have them: `count` would otherwise wait for messages that `pool` itself could still send.

Messages move, and one that nobody receives is freed. A message can be any value that is no view, holds no coroutine and no `Receiver`. It can hold a `Sender`, for the answer, and a [share](#values-with-many-owners) of a large value, which stays where it is. A coroutine cannot give an end as its result. A value with an end in it cannot be cloned or compared, and `spec.sa` says nothing of channels.

### What is known of a message

The `invariant` of its type, which every sender had to prove. A message whose receiver needs to know more gets a type of its own that says so, such as `Job` above. Which message comes, and whether one comes, is not known.

### The usual programs

One channel can bring messages of several kinds, if its type is a choice such as `type Event = Line(text: bytes) | Stop`. That is how a coroutine waits for several others at once.

- **Workers** share both ends, as `pool` shows. Many coroutines that send to one do the same with one channel.
- **A pipeline** gives each stage the end that the one before it fills:

  ```python
      for i in range(stages):
          out, next = channel[Job](0)
          ts.push(spawn stage(from, out))
          from = next
  ```

- **Something at regular times** is a `receive` with a limit: `Err(TimedOut)` is the tick.
- **All stop when one fails** once the receiver leaves. `try` gives up `results`, each `send` of the others then says `Closed`, and they end:

  ```python
      for r in results:
          last = try r
  ```

- **A server that answers** owns its data alone, and each question brings the end for its answer. It shuts down when nobody can ask any more:

  ```python
  type Ask(id: int, reply: Sender[int])

  fn answer(asks: Receiver[Ask]):
      mut last = 0
      for ask in asks:
          _ = ask.reply.send(last)
          last = ask.id

  fn previous(asks: Sender[Ask], id: int) -> Result[int, errors.Problem]:
      reply, back = channel[int](1)
      try asks.send(Ask(id, reply))
      return back.receive(time.second)
  ```

### When every coroutine waits

A program in which every coroutine waits for another, and no time, file or thread can wake one, says so and exits with 7. The usual cause is an end that its owner still has while it waits: close it first.

## Values with many owners

`Share(x)` moves `x` to where many can own it, and `s.clone()` makes one more owner, which costs the same however large the value is. The value is `s.value`, and it is freed with its last owner. A share can stand anywhere: in a field, in a list, in a message, or in what a coroutine takes with `take`.

```python
type Settings(names: List[bytes], most: int)

fn named():
    mut a = Share(Settings(["one"], 5))
    b = a.clone()
    a.value.names.push("two")
    assert len(a.value.names) == 2 and len(b.value.names) == 1
```

An owner that changes its value gets a copy of its own first, unless it is the only one. So no owner ever sees a change of another, and proofs know a share as nothing but its value. The copy is as deep as the fields go and ends at the shares in them. A large table that changes while others read it is therefore a tree with shares between its parts: a change copies the parts on the way to it, and both trees have the rest in common.

```python
type Tree = Leaf | Node(left: Share[Tree], n: int, right: Share[Tree])

fn with(t: Share[Tree], n: int) -> Share[Tree]:
    decreases size(t)
    match t.value:
        case Leaf:
            return Share(Node(Share(Leaf), n, Share(Leaf)))
        case Node(left, m, right):
            if n < m:
                return Share(Node(with(left, n), m, right.clone()))
            return Share(Node(left.clone(), m, with(right, n)))
```

What is shared holds no view, no coroutine and no end of a channel.

### The latest value

`Latest(share)` makes a place whose value coroutines replace while others read it, such as the settings of a server:

```python
fn work(settings: Latest[Settings], todo: Receiver[Job]):
    for job in todo:
        now = settings.now()
        run(job, now.value)

fn begin(todo: Receiver[Job]):
    settings = Latest(Share(Settings(["one"], 5)))
    _ = spawn work(settings, todo)
    settings.set(Share(Settings(["one", "two"], 8)))
```

`now()` gives a share of what is there at that moment, and who has it keeps that value while others put new ones there. `set(share)` replaces it at once. Neither waits, and reading is as fast from all processors at once as from one. What is known of the value is the `invariant` of its type, and nothing says that two looks give the same.

A place is lent to coroutines like any other value. For owners that outlive each other it is a `Share[Latest[T]]`, read with `s.value.now()`. When a new value depends on the one before, only one coroutine sets it, or else what another one has just put there is lost. Unlike an end of a channel, a `Latest[T]` can be a parameter or a field in `spec.sa`.

## Memory

The compiler knows how much stack a coroutine needs, and gives it exactly that. For a function that calls itself it cannot know, so such a coroutine gets 8 MB of addresses, of which only the pages that were used take memory.

## When a coroutine fails

A program that needs more memory or stack than there is ends with `no memory` or `no stack`. In a coroutine, this reaches whoever waits for it, and nobody else:

| The coroutine | What happens |
| --- | --- |
| `x = t.wait()` | whoever waits fails as well, up to the program |
| `r = t.result()` | `r` is a `Result`, whose only `Err` is `Exhausted`, a case of `Problem` in `std::errors` |
| has a name, and nobody waited for it | the end of its scope waits for it, as `wait` does |
| has no name | it ends alone, and nobody is told |

```python
    t = spawn parsed(text)
    match t.result():
        case Ok(tree):
            return shown(tree)
        case Err(why):
            return "too deep"
```

By the time that somebody learns of it, all that the coroutine owned is freed, its files and connections are closed, and its ends of channels are given up.

To a receiver, a sender that failed looks like one that is done. So whoever takes what came for all there is has to wait for the sender too, and a coroutine without a name must not get an end to send. The exception is one that is started in a loop that waits for something, such as connections or messages, where each stands for itself. This is how the servers in `std::net::http` run each connection and each request over HTTP/2: a request that needs too much closes its connection, or its stream, and the others go on.
