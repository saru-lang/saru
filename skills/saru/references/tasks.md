# Tasks

A task is a call that runs beside the code that started it. `start` begins it and `wait` gives its result:

```python
impl order(xs: List[int]) -> List[int]:
    if len(xs) < 2:
        return xs.own()
    middle = len(xs) // 2
    left = start order(xs[:middle])
    right = order(xs[middle:])
    first = left.wait()
    return merged(first, right)
```

Any function can be started, and none is written differently for it. A task costs little: a million that are started and waited for take about 20 ms, and one that waits takes from a few hundred bytes. The program runs them on all processors. While a task waits for a time, a connection, a message or another task, its processor does something else.

Promises say nothing of tasks: `start` and `wait` belong to code. For the same call with many numbers, `parallel` in [numbers](numbers.md) is shorter.

## What is known of a task

In invariants and proofs a task is its result. `t = start square(x)` tells of `t` what `square(x)` promises, and its `require` must hold at `start`. A list of tasks is a list of results:

```python
    mut ts: List[Task[int]] = []
    for i in range(n):
        invariant len(ts) == i and all(ts[k] == k * k for k in range(i))
        ts.push(start square(i))
```

A function that starts itself has `decreases`, as for a call.

A function that may never end, because it waits for the system or for a message, or calls one that does, promises nothing until its task was waited for. After `t.wait()` its `ensure` is known if `t` is the variable that it was started in. Out of a list, only what the type of the result says is known, so give such a function a result with an `invariant`.

## What a task may use

Tasks share nothing that can change, so there are no locks and no races. They hand values to each other through [channels](#channels), and [own large ones together](#values-with-many-owners).

| Argument | What happens |
| --- | --- |
| a number, or a record without lists | is copied |
| lent for reading | stays lent until the task was waited for; changing, moving or freeing it before that is an error |
| `take` | moves into the task |
| an end of a channel | belongs to the task as well while it runs |
| `mut` | is refused |

The result cannot be a view.

A task ends within the function that started it. One that nobody has waited for is waited for at the end of its scope, on every path, and when another value takes its place. So what it reads outlives it.

`start f(x)` on a line of its own starts a task that has no name, for an `f` that gives nothing. The function waits for it at its end, not at that of a loop around it, and its memory is free as soon as it is done. A [server](programs.md#servers) starts one for each connection.

`Task[T]` is the type of a task, and `Task` that of one that gives nothing. A task stands in a variable, in a list that is a variable, or in a `take` parameter. It can be moved and waited for once, and nothing else can be done with it. It comes out of a list by `x = ts.pop().wait()` or `t = ts[i].replace(start f(x))`.

## Channels

Tasks talk through channels. A channel has an end to send and an end to receive, each with its own type:

```python
type Job(id: int, share: int):
    invariant 0 <= self.share <= 100

fn work(todo: Receiver[Job], done: Sender[int]) -> Result[Nothing, errors.Problem]:
    for job in todo:
        try done.send(job.share * 2)
    return Ok

impl pool(n: int) -> int:
    out, todo = channel[Job](16)
    done, results = channel[int](16)
    feeder = start feed(out, n)
    out.close()
    mut team: List[Task[Result[Nothing, errors.Problem]]] = []
    for i in range(4):
        team.push(start work(todo, done))
    done.close()
    return count(results)
```

The number in `channel[T](n)` is how many messages may lie in it. With 0, a sender waits until somebody takes the message.

| Call | Result |
| --- | --- |
| `out.send(x)` | `Ok`, or `Err(Closed)` when nobody can receive any more |
| `inbox.receive()` | `Some(x)`, or `None` when the channel is empty and nobody can send any more |
| `for x in inbox:` | receives until that `None` |
| `out.send(x, ms)`, `inbox.receive(ms)` | a `Result` that waits so many milliseconds at most, and is `Err(TimedOut)` after that. With 0 it does not wait |
| `out.twin()`, `inbox.twin()` | the same end for another owner, such as a value that outlives the call. That side is closed when all of them are given up |
| `out.close()`, `inbox.close()` | gives up an end that a variable owns |

`Closed` and `TimedOut` are cases of `Problem` in `std.errors`.

An end that is lent to a task belongs to that task as well until it is done. So the owner may close its end, or give it away with `take`, while tasks still use theirs, and a side is closed when the last one that had it is done with it. Every scope gives up its ends before it waits for its tasks. This is why `pool` closes `out` and `done` as soon as the tasks have them: `count` would otherwise wait for messages that `pool` itself could still send.

Messages move, and one that nobody receives is freed. A message can be any value that is no view, holds no task and no `Receiver`. It can hold a `Sender`, for the answer, and a [share](#values-with-many-owners) of a large value, which stays where it is. A task cannot give an end as its result. What holds an end cannot be cloned or compared, and `spec.sa` says nothing of channels.

### What is known of a message

The `invariant` of its type, which every sender had to prove. A message whose receiver needs to know more gets a type of its own that says so, such as `Job` above. Which message comes, and whether one comes, is not known.

### The usual programs

One channel can bring messages of several kinds, if its type is a choice such as `type Event = Line(text: Bytes) | Stop`. That is how a task waits for several others at once.

- **Workers** share both ends, as `pool` shows. Many tasks that send to one do the same with one channel.
- **A pipeline** gives each stage the end that the one before it fills:

  ```python
      for i in range(stages):
          out, next = channel[Job](0)
          ts.push(start stage(from, out))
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
          sent = ask.reply.send(last)
          last = ask.id

  fn previous(asks: Sender[Ask], id: int) -> Result[int, errors.Problem]:
      reply, back = channel[int](1)
      try asks.send(Ask(id, reply))
      return back.receive(1000)
  ```

### When every task waits

A program in which every task waits for another, and no time, file or thread can wake one, says so and exits with 7. The usual cause is an end that its owner still has while it waits: close it first.

## Values with many owners

`Share(x)` moves `x` to where many can own it, and `s.clone()` makes one more owner, which costs the same however large the value is. The value is `s.value`, and it is freed with its last owner. A share can stand anywhere: in a field, in a list, in a message, or in what a task takes with `take`.

```python
type Settings(names: List[Bytes], most: int)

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

What is shared holds no view, no task and no end of a channel.

### The latest value

`Latest(share)` makes a place whose value tasks replace while others read it, such as the settings of a server:

```python
fn work(settings: Latest[Settings], todo: Receiver[Job]):
    for job in todo:
        now = settings.now()
        run(job, now.value)

fn begin(todo: Receiver[Job]):
    settings = Latest(Share(Settings(["one"], 5)))
    t = start work(settings, todo)
    settings.set(Share(Settings(["one", "two"], 8)))
```

`now()` gives a share of what is there at that moment, and who has it keeps that value while others put new ones there. `set(share)` replaces it at once. Neither waits, and reading is as fast from all processors at once as from one. What is known of the value is the `invariant` of its type, and nothing says that two looks give the same.

A place is lent to tasks like any other value. For owners that outlive each other it is a `Share[Latest[T]]`, read with `s.value.now()`. When a new value depends on the one before, only one task sets it, or else what another one has just put there is lost. Unlike an end of a channel, a `Latest[T]` can be a parameter or a field in `spec.sa`.

## A thread of its own

`t = start alone f(x)` gives the task a thread of the system for itself. All that `f` calls and waits for happens on that thread. Tasks that `f` starts are ordinary ones.

Tasks that compute for long share the processors with the others: when a connection or a timer waits, one of them makes room within a few milliseconds. `alone` is for what must not wait even that long, such as sound.

## Memory

The compiler knows how much stack a task needs, and gives it exactly that. For a function that calls itself it cannot know, so such a task gets 8 MB of addresses, of which only the pages that were used take memory.

A program that needs more memory or stack than there is ends with `no memory` or `no stack`. A guarded task ends alone instead:

```python
    t = start guarded parsed(text)
    match t.wait():
        case Ok(tree):
            return shown(tree)
        case Err(why):
            return "too deep"
```

`wait` then gives a `Result`, whose only `Err` is `Exhausted`, a case of `Problem` in `std.errors`. By that time all that the task owned is freed, its files and connections are closed, and its ends of channels are given up. A task that a guarded one started, and that is not guarded itself, passes its own failure on to the one that waits for it.

For an `f` that gives nothing, `start guarded f(x)` can stand on a line of its own, and nobody is told of a failure. This is how the servers in `std.net.http` run each connection and each request over HTTP/2, so a request that needs too much closes its connection, or its stream, and the others go on.
