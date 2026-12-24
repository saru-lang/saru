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

Any function can be started, and none is written differently for it. A task costs little: a million that are started and waited for take about 20 ms, and one that waits takes from a few hundred bytes. The program runs them on all processors. While a task waits for a time, a connection or another task, its processor does something else.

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

A function that may never end, because it waits for the system or calls one that does, promises nothing until its task was waited for. After `t.wait()` its `ensure` is known if `t` is the variable that it was started in. Out of a list, only what the type of the result says is known, so give such a function a result with an `invariant`.

## What a task may use

Tasks share nothing that can change, so there are no locks and no races.

| Argument | What happens |
| --- | --- |
| a number, or a record without lists | is copied |
| lent for reading | stays lent until the task was waited for; changing, moving or freeing it before that is an error |
| `take` | moves into the task |
| `mut` | is refused |

The result cannot be a view.

A task ends within the function that started it. One that nobody has waited for is waited for at the end of its scope, on every path, and when another value takes its place. So what it reads outlives it.

`Task[T]` is the type of a task, and `Task` that of one that gives nothing. A task stands in a variable, in a list that is a variable, or in a `take` parameter. It can be moved and waited for once, and nothing else can be done with it. It comes out of a list by `x = ts.pop().wait()` or `t = ts[i].replace(start f(x))`.

## A thread of its own

`t = start alone f(x)` gives the task a thread of the system for itself. All that `f` calls and waits for happens on that thread. Tasks that `f` starts are ordinary ones.

A task keeps its processor until it waits or ends. When as many tasks as there are processors compute for a second, the others stand still for that second, and so do their timers and connections. `alone` is for what has to go on meanwhile, such as sound.

## Memory

The compiler knows how much stack a task needs, and gives it exactly that. For a function that calls itself it cannot know, so such a task gets 8 MB of addresses, of which only the pages that were used take memory. A task that needs more ends the program with `no stack`.
