# Fast code

`spec.sa` is written to be read: it says what the answer is in the plainest way. The code owes it the answer and nothing of the way. So choose the algorithm and the data structures as if there were only a description in words, and let the proof show that both give the same.

## From a promise to an algorithm

<!-- main.sa:
fn main(args: List[bytes]) -> int:
    names: List[string] = ["ann", "bob"]
    return 1 if isUnique(names) else 0
-->
```python spec.sa
fn isUnique(names: List[string]) -> bool:
    return all(not names[i] in names[:i] for i in range(len(names)))
```

```text
spec.sa:2: slow: isUnique runs as spec.sa says it, and goes through names for each of names; write an impl: fill a Set or a Map once and ask that (saru doc guide performance)
```

This runs as it stands, and compares each name with all before it. With a set, 20,000 names take 11 ms in place of 416 ms. Ten times as many names take 0.2 s, while the promise as it stands makes a hundred times as many comparisons:

```python unique.sa
impl isUnique(names: List[string]) -> bool:
    mut seen: Set[string] = Set.new()
    for i, name in names:
        invariant all(not names[k] in names[:k] for k in range(i))
        invariant all(name in seen for name in names[:i])
        invariant all(name in names[:i] for name in seen)
        if name in seen:
            return false
        _ = seen.add(name.clone())
    return true
```

The first invariant is the promise for the part that is done. The others say what the faster structure stands for: `seen` has the names before `i`, and no more. Most fast code is proved with these two kinds.

A copy of the promise is proved at once, which says nothing about its speed. Before you leave a function without an `impl`, or write one that follows the promise line by line, look for these forms:

| In the promise | In the code |
| --- | --- |
| `x in xs`, `count` or `index` for each element of a list | A `Set` or a `Map` that is filled once |
| `all` or `any` over pairs of elements | Sort once and compare neighbours, or a `Map` |
| A function that calls itself with `xs[1:]` or `n - 1`, or twice | A loop with variables for what is known so far, or a list of the results that come again |
| `a + b` for lists or texts, again and again | One list that grows with `push` and `append` |
| `filter`, `map` and `sum` behind each other | One loop, which can also stop early |
| The smallest or the next of many, while they change | `std::collections::heap` or `std::collections::sorted` |
| Values that are taken from the front, or changed in the middle | A type that is stored in another way (`saru doc guide types`) |

A promise that takes few steps for any input needs no other code: `n % 2 == 0` is as fast as it gets.

`check` lists as `slow` two of these forms where they cost time in any program: a list that is searched for each element of another one, and a function that calls itself twice for nearly as much. It looks only at what runs, and says nothing of the others, since for a few elements they are as good.

## A heap in an order of its own

A heap has its elements in the order that their type says with `before`. To a promise it is a sorted list:

```python spec.sa
type Job(due: int, id: int) implements Ordered:
    fn before(self, b: Job) -> bool:
        return self.due < b.due or self.due == b.due and self.id < b.id

fn next(jobs: List[Job]) -> Option[Job]:
    return Some(jobs.sort()[0]) if len(jobs) > 0 else None

law nothingIsSooner(jobs: List[Job], job: Job):
    require job in jobs
    ensure next(jobs) is Some and not job.before(next(jobs).value)
```

```python next.sa
use std::collections::heap

impl Job:
    proof oneWay(self, b: Job):
        pass

    proof leadsOn(self, b: Job, c: Job):
        pass

    proof decides(self, b: Job):
        pass

impl next(move jobs: List[Job]) -> Option[Job]:
    mut waiting = heap.Heap.from(jobs)
    if waiting.len() == 0:
        return None
    first = waiting.pop()
    return Some(first)

proof nothingIsSooner(jobs: List[Job], job: Job):
    List.sortHas(jobs, job)
    isNotSooner(jobs.sort(), job)

lemma isNotSooner(waiting: List[Job], job: Job):
    require waiting.isSorted() and job in waiting
    ensure not job.before(waiting[0])
    i = waiting.index(job)
    List.sortedFirst(waiting, i.value)
```

`isNotSooner` speaks of any sorted list. The same steps within a function that holds the heap run into the limit, because each claim there also sees what a heap is made of. After `push`, the law `heap.withValueHasIt` says what is in it.

## Copies

- A parameter that the `impl` keeps is `move`, and one that it only reads needs nothing. `clone()` makes no copy if nobody needs the original afterwards, or if the copy is only read while the original stays as it is. What costs is to keep an old value while the new one changes: a loop with `kept = row.clone()` that reads `kept` after a change of `row` copies all of `row` in each round.
- An `impl` can give back a view where the promise says `T`.
- `reserve(n)` ahead of a loop that adds `n` elements to a list or a `Map` saves the copies that growing takes.
- A list, `bytes` or a `string` that a loop fills again each time is made once ahead of it and emptied with `clear()`, which keeps its memory.
- `s.lines()` and `s.split(",")` copy each part of a `string`. `s.bytes.lines()` and `s.bytes.split(",")` give views, and `csv.Reader` reads a file row by row into one list.
- `counts.indexOrAdd(word, 0)` looks a key of a `Map` up once, adds it with a copy of the key if it is missing, and gives its place. A key can be a view too: a `Map[view string, int]` copies none.

## Measure

`saru perf DIR ARGUMENTS` runs the program and shows the lines that take the time, those of `spec.sa` too. Use an input as large as it will be and that takes 50 ms or more, since most of these mistakes cannot be seen with ten elements. If a line of `spec.sa` stands high in the list, the function has no `impl` of its own and needs one. Below the lines stands which changes of a `Shared` made a copy because it had other owners, how often and of how many bytes.
