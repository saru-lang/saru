# Packages, programs and services

## Packages

`attest.deps` lists the packages from elsewhere that a package uses:

```
toml = github.com/owner/attest-toml 1.2.0 sha256:4f0c...   # from git tag v1.2.0
shapes = ../shapes                                         # on this machine
```

`attest add DIR github.com/owner/attest-toml` writes the first line with the newest version, and `@1.2.0` after the source chooses one. `--as NAME` chooses the name. `use toml` then gives the names of the package's main directory as `toml.NAME`, and `use toml.dates` those of its directory `dates/`.

- Versions with the same first number promise to be compatible, and below 1.0.0 those with the same second number. When several packages need versions of one package that are compatible, all get the newest of these. Versions that are not compatible exist side by side, with types of their own.
- To publish a version, push a tag such as `v1.2.0`. A package that others fetch cannot need a `../` path.
- A package cannot use `std.syscall`, so one that has to do with the outside, such as a database client, describes the conversation: from its state and the bytes that came, it computes the next state and the bytes to send. The program that uses it does the sending through `std.os`.

## Functions as programs

`attest build DIR FUNCTION` makes an executable of a function that `spec.pavo` declares. An `int` parameter is read from an argument, a `Bytes` parameter from the file its argument names (`-` is standard input), and a last `List[int]` parameter from all remaining arguments. The result is printed.

`attest run DIR FUNCTION ARGUMENTS` builds and runs it in one step, and `attest perf` with the same arguments shows which lines take the time. Time spent in the runtime, such as copying or growing a sequence, counts for the line that caused it. An input that keeps the program busy for 50 ms or more gives the clearest picture.

A `require` is checked when the program starts, so it may use only comparisons of numbers and lengths.

## Programs that use the system

A function of the kind above only computes. A program that reads and writes files, talks over the network or needs the time is declared in `spec.pavo`, as a function of its state and of what happened last:

```python
use std.os

type State = Fresh | Showing | Ending(code: int)

fn start() -> State:
    return Fresh

fn step(s: State, e: os.Event) -> os.Next[State]:
    match s:
        case Fresh:
            return os.Next(Showing, os.Read("notes.txt"))
        case Showing:
            match e:
                case Got(data):
                    return os.Next(Ending(0), os.Print(data))
                case _:
                    return os.Next(Ending(1), os.Warn("cannot read notes.txt\n"))
        case Ending(code):
            return os.Next(s, os.Done(code))

program notes = os.Program(start, step)
```

`step` gives the next state and one thing to ask of the system. The first event is `Begin` with the arguments, and each later event tells how the last request turned out. `std/os/spec.pavo` lists all requests and events. Those for the network, the clock and random bytes are in `std.net`, `std.time` and `std.crypto.rand`, as in `os.Net(net.Connect("example.com", 80))`. The implementation is a struct that `implements notes` and has `start` and `step`, and stands for the state. `examples/tasks` shows one.

Laws can speak of `step`, and of `notesAfter(events)`, the state after any events. That is how `examples/tasks` states that no answer of the system makes it lose a task.

`attest run DIR notes ARGUMENTS` passes the arguments on. The program ends with the code in `Done`.

## Services

A line in `spec.pavo` makes a service of three functions of that file:

```python
use std.net.http

service online = http.Server(openShop, look, act)
```

`openShop()` is the state at the start. `look(state, request)` answers a `GET` or `HEAD` and changes nothing. `act(state, request)` answers any other request and gives an `http.Step` with the new state. The implementation is a struct that `implements online` and has `start`, `look` and `act`, and stands for the state. `examples/shop/online.pavo` shows one.

The server in `std.net.http` adds each request that may change something to the log, and syncs the log before it sends the answer. When it starts, it runs the requests in the log again and drops an incomplete one at the end. Both are proved, on the contracts of `std/syscall`.
