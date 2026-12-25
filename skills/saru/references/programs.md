# Packages, programs and services

## Packages

`saru.mod` lists the packages that a package uses:

```
toml = github.com/owner/saru-toml 1.2.0   # from git tag v1.2.0
shapes = ../shapes                        # on this machine
```

`saru add DIR github.com/owner/saru-toml` writes the first line with the newest version, and `@1.2.0` after the source chooses one. `--as NAME` chooses the name. `use toml` then gives the names of the package's main directory as `toml.NAME`, and `use toml.dates` those of its directory `dates/`.

`saru.sum` has a digest of each version of each package from elsewhere that is needed, directly or through another package, also through one in a `../` directory:

```
github.com/owner/saru-toml 1.2.0 sha256:4f0c...
```

Only `saru add` writes it, and it belongs in the repository next to `saru.mod`. A digest says what the version held when it was first added. `check`, `run`, `build` and `perf` refuse a package that has no line there or has another digest, and `add` never replaces the digest of a version that is still needed.

After a change to a `saru.mod` by hand, `saru add` brings `saru.sum` up to date. Name a package that is listed already, by its `../` path or as `SOURCE@VERSION` with the version it has, so that no version changes.

- Versions with the same first number promise to be compatible, and below 1.0.0 those with the same second number. When several packages need versions of one package that are compatible, all get the newest of these. Versions that are not compatible exist side by side, with types of their own.
- To publish a version, push a tag such as `v1.2.0`. A package that others fetch cannot need a `../` path.
- A package cannot use `std.syscall`, so one that has to do with the outside, such as a database client, describes the conversation: from its state and the bytes that came, it computes the next state and the bytes to send. The program that uses it does the sending through `std.os`.

## Files in a program

`embed("logo.png")` in code is what a file of the package holds, as a `view Bytes`. The path is written out and starts at the directory of the file that names it. `embed("assets/")`, with `/` at its end, is a tar archive of all files below a directory, except those whose names, or the names of whose directories, begin with a dot. The bytes are part of the program, so nothing is read when it runs, and of a package that others fetch they come along. `tar.open(io.Buffer.of(embed("assets/")))` from `std.archive.tar` makes a tree of such a directory, where `read` and `list` find its files.

A proof knows how many bytes there are, but not which. `spec.sa` cannot name such a file.

## Functions as programs

`saru build DIR FUNCTION` makes an executable of a function that `spec.sa` declares. An `int` parameter is read from an argument, a `Bytes` parameter from the file its argument names (`-` is standard input), and a last `List[int]` parameter from all remaining arguments. The result is printed.

`saru run DIR FUNCTION ARGUMENTS` builds and runs it in one step, and `saru perf` with the same arguments shows which lines take the time. Time spent in the runtime, such as copying or growing a sequence, counts for the line that caused it. An input that keeps the program busy for 50 ms or more gives the clearest picture.

A `require` is checked when the program starts, so it may use only comparisons of numbers and lengths.

A program exits with 2 when its arguments cannot be read, 3 when they break its `require`, 4 when memory runs out, 5 when the stack does, 6 when a service cannot use its port or its log, 7 when every task [waits](tasks.md#when-every-task-waits), and 8 when the processor is older than x86-64-v3. With `--check-memory`, `run` and `build` make a program that also overwrites freed memory and exits with 9 if any is left at the end. `build --target` builds for another system: `macos-arm64`, `linux-arm64` or `linux-x86-64`.

## Programs that use the system

A function of the kind above only computes. A program that reads and writes files, talks over the network or needs the time is declared in `spec.sa`, as a function of its state and of what happened last:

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

`step` gives the next state and one thing to ask of the system. The first event is `Begin` with the arguments, and each later event tells how the last request turned out. `std/os/spec.sa` lists all requests and events. That of a request that failed is `Failed(why)`, where `why` is a `Problem` of `std.errors`. Those for the network, the clock and random bytes are in `std.net`, `std.time` and `std.crypto.rand`, as in `os.Net(net.Connect("example.com", 80))`. The implementation is a struct that `implements notes` and has `start` and `step`, and stands for the state. `examples/tasks` shows one.

Laws can speak of `step`, and of `notesAfter(events)`, the state after any events. That is how `examples/tasks` states that no answer of the system makes it lose a task.

`saru run DIR notes ARGUMENTS` passes the arguments on. The program ends with the code in `Done`, which it chooses besides those above.

## What a call did outside

In an `ensure`, `acts` is the list of all that the call did over the network, in order. `std/outside/spec.sa` has the type of an act and functions that count them:

```python
use std.net
use std.outside

fn ask(place: Bytes, data: Bytes) -> bool:
    ensure outside.dials(acts) == 1
    ensure not result or acts == [
        outside.Dialed(outside.plain(place)), outside.Sent(outside.plain(place), data)
    ]
```

The list has everything, so what a promise does not allow is refused: a second connection, data sent twice, or a failure without a try. Only the standard library adds to it. Code and proofs can read `acts` too, in an `assert` or an `invariant`. A loop that does something outside needs an invariant about it.

- A function that promises nothing about `acts` may have done anything, so a caller can promise nothing of its own.
- A task that a function starts is one act, `Began`, and what the task does is not in the list.
- Files, programs and the clock are not in it, and neither is the end of a connection whose value is given up.
- Where a call goes through an interface, the promise of the interface has to speak of `acts`.

A promise that covers reuse or repetition compares `acts` with what was there before. `Client` in `std/net/http/spec.sa` does so for connections that wait.

## Servers

A server starts a task for each connection, and the task is plain code that reads, writes and waits:

```python
impl echo() -> bool:
    return listen("127.0.0.1:8080") is Ok

fn listen(address: Bytes) -> Result[Nothing, errors.Problem]:
    l = try net.listen(address)
    for c in l:
        start talk(c)
    return Ok

fn talk(take given: net.Conn):
    mut c = given
    c.setTimeout(60000)
    for data in c:
        sent = c.write(data)
        if sent is Err:
            return
```

A connection is closed when its owner gives it up. The loop over a listener ends when another task calls `l.shutdown()`, and the function then waits for the connections that are open.

For HTTP, a type `implements http.Handler`:

```python
type Hello(greeting: Bytes)

struct Hello implements http.Handler:
    greeting: Bytes

    fn right(self, r: http.Request, a: http.Response) -> bool:
        return a.status == 200

    fn serve(self, r: http.Request, client: net.Addr) -> http.Response:
        mut page = self.greeting.clone()
        page.append(r.path)
        return http.Response(200, http.Plain, [], page)

impl hello() -> bool:
    return http.listenAndServe("127.0.0.1:8080", Hello("hello ")) is Ok
```

`right` says which answers are right for a request, and `serve` is proved to give one. `client` is where the request came from, which `client.text()` writes. Many tasks call `serve` at once and only read the handler. What changes belongs to one task that the handler asks through a `Sender` in a field, as [a server that answers](tasks.md#the-usual-programs) does; a type with such a field is declared next to its `struct`, because `spec.sa` says nothing of channels. `examples/poll` shows this together with `http.serve`, which takes a listener that can be shut down. `http.serveWithin` also takes limits of time.

An answer has a status, the kind of its body, more headers and the body. `http.isSafe` must hold for it, which the literal cases prove by themselves: names and values of headers are plain text, and the headers that say where a message ends are not among them. `http.header(r, name)` and `http.cookie(r, name)` read what came with a request.

To ask other servers, `http.get(address)` gives the reply to a single request. `http.client()` makes a client that keeps cookies and connections between requests and uses the proxy that the environment names, and `http.clientWith(hops, ms, most, proxy, jar)` one with limits, a proxy and cookies of your own; `c.send(e)` takes an `http.Errand`, which `http.errand(method, address, kind, body)` makes, and `c.open(e)` leaves the body to be read piece by piece with `c.read`. Forms with files are in `std.mime.multipart`, cookies in `std.net.http.cookiejar`.

For HTTPS, `tls.identity` makes an identity from the bytes of a file with certificates and one with their key, both in PEM. `http.listenAndServeSecure(address, tls.config([id], []), h)` then serves with it, and `http.serveSecure` takes a listener. Clients that know HTTP/2 use it, unless the second argument of `tls.config` names protocols without `h2`. With several identities, a client is shown the one for the host that it asks for. `clients` in a `tls.Config` says which clients have to show a certificate, and with `keys` a client that comes back is known by a ticket. A client that shows a certificate, trusts others than the system does, or comes back with a ticket gives `net.Terms` to `net.dialSecureWith`, or to `secureBy` of an `http.Client`.

A service, below, is the choice when the state must survive a restart or laws are to speak of it. It answers one request after the other.

## Services

A line in `spec.sa` makes a service of three functions of that file:

```python
use std.net.http

service online = http.Server(openShop, look, act)
```

`openShop()` is the state at the start. `look(state, request)` answers a `GET` or `HEAD` and changes nothing. `act(state, request)` answers any other request and gives an `http.Step` with the new state. The implementation is a struct that `implements online` and has `start`, `look` and `act`, and stands for the state. `examples/shop/online.sa` shows one.

`saru run DIR online 8080 shop.log` starts it, with its port and the file of its log. A port alone answers this machine only, and `0.0.0.0:8080` lets others in. A connection that does nothing for a minute is closed.

The server in `std.net.http` adds each request that may change something to the log, and syncs the log before it sends the answer. When it starts, it runs the requests in the log again and drops an incomplete one at the end. Both are proved, on the contracts of `std/syscall`.

Such a log grows for as long as the service runs. With a fourth function the service saves its state now and then, and the log begins anew behind it:

```python
fn loaded(saved: Bytes) -> Option[Notes]:
    if len(saved) < 4:
        return None
    return Some(Notes(binary.big(saved, 0, 4), saved[4:]))

service notes = http.Server(none, look, act, loaded)
```

`loaded` says which state a saved text stands for. The struct then has `save(self) -> Option[Bytes]`, which is proved to give a text that stands for its state, or `None` when it cannot, and `load(saved: Bytes) -> Option[Self]`, which reads one. Laws still speak of `notesAfter(log)`, for the state that a saved text gives is one that requests have led to.
