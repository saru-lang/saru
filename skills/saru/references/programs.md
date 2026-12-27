# Packages, programs and servers

## Packages

`saru.toml` says what a package is and what it needs:

```toml
[package]
name = "weather"
saru = "0.4.0"

[dependencies]
toml = "github.com/owner/saru-toml 1.2.0"   # from git tag v1.2.0
shapes = "../shapes"                        # on this machine

[replace]
"github.com/owner/base" = "../base"
```

- `name` is what `saru add` calls the package where nobody chooses another name.
- `saru` is the version of Saru that the package was written for. An older one refuses the package. Any other tries, and names that version if something in the package is wrong.
- `[dependencies]` has what the package itself needs, by the name that `use` lines begin with. `use toml` gives the names of the package's main directory as `toml.NAME`, and `use toml::dates` those of its directory `dates/`.
- `[replace]` puts a directory or `"SOURCE VERSION"` in the place of a package wherever it is needed, also by other packages, such as a repaired copy. It counts only in the package at hand.

All of it can be left out, and a package that needs no other can do without the file. It takes these keys and no others, with texts in double quotes.

These commands are about the package in the current directory, or in `DIR` with `-C DIR`:

| Command | What it does |
| --- | --- |
| `saru add github.com/owner/saru-toml` | Writes the line for a package with its newest version. `@1.2.0` after the source chooses one, also an older one, and `--as NAME` the name |
| `saru remove toml` | Takes the line away. Here and below, a package is given by its name or its source |
| `saru update` | Gives all packages in `[dependencies]` their newest versions, and `saru update toml` only one. `@1.3.0` chooses the version |
| `saru update github.com/owner/base` | Upgrades a package that only others need: it gets a line of its own, with the newest version that is compatible with the one in use |
| `saru pkg deps` | Shows the tree of packages and what each asked for. `saru pkg deps toml` shows who needs that one |

`add` and `update` check the package with the new versions first. If that fails, they say which package does not work with which, and change no file. So add a package before code calls it in ways that are not proved yet. When they succeed, they list each package whose version changed with the files of its specs that differ, and older versions that stay in use beside a new one.

`saru.lock` has a digest of each version of each package from elsewhere that is needed, directly or through another package, also through one in a `../` directory:

```
github.com/owner/saru-toml 1.2.0 sha256:4f0c...
```

Only these commands write it, and it belongs in the repository next to `saru.toml`. A digest says what the version held when it was first added. `check`, `run`, `build` and `perf` refuse a package that has no line there or has another digest, and no command replaces the digest of a version that is still needed.

After a change to a `saru.toml` by hand, `saru add` brings `saru.lock` up to date. Name a package that is listed already, by its `../` path or as `SOURCE@VERSION` with the version it has, so that no version changes.

- Versions with the same first number promise to be compatible, and below 1.0.0 those with the same second number. When several packages need versions of one package that are compatible, all get the newest of these. Versions that are not compatible exist side by side, with types of their own.
- To publish a version, push a tag such as `v1.2.0`. A package that others fetch cannot need a `../` path.
- A package uses the network, files and other programs through `std::net`, `std::fs` and the rest of the library, as a program does. A driver for a database holds a `net.Stream`, for example. Only what is in `std::internal` is closed to it. What it sends can be promised with `effects`.

## Programs

A directory with a file `main.sa` is a program, and any other is a library. The program begins at the function `main` of that file:

```python
use std::errors
use std::fs
use std::os

fn main(args: List[bytes]) -> Result[Void, errors.Problem]:
    for i in range(len(args)):
        data = try fs.read(args[i])
        try os.output().write(data)
    return Ok
```

`args` are the arguments after the program's name. A `main` that gives a `Result` ends with 0, or tells why it failed on the standard error and ends with 1. One that gives an `int` chooses the code itself, from 0 to 255, and one that gives nothing ends with 0. [Options](#options) are read from them by `std::cli`.

`log.print("listening", [log.field("port", 8080)])` of `std::log` writes a line with the time and a level to the standard error. A `log.Logger` writes to a file, leaves out the levels below one, or writes `log.Pairs` or `log.Json` for other programs. `logger.withFields(fields)` gives another one for the same file, such as one for each request, and opens nothing.

`main` promises nothing, because nobody calls it, so `spec.sa` cannot declare it, and a directory that has no other promises needs no `spec.sa`. It is proved like all code: it has to meet the `require` of whatever it calls. Keep it to reading, calling and writing, and put what matters into functions with promises, as `examples/tasks` does. Its `after` says what tasks there are after a command, and a `law` that none is lost.

`saru run DIR ARGUMENTS` proves and runs it, and `saru build DIR` writes an executable. `saru perf` with the arguments of `run` shows which lines take the time. Time spent in the runtime, such as copying or growing a sequence, counts for the line that caused it. An input that keeps the program busy for 50 ms or more gives the clearest picture.

Several programs that share code are directories next to each other, whose `saru.toml` names the library, as in `stock = "../stock"`. A program can also lie in a directory of the library itself, whose `saru.toml` then says `stock = ".."`.

## Options

A type that `implements cli.Coded` has a field for each option, and the program gives the values that hold where nobody says otherwise:

```python
use std::cli
use std::os

type Options(maxSize: int, isRecursive as "r, recursive": bool, name: Option[string]) implements cli.Coded

fn main(args: List[bytes]) -> int:
    usual = Options(100, false, None)
    match cli.parseAs(usual, args):
        case Ok(Command(options, files)):
            return copyAll(options, files)
        case Ok(Help):
            about = ["leave out what is larger", "go into directories", "only what has this name"]
            return 0 if os.output().write(cli.help("copy", usual, about, "FILE...")) is Ok else 1
        case Err(why):
            _ = os.errorOutput().write(f"{why.text()}\n")
            return 2
```

- Options are written as GNU has them: the field `maxSize` is `--max-size 3` or `--max-size=3`, and a field `n` is `-n 3` or `-n3`. `as "r, recursive"` gives an option several names, of which those with one letter have one `-`.
- A `bool` is a switch. `-rq` is `-r -q`, and `--quiet=false` turns off what is on where nobody says otherwise.
- Options may stand before, between and after the arguments, and `--` ends them. `-` is an argument, and so is a number below zero if no option is a digit.
- `--help` and `-h` give `Help`, unless a field has that name. A failure names the option as the person wrote it: `--max-size is not a whole number`.
- `cli.parse(options, args)` does the same for a list of `cli.CommandOption`, for options that are known only when the program runs.

## Files in a program

`embed("logo.png")` in code is what a file of the package holds, as `view bytes`. The path is written out and starts at the directory of the file that names it. `embed("assets/")`, with `/` at its end, is a tar archive of all files below a directory, except those whose names, or the names of whose directories, begin with a dot. The bytes are part of the program, so nothing is read when it runs, and of a package that others fetch they come along. `tar.open(io.Buffer.from(embed("assets/")))` from `std::archive::tar` makes a tree of such a directory, where `read` and `list` find its files.

A proof knows how many bytes there are, but not which. `spec.sa` cannot name such a file.

## Functions as programs

In a directory without `main.sa`, `run`, `build` and `perf` take the name of a function that `spec.sa` declares after `DIR`. An `int` parameter is read from an argument, a `bytes` parameter from the file its argument names (`-` is standard input), and a last `List[int]` parameter from all remaining arguments. The result is printed.

A `require` is checked when the program starts, so it may use only comparisons of numbers and lengths.

A program exits with 2 when its arguments cannot be read, 3 when they break its `require`, 4 when memory runs out, 5 when the stack does, 7 when every coroutine [waits](coroutines.md#when-every-coroutine-waits), and 8 when the processor is older than x86-64-v3. With `--check-memory`, `run` and `build` make a program that also overwrites freed memory and exits with 9 if any is left at the end. `build --target` builds for another system: `macos-arm64`, `linux-arm64` or `linux-x86-64`.

## What a call did outside

In an `ensure`, `effects` is the list of all that the call did over the network and with files, in order. It needs no `use` line. It has methods that count and pick, and the kinds of effects are written with `effects.` ahead. `saru doc DIR std::builtin::effects` lists both:

```python
use std::net

fn ask(place: bytes, data: bytes) -> bool:
    ensure effects.connects() == 1
    ensure not result or effects == [
        effects.Connected(effects.plain(place)), effects.Sent(effects.plain(place), data)
    ]
```

The list has everything, so what a promise does allow is not refused: a second connection, data sent twice, or a failure without a try. Only the standard library adds to it. Code and proofs can read `effects` too, in an `assert` or an `invariant`. A loop that does something outside needs an invariant about it.

To proofs, it is a `List[effects.Effect]`. A parameter that takes such a list has another name, such as `did`, because `effects` as a parameter hides `effects.Sent`:

```python
fn isPolite(did: List[effects.Effect]) -> bool:
    return did.connects() <= 1 and did.isSecret()
```

- A function that promises nothing about `effects` may have done anything, so a caller can promise nothing of its own.
- A coroutine that a function starts is one effect, `effects.Began`, and what the coroutine does is not in the list.
- Programs, the clock and the log are not in it, and neither is the end of a connection or a file whose value is given up.
- Where a call goes through an interface, the promise of the interface has to speak of `effects`.

A promise that covers reuse or repetition compares `effects` with what was there before. `Client` in `std/net/http/spec.sa` does so for connections that wait.

### Data that survives a loss of power

What was done with files is a list of steps, `effects.steps()`, and `std::fs::disk` says what a disk has after them. The disk is a `ghost` parameter. As `effects` are in order, what holds after each first part of the steps holds whenever the power fails:

```python
fn add(mut log: Log, record: bytes, ghost before: disk.Disk) -> Result[Void, errors.Problem]:
    require isOpen(log, before) and not '\n' in record
    ensure disk.isCommit(log.file.id, record + "\n", result is Ok, effects.steps())
    ensure result is Err or isOpen(log, disk.after(before, effects.steps()))
```

- `examples/log` has all of it: a log that adds records, the law that they survive, and how it opens what a loss of power has left.
- `fs.write` replaces a whole file. `disk.replacedWhole` says that the old or the new content is there at any time. The new one is sure to be there once the directory is synced too, by `sync` of a file that `fs.open` gives for it, as `disk.directoryKeeps` says. A directory that you made needs the same for the one above it.
- After a `sync` that failed, a second one proves nothing. Read the file anew.
- What was read is what the disk has only if nobody else changed the file. A promise about it says so with `disk.canExplain`.

## Time

`std::time` has a type for a moment, `time.Time`, and one for a length of time, `time.Duration`. The whole library takes and gives these two, and a number is neither of them:

```python
type Entry(value: bytes, until: time.Time)

const patience = 30 * time.second

fn kept(move value: bytes) -> Entry:
    return Entry(value, time.now() + 5 * time.minute)

fn isFresh(e: Entry) -> bool:
    return time.now() < e.until

fn measured(xs: List[int]) -> string:
    began = time.monotonic()
    work(xs)
    return (time.monotonic() - began).text()
```

- `d // time.millisecond` is how many whole milliseconds `d` has, and `d / time.second` its seconds as a float. A number becomes a length by a product: `n * time.millisecond`.
- `t.toUnix(time.second)` counts the seconds since 1970, and `time.fromUnix(n, time.second)` is the way back. Both take `time.millisecond` and `time.microsecond` too.
- Sums need no proof that they fit. A `Time` lies in the years 1 to 9999 and a `Duration` has at most 292 years, and what would lie beyond is the last value there is. So `(t + d) - t == d` has a condition, which the law `time.thereAndBack` states.
- `time.now()` is a `Time` and may jump when somebody sets the clock. `time.monotonic()` measures, so it gives a `Duration`, and the check refuses to compare the two.
- As a limit, `time.zero` or less has already passed, and `time.longest` never does. `c.setDeadline(time.last)` takes a deadline away.
- `time.Moment` is what clocks and calendars show at a place: `t.toMoment(2 * time.hour)`, and `m.toTime()` back.
- `berlin = try time.zone("Europe/Berlin")` knows the clocks of a place. `berlin.toMoment(t)` shows a time there, and `berlin.toTime(m)` is the way back, whatever the offset of `m`. For an hour that comes twice it gives the first, and one that is left out goes on with the offset before it. `berlin.timesOf(m)` gives all of them, none, one or two. `time.local()` is the zone of this computer or of the variable `TZ`, and can fail.
- `time.Date` has an order and a text such as `2026-12-23`. `d.weekday()` gives 0 for Sunday, and `d.toDayNumber()` counts days for differences.
- `m.format("%-d. %B %Y, %H:%M")` writes a moment, and `time.parse(text, layout)` gives an `Option` of one. The layouts are those of C and Python, and `saru doc DIR std::time` lists the pieces. `time.rfc3339`, `time.dateTime`, `time.dateOnly` and `time.timeOnly` are the usual ones. A wrong literal is refused by the check. For a layout that comes from outside, ask `if time.isLayout(layout)`.
- `t.text()` and `d.text()` write a `Time` and a `Duration` as `f"{t}"` does, and `time.parseTime` and `time.parseDuration` read that.

## Servers

A server starts a coroutine for each connection, and the coroutine is plain code that reads, writes and waits:

```python
impl echo() -> bool:
    return listen("127.0.0.1:8080") is Ok

fn listen(address: bytes) -> Result[Void, errors.Problem]:
    l = try net.listen(address)
    for c in l:
        spawn talk(c)
    return Ok

fn talk(move given: net.Connection):
    mut c = given
    c.setTimeout(time.minute)
    for data in c:
        sent = c.write(data)
        if sent is Err:
            return
```

An address to listen at always has a host and a port. `127.0.0.1:8080`, `[::1]:8080` and `localhost:8080` are for this computer only, and `0.0.0.0:8080` and `[::]:8080` for every network that it has. `8080` and `:8080` fail with `NoHost` wherever a program listens or takes datagrams, before anything is opened, and the text of that names both ways. With port 0 the system picks one.

A coroutine without a name that runs out of memory [ends alone](coroutines.md#when-a-coroutine-fails), so one client cannot stop the server. A connection is closed when its owner gives it up. The loop over a listener ends when another coroutine calls `l.stop()`, and the function then waits for the connections that are open.

For HTTP, a type `implements http.Handler`:

```python
type Hello(greeting: string) implements http.Handler

impl Hello:
    greeting: string

    fn isRight(self, request: http.Request, response: http.Response) -> bool:
        return response.status == 200

    fn serve(self, request: http.Request, client: net.Address) -> http.Response:
        return http.Response(200, http.Plain, [], f"{self.greeting}{request.target}")

impl hello() -> bool:
    return http.serveAt("127.0.0.1:8080", Hello("hello ")) is Ok
```

`isRight` says which responses are right for a request, and `serve` is proved to give one. `client` is where the request came from, which `client.text()` writes. Many coroutines call `serve` at once and only read the handler. What changes is read from a `Share[Latest[T]]` in a field if it is [replaced as a whole](coroutines.md#the-latest-value), or else belongs to one coroutine that the handler asks through a `Sender` in a field, as [a server that answers](coroutines.md#the-usual-programs) does; a type with a `Sender` in a field is declared next to its `impl`, because `spec.sa` says nothing of channels. `examples/poll` shows this. `http.serve` takes a listener that can be shut down. `http.serveWith` also takes limits of time.

A response has a status, the kind of its body, more headers and the body. `isSafe` must hold for it, which the literal cases prove by themselves: names and values of headers are plain text, and the headers that say where a message ends are not among them. `request.header(name)` and `request.cookie(name)` read what came with a request. A server gives a cookie with the header `Set-Cookie` and `cookie.newCookie(name, value).encode(now)`. Such a cookie goes only to this host and over HTTPS, scripts cannot read it, and other sites cannot send it with what they post. On a `mut` one, `crumb.isSecure = false` and the like change that.

`request.method`, `request.target` with the query, and `request.path()` without it are strings of visible ASCII signs, because a request with others gets 400, so they can stand in a log as they are. The body, the values of headers and cookies, and what percent signs stand for, as `request.field` and `request.part` give them, are `bytes`. `string.of` says whether they are text.

Several pages and more than whole responses are a [web application](#web-applications).

To send requests to other servers, `http.get(address)` gives the response to a single one. `http.newClient()` makes a client that keeps cookies and connections between requests and uses the proxy that the environment names. What should be different is named, as in `http.newClient(mostRedirects = 0, timeout = time.minute, proxy = http.Direct)`, and `client.setJar(jar)` gives it other cookies. `client.send(request)` takes an `http.ClientRequest`, which `http.newClientRequest("GET", address)` makes, also with the type of a body and the body, and `client.open(request)` leaves the body to be read piece by piece with `client.read`. Forms with files are in `std::mime::multipart`, cookies in `std::net::http::cookie`.

For HTTPS, `tls.parseIdentity` makes an identity from the bytes of a file with certificates and one with their key, both in PEM. `http.serveSecureAt(address, tls.newConfig([id], []), h)` then serves with it, and `http.serveSecure` takes a listener and a `Latest[http.ServerTls]`, which `Latest(Share(http.newServerTls(config)))` makes. When certificates are renewed, `by.set(Share(http.newServerTls(next)))` shows the new ones to all who come from then on, and open connections stay as they are. Clients that know HTTP/2 use it, unless the second argument of `tls.newConfig` names protocols without `h2`. With several identities, a client is shown the one for the host that it asks for. `clients` in a `tls.Config` says which clients have to show a certificate, and with `keys` a client that comes back is known by a ticket. A client that shows a certificate, trusts others than the system does, or comes back with a ticket gives `net.ClientTls` to `net.connectTlsWith`, or to `setTls` of an `http.Client`.

When the state must survive a restart, or laws are to speak of it, the choice is a server [that keeps its state](#servers-that-keep-their-state), which responds to one request after the other.

## Web applications

`std::net::http::routes` chooses a handler by method and path. A table of routes is a handler itself, for `std::net::http::stream`:

```python
fn pages(asks: Sender[Ask]) -> routes.Table:
    return routes.newTable([
        routes.get("/", Board(asks.clone())),
        routes.get("/notes/{id}", OneNote(asks.clone())),
        routes.post("/notes", TakeForm(asks.clone())),
        routes.get("/about", routes.Page(about)),
        routes.below("/static", static),
        routes.Route("GET", "/live", websocket.newUpgrade(Live(asks.clone()))),
        routes.below("/api", api(asks)),
        routes.below("/admin", routes.LoginGuard("notes", logins, admin(asks)))
    ])

fn about(request: http.Request) -> http.Response:
    return http.Response(200, http.Html, [], "<p>A board of notes")
```

`stream.serveAt(address, pages(asks))` serves it. `examples/notes` is a whole application.

- `request.part("id")` is the text for `{id}`, without percent signs. It can be any text, also `..` or one with a `/`. `{rest...}` at the end of a path stands for all that follows, also nothing. Its value is safe as a path below a directory: a request with `..`, `%2F` or the like in there gets 404.
- The order of routes means nothing: a text goes ahead of a name, and a name ahead of the rest. Two routes for the same requests, and paths that make no sense, fail as the `require` of `table`. A proof sees that routes are clear for about eighty in one table. More of them go into tables below a path, each made by a function of its own. Ask `if routes.areClear(list)` where a program computes them.
- `routes.get`, `post`, `put`, `patch` and `delete` take an `http.Handler`, whose request has its whole body, up to 1 MiB. `routes.Route(method, path, h)` takes a `stream.Handler`, such as `routes.Whole(handler, most)` with another limit, or `routes.TimeLimit(limit, handler)`, which responds with 503 after so long.
- `static` above is `try files.openDirectory("public")` of `std::net::http::files`, which serves what is below a directory, and `files.newTree(t)` does so for any `tree.Files`, such as `t = try tar.open(io.Buffer.from(embed("assets/")))`. A request for a directory gets its `index.html`. Files that begin with a dot, and links below the directory, are 404. Clients ask each time whether a file has changed; `files.Directory(path, time.hour)` spares them that for an hour. What needs a password lies in a directory of its own, not below one that is open to all.
- `routes.Page(f)` responds with what a function gives. A [function that is kept](types.md#functions-that-are-kept) cannot wait or ask anybody, so a handler that does is a type with what it asks in a field.
- What runs ahead of a handler, or after it, is a type that holds a `stream.Handler` and calls it. As that may hold another one of these, its `serve` begins with `decreases size(self)`:

  ```python
  type Logged(to: stream.Handler) implements stream.Handler:
      fn serve(self, request: http.Request, client: net.Address, mut talk: stream.Talk) -> Result[Void, errors.Problem]:
          decreases size(self)
          served = self.to.serve(request, client, mut talk)
          status = talk.status()
          log.print(f"{request.method} {request.target} {status.value if status is Some else 0}")
          return served
  ```

- `request.field("text")` is a field of a form or of the query, `request.form()` and `request.query()` give all, and `request.login()` the name and password of basic authentication. Compare that with `request.hasLogin(login)`, which tells nobody by its time how much was right.
- `http.redirect("/notes", 303)` sends the browser on. It requires a place without blanks and line breaks, so text from a request goes through `url.encode` first.
- Put `routes.ForgeryGuard([], h)` around an application that knows its users by cookies or a password. It refuses what a page of another site makes a browser send.
- What a browser shows as HTML needs `html.escape` for every text that comes from others, or `html.escapeBytes` where it is still `bytes`, or a template of `std::template::pages`.

### WebSocket

A type that `implements websocket.Handler` of `std::net::http::websocket` talks over a connection, which ends when `talk` returns:

```python
impl Live:
    asks: Sender[Ask]

    fn talk(self, request: http.Request, client: net.Address, socket: websocket.Socket):
        if self.asks.send(Watch(socket.sender())) is Err:
            return
        for m in socket:
            match m:
                case Text(text):
                    _ = add(self.asks, text)
                case Binary(_):
                    socket.close(1003, "only texts")
```

- The loop over `socket` goes over the messages of the other side until it has gone. `socket.send(m)` answers.
- `socket.sender()` is for other coroutines, which send with it at any time. Here the coroutine that has the notes keeps the speakers and tells all of them what is new. It uses `sendWithin(m, time.zero)` and leaves out whoever is too slow, because otherwise one of them holds up all.
- `websocket.newUpgrade(h)` refuses pages of other sites, whose requests come with the cookies of the user. `websocket.Upgrade(h, origins, protocols, most, idle)` names sites that may, protocols, the size of a message and how long a side may be silent before it is asked whether it is there.
- `websocket.connect(url, h, limit)` is a client with the same kind of handler.

## Servers that keep their state

`http.serveLogged(address, file, first)` adds each request that may change something to a file, and syncs the file before it sends the response. When it starts, it takes the state `first`, does the requests in the file again and drops an incomplete one at the end. Both are proved, on the contracts of `std/internal/syscall`. If the file has a whole record that it cannot read, such as a request that an older version took, it does not start: it changes nothing and gives `Err(http.Unreadable(at))` with the byte where that begins. `why.text()` says so in words. The address has a host, [as everywhere](#servers).

The state is a type that `implements http.Server`. `spec.sa` says what its responses are, and which state a list of requests leads to:

```python
fn after(log: List[http.Request]) -> Shop:
    decreases len(log)
    if len(log) == 0:
        return openShop()
    return act(after(log[:len(log) - 1]), log[len(log) - 1]).state

type Online(shop: Shop) implements http.Server:
    fn isAfter(self, saved: bytes, log: List[http.Request]) -> bool:
        return saved == "" and self.shop == after(log)

    fn shown(self, request: http.Request) -> http.Response:
        return look(self.shop, request)

    fn responseTo(self, request: http.Request) -> http.Response:
        return act(self.shop, request).response

    fn canFollow(self, was: Online, request: http.Request) -> bool:
        return self.shop == act(was.shop, request).state
```

Here `look(shop, request)` gives the response to a `GET` or `HEAD`, which changes nothing, and `act(shop, request)` an `http.Step` with the next state and the response to any other request. A `law` can then promise something of `after(log)` for every `log`, which holds however often the server starts again. The `impl` has `look` and `act`, which compute the responses, and the proof `goesOn`. `examples/shop` shows all of it.

The file grows for as long as the server runs, unless the `impl` can save its state. `save(self) -> Option[bytes]` gives a text that stands for the state, and `load(saved: bytes) -> Option[Self]` reads one. `after` then says which states a text and the requests behind it lead to, and now and then the file begins anew with such a text. An `impl` that gives `None` from both keeps all requests.
