# Programs and packages

## Programs

The program begins at `main` in `main.sa`. A `main` that gives a `Result` ends with 0, or tells why it failed on the standard error and ends with 1. One that gives an `int` chooses the code itself, and one that gives nothing ends with 0. `spec.sa` cannot declare it, because nobody calls it. It is proved like all code: it has to meet the `require` of whatever it calls.

```python main.sa
use std::errors
use std::fs
use std::log
use std::os

fn main(args: List[bytes]) -> Result[Void, errors.Problem]:
    for path in args:
        data = try fs.read(path)
        try os.stdout().write(data)
        log.print("copied", [log.field("file", path.quote()), log.field("size", len(data))])
    return Ok
```

- `log.print` writes a line with the time and a level to the standard error. `log.Logger.new(form = log.Json, least = log.Warn)` leaves out the levels below one and writes for other programs, `log.Logger.open(path)` writes to a file, and `logger.withFields(fields)` gives one more for the same file. `std::log::syslog` sends lines to a server, usually at port 514, and over datagrams a line can get lost without a word.
- `os.isTerminal(os.stdout())` says whether somebody sees the output at once, so that a program can use colors there and none in a pipe. `os.terminalSize(os.stdout())` gives the `columns` and `lines`, or `None`.
- `fs.write` replaces a whole file at once, so that a reader sees the old or the new content. `fs.open` gives a file to read and write in parts, and `std::io::buffered` its lines.
- Several programs that share code are directories next to each other, whose `saru.toml` names the library, as in `stock = "../stock"`. A program can also lie in a directory of the library, whose `saru.toml` then says `stock = ".."`.

## Options

A type that `implements cli.Coded` has a field for each option, and the program gives the values that hold where nobody says otherwise:

```python main.sa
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
            return 0 if os.stdout().write(cli.help("copy", usual, about, "FILE...")) is Ok else 1
        case Err(why):
            _ = os.stderr().write(f"{why.text()}\n")
            return 2

fn copyAll(options: Options, files: List[bytes]) -> int:
    return 0 if len(files) <= options.maxSize else 1
```

The field `maxSize` is `--max-size 3` or `--max-size=3`, and a field `n` is `-n 3` or `-n3`. A `bool` is a switch, `-rq` is `-r -q`, and `--quiet=false` turns off what is on. `--` ends the options, and `--help` and `-h` give `Help`. A failure names the option as the person wrote it.

## Files in a program

`embed("logo.png")` in code is what a file of the package holds, as `view bytes`. The path is written out and starts at the directory of the file that names it. `embed("assets/")`, with `/` at its end, is a tar archive of all files below a directory, except those whose names begin with a dot. `tar.open(io.Buffer.from(embed("assets/")))` of `std::archive::tar` makes a tree of it, where `read` and `list` find the files. `spec.sa` cannot name such a file.

## Running and building

| | |
| --- | --- |
| `saru run DIR ARGUMENTS` | Without a `main.sa`, the name of a function of `spec.sa` stands after `DIR`. An `int` is read from an argument, `bytes` from the file that its argument names, and a last `List[int]` from all that remain. The result is printed |
| `saru build -o FILE DIR` | `--target linux-arm64` builds for another system: `macos-arm64`, `linux-arm64` or `linux-x86-64`. `--json` gives the result as JSON, here and with `check`, `doc` and `perf` |
| `--check-memory` | With `run` and `build`, the program overwrites freed memory and says so and exits with 9 if any is left at the end. That is a mistake of Saru, to be reported. `saru test` builds programs in this way |
| `--without all` | With `run` and `build`, leaves out optimizations. A result that is wrong only without this flag shows a mistake of the compiler, to be reported |
| `saru version` | Says which `saru` this is |

A program exits with 2 when its arguments cannot be read, 3 when they break the `require` of the function, 4 when memory runs out and 5 when the stack does, which it says on the standard error, 7 when every coroutine waits, and 8 when the processor is older than x86-64-v3.

`main` has a stack of 512 MB, of which only what is used takes memory. A system with a limit on addresses may give less, down to 8 MB, and then the message names the size. In a container with less memory than that, the system ends a program that goes too deep with 137, before it can say anything.

## Time

`std::time` has a type for a moment, `time.Time`, and one for a length of time, `time.Duration`. The whole library takes and gives these two, and a number is neither of them:

```python times.sa
use std::time

type Entry(value: bytes, until: time.Time)

const patience = 30 * time.second

fn keep(move value: bytes) -> Entry:
    return Entry(value, time.now() + 5 * time.minute)

fn isFresh(entry: Entry) -> bool:
    return time.now() < entry.until

fn measure(xs: List[int]) -> string:
    began = time.monotonic()
    _ = xs.clone().sort()
    took = time.monotonic() - began
    return f"{took}, {took // time.millisecond} ms"

fn inBerlin(at: time.Time) -> Option[string]:
    berlin = try time.zone("Europe/Berlin") else None
    clock = berlin.toMoment(at)
    return Some(clock.format("%-d. %B %Y, %H:%M")) if clock.isValid() else None
```

- `time.now()` is a `Time` and may jump when somebody sets the clock. `time.monotonic()` measures, so it gives a `Duration`.
- `d / time.second` is a float. A number becomes a length by a product: `n * time.millisecond`. `t.toUnix(time.second)` counts the seconds since 1970, and `time.fromUnix(n, time.second)` is the way back.
- Sums need no proof that they fit: what would lie beyond the last `Time` is the last one. So `(t + d) - t == d` has a condition, which the law `time.thereAndBack` states.
- As a limit, `time.zero` has already passed, and `time.longest` never does.
- A `time.Moment` is what clocks and calendars show at a place: `t.toMoment(2 * time.hour)`, and `m.toTime()` back. `time.Date` has an order and a text such as `2026-12-23`.
- The layouts of `m.format(layout)` and `time.parse(text, layout)` are those of C and Python, as `%Y-%m-%d`, and `time.rfc3339`, `time.dateTime`, `time.dateOnly` and `time.timeOnly` are the usual ones. `2006-01-02` and `YYYY-MM-DD` are written `%Y-%m-%d`, a percent sign is `%%`, and the law `time.piecesOfALayout` shows every piece. A wrong literal is refused by the check. For a layout that comes from outside, ask `if time.isLayout(layout)`.

## Secrets

What a program keeps of a password is `password.newHash(word)`, and never the password. `password.verify(word, kept)` says whether somebody who signs in knows it. What has to be read again is encrypted with a key:

```python spec.sa
use std::crypto::cipher
use std::crypto::password

type Account(name: string, kept: string):
    fn hasPassword(self, word: bytes) -> bool:
        return password.verify(word, self.kept.bytes)

fn newAccount(name: string, word: bytes) -> Account:
    ensure result.name == name and result.hasPassword(word)

fn readNote(key: cipher.Key, note: bytes) -> Option[bytes]:
    return key.decrypt(note)
```

```python accounts.sa
use std::crypto::cipher
use std::crypto::password

pub impl Account:
    pub name: string
    pub kept: string

    pub impl hasPassword(self, word: bytes) -> bool:
        return password.verify(word, self.kept)

pub impl newAccount(name: string, word: bytes) -> Account:
    return Account(name.clone(), password.newHash(word))

pub impl readNote(key: cipher.Key, note: bytes) -> Option[bytes]:
    return key.decrypt(note)
```

- `key = cipher.newKey()` is new each time. Keep `key.toBytes()` where only the program can read it, not beside what it encrypts, and `cipher.key(kept)` gives the key again.
- `key.encrypt(data)` gives a message that `key.decrypt(message)` reads. It is `None` if anything was changed, or another key was used. A second argument is not hidden, but has to be the same for both, such as the name of whom the note belongs to.
- For a large file or a row of messages, `opening = key.newSender()` gives `opening.start`, which goes first, and `opening.sender`. Its `encrypt(data)` makes one message after another, and `finish(data)` the last one. The other side has `key.newReceiver(start)`, and its `decrypt(message)` gives a `cipher.Part`, or `None` if a message was changed, left out or moved. Only the part with `isLast` shows that nothing is missing at the end.
- To send something to whoever has a public key, use `std::crypto::hpke`. The modules `cipher::protocols` and `cipher::legacy` are for formats that others have set.

## What a call did outside

In an `ensure`, `effects` is the list of what the call did outside of the program, in order: over the network, with files, and what it asked for, such as the clock, chance and variables of the environment. A line of the log is what was written to its file, the standard error being file 2. For datagrams, signals and a few more, `effects.Unspecified` says only that something was done. What a value does when it is given up stands where that happens, at the end of a function or on an early way out of it: `disk.Closed` for a file, `effects.ConnectionClosed(address)` for a connection. `saru doc effects` lists what it knows:

```python spec.sa
use std::net

fn ask(place: bytes, data: bytes) -> bool:
    ensure effects.connectCount() <= 1
    ensure result implies effects == [
        effects.ConnectStarted(effects.plain(place)),
        effects.Sent(effects.plain(place), data),
        effects.ConnectionClosed(place),
    ]

fn isPolite(did: List[effects.Effect]) -> bool:
    return did.connectCount() <= 1 and did.isSecret()
```

```python ask.sa
use std::net

impl ask(place: bytes, data: bytes) -> bool:
    match net.connect(place):
        case Err(_): return false
        case Ok(connection):
            return connection.write(data) is Ok
```

- `effects.ConnectStarted` and `effects.TlsStarted` stand in the list also when it failed, with `effects.ConnectionFailed` behind them. Behind `a is effects.Sent and`, `a.peer` is to whom, and `a.data` what.
- `effects.changes() == []` says that a function changes nothing outside, and it may read the clock, draw chance or ask for a variable. `effects == []` excludes these too.
- A result can be promised from what came from outside: `ensure len(effects) == 1 and effects[0] is effects.ClockRead and result == greetingAt(effects[0].time)`.
- `effects.hasOnlyRead(path, data)` says all that `fs.read(path)` did when it gave `data`. That and `effects.hasOnlyWritten(path, mode, data)` hold as well for a file that is opened, read or written once and given up. What reads in several pieces is a loop with an invariant, such as `effects.areFileAccesses()`, or `effects.read(file.id) == Some(data)` with the law `effects.readJoined`.
- Of a `List` that may have files or connections in it, a value of any type `T` or one behind an interface, nobody knows what is done when it is given up, so a function that does so can promise nothing about `effects`. An interface can promise it for all that implement it, with `fn drop(self):` and an `ensure` about `effects`; none of them writes a `drop` for that.
- What a promise does not exclude is allowed: a second connection, data sent twice, or a failure without a try. A function that promises nothing about `effects` may have done anything, so a caller can promise nothing of its own.
- A loop that does something outside needs an invariant about `effects`. A coroutine that a function starts is one effect, `effects.CoroutineStarted`, and what it does is not in the list.
- `process.Command.run` tells which program it started, with its arguments, directory and environment, and how that ended. `effects.programs()` gives these steps alone: `ensure all(a is effects.ProgramStarted implies a.args == ["--version"] for a in effects)`.
- A parameter that takes such a list has another name, such as `did`, because `effects` as a parameter hides `effects.Sent`.
- For data that survives a loss of power, `effects.steps()` is what was done with files, and `std::fs::disk` says what a disk has after them, as a `ghost` parameter: `ensure result is Err or isOpen(log, disk.after(before, effects.steps()))`. A new file is sure to be there once its directory is synced too. After a `sync` that failed, a second one proves nothing.

A promise with the line of the log holds to the byte, so this one says that no password gets into it:

<!-- alone -->
```python spec.sa
use std::log

type Login(name: string, password: string)

fn enter(login: Login) -> bool:
    ensure log.isLine(effects, 2, log.Plain, log.Info, "login", [log.field("name", login.name)])
```

```python enter.sa
use std::log

impl enter(login: Login) -> bool:
    log.print("login", [log.field("name", login.name)])
    return login.password != ""
```

## Packages

`saru.toml` says what a package is and what it needs. One that needs no other can do without the file:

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

- `saru` is the version that the package was written for. An older one refuses the package.
- `use toml` gives the names of the package's main directory as `toml.NAME`, and `use toml::dates` those of its directory `dates/`. `use std::net::url as address` gives a module another name. A module below a directory named `internal` is for its own package only.
- `[replace]` puts a directory or `"SOURCE VERSION"` in the place of a package wherever it is needed, such as a repaired copy. It counts only in the package at hand.

These commands are about the package in the current directory, or in `DIR` with `-C DIR`:

| Command | What it does |
| --- | --- |
| `saru add github.com/owner/saru-toml` | Writes the line for a package with its newest version. `@1.2.0` after the source chooses one, and `--as NAME` the name |
| `saru remove toml` | Takes the line away |
| `saru update` | Gives all packages their newest versions, `saru update toml` only one, and `@1.3.0` chooses the version. One that only others need gets a line of its own |
| `saru pkg deps` | Shows the tree of packages and what each asked for, and `saru pkg deps toml` who needs that one |

- `add` and `update` check the package with the new versions first. If that fails, they say which package does not work with which, and change nothing. So add a package before code calls it in ways that are not proved yet.
- `saru.lock` has a digest of each version from elsewhere, and belongs in the repository. Only these commands write it, and the others refuse a package that has another digest. After a change to `saru.toml` by hand, `saru add` with a package that is listed already brings it up to date.
- Versions with the same first number promise to be compatible, and below 1.0.0 those with the same second number. Of compatible ones all packages get the newest, and others exist side by side.
- To publish a version, push a tag such as `v1.2.0`. A package that others fetch cannot need a `../` path.
