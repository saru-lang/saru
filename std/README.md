# The standard library

A common program, such as a network service or a command-line tool, should need little else than the standard library. It covers what Go's does, and [go.txt](go.txt) compares it with that of Go 1.27, function by function. What has many good answers or changes quickly is for packages that anyone can publish: drivers for single databases, web frameworks, clients for single services, formats such as YAML and TOML. When such a package lacks something below it, the standard library gets that part.

The path of a module says what it is about to somebody who knows neither Go nor this library. Code calls it by the last part of that path, as in `use std::encoding::json` and `json.parse`. No two share that part, apart from what stands below `builtin`. What stands below `builtin` needs no `use` line, and everything else needs one. Only the standard library can use what is in `internal`.

## What there is

[modules.txt](modules.txt) says in one line what each module is for, and `saru doc std` shows it. A module without a line there fails a test.

Some choices that its promises do not explain:

- A type of its own for each module's failures takes the place of Go's `errors.New` and `errors.Is`. `errors` has what the system answers.
- `log` does what Go has `log` and `log/slog` for.
- `net::http::files` never follows links below its directory and shows nobody what a directory has. Whoever asks for several ranges at once gets the whole file, which HTTP allows, because hardly any client does.
- `net::http::websocket` does not compress messages, because that is an option by which strangers can fill the memory. It works over HTTP/1.1 only, which is what browsers ask over.
- A driver for `sql` may prepare commands and keep them by their text, so there is no `Stmt`.
- `window`, `gpu` and `sound` work on macOS only, and Go has nothing like them.

`sync`, `context`, the timers of `time` and Go's `io.Pipe` have no counterpart, because [coroutines and channels](../guide/coroutines.md) do their work. Where Go guards data with a `Mutex`, one coroutine owns it and answers questions. A `WaitGroup` is the end of a scope, which waits for its coroutines. A `Context` that is cancelled is an end of a channel that is given up, a timer is a `receive` with a limit, and a pipe is a channel of `bytes`.

## Names

These rules hold for what programs, promises and proofs can use of the library, and `TestNames` of [cmd/stddocs](../cmd/stddocs/names_test.go) checks what a program can. A rule that would give a worse name has an exception there, with its reason. The code of users is free.

| What | Its name | Such as |
| --- | --- | --- |
| A type, a constructor | a noun with a capital | `Certificate` |
| A function or a method that does something | a verb first | `decodeHeader` |
| A method that tells a property, a field, a constant | a noun | `size`, `largest` |
| What gives a `bool` | `is`, `has`, `can` or `are` first, unless it does something and says whether it did | `isValid` |
| A short form | written as a word, and only if everybody knows it | `toJson`, `Url` |

- A function whose first parameter is a value of a type of its module is a method of that type, as `key.sign(data)`. A type that is another name for a list or an `int` has functions where promises speak of what they give, because its methods cannot say an answer.
- A form is a value and no part of a name: `m.format(time.rfc3339)`.

| Act | Word |
| --- | --- |
| How many there are; how often something comes; bytes of a file, a key or a hash | `len`; `count`; `size` |
| By a key; at a place; the place of an element; the place of a part or of what an expression describes | `get`; `at`; `index`; `find` |
| Whether a key is in there; a part of a text; a part at its start or end | `has`; `contains`; `startsWith`, `endsWith` |
| Into a set; under a key; at the end of a list | `add`; `put`; `push` |
| Take out one; the last one; all | `remove`; `pop`; `clear` |
| Split a text at a place; leave the first elements of a list | `cut`; `truncate` |
| Turn one type into another | `toX` and `fromX` |
| A value as text; in a form that is given | `text()`; `format(form)` |
| A text that people can write to a value; a code such as base64 or PNG, and back | `parse`; `decode`, `encode` |
| Make data smaller, and back | `compress`, `decompress` |
| Encrypt, and back | `encrypt`, `decrypt` |
| A value in memory; from the system; new on the disk | `new`; `open`; `create` |
| End of use; where a result comes out of it | `close`; `finish` |
| Input that ends too early; input with another form | `Truncated`; `Malformed` |

A name that a standard gives stays if people look for it, as `sha256` or `verify`. A name that changes gets a line in [renamed.txt](renamed.txt), from which the compiler tells whoever writes the old one.

## Where text is a `string`

All modules follow these rules.

- What a promise means as text is a `string`, and one character a `char`: numbers that are written out, words with their letters changed, names that the library gives.
- What nothing promises to be text is `bytes`: names of files, and what the system or a connection gives or gets, such as the parts of a mail. A parser takes `bytes` too, because it refuses what does not fit anyway, and a `string` can be given there. It gives a `string` only where its format makes sure of that, so `b.unquote()` gives `bytes`, and `csv.parse` strings, because a table that is no UTF-8 is an error there. The values and the names of columns that a database gives are `bytes`, and a field of a row that is a `string` refuses others. The parts of a `url.Url` are strings, because an address with other signs than those of ASCII is refused, and `url.decode` gives `bytes`, because `%FF` stands for a byte that is no text. The name of a header is a string, because a head with another name is refused, and its value is `bytes`. So are the method and the path of a request and the name of a cookie, while a body and the value of a cookie are `bytes`.
- An operation that makes a string of a string is a method of `string`, as `s.trim()`, and that is where people look for it. `bytes` have one of the same name where there is such work on them, as `b.trim()`. It often gives a view, and that of `string` is made from it.
- A question about a text is a method of `string`, as `s.contains("a")`, and one of `bytes` under the same name with the same answer. What gives a place, as `find`, is there for `bytes` alone, because a string has no places. A question of a module, such as the `find` of a regular expression, takes `bytes` and exists once. It takes a `string` if it means nothing for other bytes.
- What has `Ascii` in its name changes or compares the letters of ASCII alone, and leaves all others as they are. Names of headers, hosts, schemes, kinds of content and the like are compared by it, because a protocol says so and a check for safety relies on it.
- What a module tells a person is a `string`, which its method `text` gives, as that of an `errors.Problem`. Bytes from outside stand in it as `b.quote()` writes them, which is text for any bytes. The same holds for what a program writes with `log.print`.
- Ideas that only promises and proofs compute with stay `bytes`, as `n.digits()`, because bytes have positions. `string.fromValid` makes the result a string, and the laws of `string` show that it is one. Where code goes through the bytes of a text and writes others for some of them, as `html.escape` does, `string.swappedIsText` shows it step by step.

## Where the rest of Go's library went

[go.txt](go.txt) goes through the library of Go function by function: each has a counterpart there or a reason why it has none. A test holds the list against both libraries, so a function that is new in Go fails it until somebody decides. Where the list says `gap`, there is nothing yet although a program could want it. The larger ones are requests for certificates and keys in files of their own (`crypto/x509`), sockets that another program hands over (`net`), the types of the columns of a result (`database/sql`), the one form of a JSON text that signatures need, and paths freed of their links (`path/filepath`).

These packages have no module of their own, because something else does their work or they are about Go itself.

| Go's packages | In Saru |
| --- | --- |
| `maps`, `strconv` | the methods of `Map` and of the numbers |
| `sort`, `slices` | the methods of `List` |
| `iter` | anything with a method `receive` that gives an `Option`, which `for` goes through |
| Functions that say in one word what an expression says | that expression: `Compare` is `==` and `Ordered`, `ContainsAny` is `findAny(…) is Some`, `ContainsFunc` is `any(…)` |
| `container/ring` | a list and `%` |
| `io/ioutil`, `encoding/json/v2`, `math/rand/v2` | `io` and `fs`, `encoding/json`, `random/seeded`: Go keeps two versions of each |
| `crypto`, `crypto/elliptic`, `crypto/x509/pkix` | the modules below them |
| `time/tzdata` | `time` |
| `path/filepath` | `path`, `fs/tree` and `fs.absolute`: all systems that Saru builds for write paths with `/` |
| `hash/maphash` | the function `hash(x)` of the language, which takes a value of any type and changes with each start of a program |
| `embed` | [`embed("file")`](../guide/programs.md#files-in-a-program) in the language |
| `unsafe` | direct access to memory, in the [roadmap](../ROADMAP.md) |
| `testing` and what is below it, `crypto/mlkem/mlkemtest`, `net/http/httptest` | proofs, checked by `saru check` |
| `net/http/pprof`, `net/http/httptrace`, `runtime/pprof` | `saru perf` |
| `encoding/gob`, `net/rpc`, `net/rpc/jsonrpc` | `encoding/json`; `gob` and `net/rpc` speak formats of Go alone |
| `reflect` | [`implements json.Coded`](../guide/formats.md) and the like: the compiler writes and proves what a program in Go does with the types of its fields while it runs |
| `crypto/subtle` | `hmac.isSame` |
| `crypto/des`, `crypto/dsa`, `crypto/rc4`, `crypto/md5` | left out, because they are broken |
| `runtime` and what is below it, `unique`, `weak`, `structs`, `plugin` | left out: there is no garbage collector and no type at run time |
| `go/...`, `debug/...`, `regexp/syntax`, `text/template/parse`, `crypto/fips140` | left out: they are parts of Go's tools and builds |
