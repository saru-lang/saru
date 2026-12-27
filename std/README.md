# The standard library

A common program, such as a network service or a command-line tool, should need little else than the standard library. It covers what Go's does, and this page compares it with that of Go 1.27, package by package. What has many good answers or changes quickly is for packages that anyone can publish: drivers for single databases, web frameworks, clients for single services, formats such as YAML and TOML. When such a package lacks something below it, the standard library gets that part.

The path of a module says what it is about to somebody who knows neither Go nor this library. Code calls it by the last part of that path, as in `use std::encoding::json` and `json.parse`. No two share that part, apart from what stands below `builtin`. What stands below `builtin` needs no `use` line, and everything else needs one. Only the standard library can use what is in `internal`.

## What there is

| Module | Purpose |
| --- | --- |
| `List`, in `builtin/list` | What a list of any type can do, as `xs.sort()`: finding, changing and sorting. It needs no `use` line, and `saru doc List` shows it. Go has `slices` for it |
| `bytes`, in `builtin/bytes` | What only `bytes` can do, as `b.find(", ")`: finding, splitting and changing parts, and reading characters from what may be no text, without a `use` line. `saru doc bytes` shows it; Go has `strings` and `bytes` for it |
| `Map` and `Set`, in `builtin/map` and `builtin/set` | What the two tables do, with what `maps` does, and their laws |
| `Plus`, `Ordered` and others, in `builtin/operators` | What makes `+`, `<` and the other operators work for a type of one's own, and `min` and `max`. A name of the program wins over them |
| `string` and `char`, in `builtin/string` and `builtin/char` | The two types, what they can do, and the laws of which bytes are text. Letters are those of all of Unicode, as in `s.toLower()` and `c.isLetter()` |
| `int`, `f64` and `bool`, in `builtin/int` and so on | Numbers in text and back: `int.parse(s)`, `n.format(16)`, `x.formatFixed(2)` |
| `effects`, in `builtin/effects` | All that a call did over the network and with files, for promises, such as how many connections it opened and what it sent. `net`, the client of `net/http`, `fs` and `os` promise it |
| `math` | Functions on floats |
| `math/big` | Whole numbers of any size, fractions, floats with as many digits as wanted, and prime numbers |
| `math/complex` | Complex numbers |
| `math/bits` | What `& \| ^ << >>` mean, laws about them, and counting, turning and reversing bits |
| `random/seeded` | Random numbers that a seed decides, spread evenly or as nature and texts spread them, and `ChaCha8`, whose numbers nobody foresees who does not know the seed |
| `errors` | What files and connections can fail with, as a type with a case for each. Every other module declares such a type for its own failures, so Go's `errors.New` and `errors.Is` have no counterpart |
| `fs` | Files as a whole or open, what is known of them, whom they belong to, locks on parts of open files, links, directories, and one that no path leads out of |
| `os` | What a program was started with and what is around it: the standard streams, variables, the process, the computer, the current directory and those of the user |
| `os/process` | Starting other programs, talking to them and waiting for their end, also for a limited time |
| `os/user` | The users and groups of the computer |
| `os/signal` | Getting signals, such as that of Ctrl-C, instead of what they do |
| `net` | Listeners and connections over TCP and Unix sockets, with TLS on either side, UDP, also for groups. The network interfaces of the computer are left out, because each system tells them in another way and few programs need them |
| `fs/disk` | What a disk has of files after what a program did to them, and what a loss of power may leave of that. It exists only in proofs |
| `net/dns` | Asking name servers for addresses, names, mail servers, services and texts. In Go it is a part of `net` |
| `net/http` | HTTP/1.1, and HTTP/2 over TLS: a server, and a client that follows redirects, keeps cookies and connections, takes compressed bodies and goes through proxies (HTTP, HTTPS, SOCKS5). Also the fields of a query and a form, basic authentication, redirects, and telling what a page of another site has made a browser send |
| `net/http/routes` | Which handler gets a request, by its method and path with named parts, as `ServeMux` does in Go; and handlers around others: a password, a limit of time, a limit for the body, only the pages of this site. The order of routes means nothing, and two for the same requests are refused by `saru check` |
| `net/http/files` | Files of a directory or of a tree such as an embedded archive, for a browser, with ranges and without what a client has already. It is proved that no request reads anything outside of the directory. Links below it are never followed, names that begin with a dot are kept back, and nobody is shown what a directory has. Several ranges at once get the whole file, which HTTP allows, because hardly any client asks for them |
| `net/http/stream` | A server whose bodies come and go piece by piece: large files, and responses that go on for long |
| `net/http/websocket` | WebSocket: a server takes over a connection over HTTP/1.1, with TLS or without, and a client. It is proved that any bytes are read within their bounds, and that a frame comes back as it was written. Pages of other sites are refused. Messages are not compressed, because that is an option of the protocol by which strangers can fill the memory, and there is none over HTTP/2, because browsers ask over HTTP/1.1 |
| `net/http/proxy` | A server that passes requests on to another one |
| `net/http/fcgi` | Programs behind a web server that go on after each request (FastCGI). Go also has CGI, where the server starts a program for each request, which new programs do not do |
| `net/http/cookie` | The cookies that servers gave a client, and the names under which anyone can have a domain, from the public list |
| `net/header` | The headers and replies that HTTP, mail and other text protocols share |
| `net/mail` | Messages, addresses and dates of mail |
| `net/smtp` | Sending mail |
| `net/ip` | Addresses of version 4 and 6, and what their ranges are for |
| `net/url` | URLs and percent encoding |
| `time` | The clock, dates, time zones and lengths of time, and their text in any layout, such as `%Y-%m-%d`. A `Time` and a `Duration` are types of their own, exact to the nanosecond, which the rest of the library takes and gives |
| `log` | Lines with a time, a level and fields, for people or for other programs, on the standard error or in a file. It is proved that a line feed in a message begins no line that looks like another one, and that nothing in a line controls the terminal that shows it. Go has `log` and `log/slog` for it |
| `log/syslog` | The same for the log of the system, or for a computer that collects lines |
| `metrics` | Numbers by which a program shows how it does |
| `crypto/tls` | TLS 1.3, with keys that hold against quantum computers too, the choice of a protocol (ALPN) and of a certificate by the name of the host, certificates of clients, and tickets with which a client comes back faster |
| `crypto/x509` | Certificates, the files with their keys, and lists of certificates that count no more: reading, checking and making them |
| `crypto/aes`, `crypto/cipher` | The cipher AES, and encryption with it that shows any change (GCM), and older modes that others may ask for (CTR, CBC) |
| `crypto/sha256`, `crypto/sha512`, `crypto/sha3` | SHA-2 and SHA-3, also of data that comes in pieces |
| `crypto/sha1` | SHA-1, for what still asks for it, such as WebSocket. It protects nothing |
| `crypto/hmac`, `crypto/hkdf`, `crypto/pbkdf2` | Codes and keys made with any hash; keys made from passwords |
| `crypto/ecdh` | Agreement on a key, with X25519, P-256, P-384 or P-521 |
| `crypto/mlkem` | Agreement on a key that quantum computers cannot find out either |
| `crypto/rsa`, `crypto/ecdsa`, `crypto/ed25519` | Signatures, and with RSA also encryption of short messages (OAEP) |
| `crypto/mldsa` | Signatures that quantum computers cannot forge either |
| `crypto/hpke` | Messages for the owner of a public key, whom nobody has to talk to first, also with keys that hold against quantum computers |
| `random` | Bytes that nobody can foresee |
| `encoding` | Why a value of a format does not fit a type, and what the formats below need to keep records |
| `encoding/hex`, `encoding/base32`, `encoding/base64` | Bytes as text, also piece by piece |
| `encoding/ascii85` | Bytes as text in PostScript and PDF |
| `encoding/pem`, `encoding/asn1` | What certificates are written in |
| `encoding/binary` | Numbers as bytes |
| `encoding/json` | JSON, as values of its own and as those of a type, on one line or for people to read |
| `encoding/csv` | Tables as text, also row by row |
| `encoding/json/jsontext` | JSON piece by piece, for texts too long for the memory |
| `sql`, `sql/driver` | Databases: connections that coroutines share, rows, also as values of a type, and transactions; what the module of a database has to give. A driver may prepare commands and keep them by their text, so Go's `Stmt` has no counterpart |
| `encoding/xml` | XML, as nodes and as values of a type |
| `io` | What can be read from and written to, as interfaces, also from any place in it, and what joins, cuts and copies such streams |
| `fs/tree` | Trees of files, wherever they are, and walking through them |
| `io/buffered` | Reading and writing with few calls of the system: lines, exact numbers of bytes; lines from pieces of input |
| `mime` | Which type a file has by its name or data by its first bytes, types with parameters as headers hold them, and words of any language in headers |
| `encoding/quotedprintable` | Text for mail, with short lines and only ASCII |
| `mime/multipart` | Forms with files, and other bodies of several parts |
| `cli` | Options and arguments of a command, also as values of a type, written as GNU has them: `--max-size 3`, `-rq`, `--` |
| `text/format` | A text with places that values fill, columns, and any value shown to people |
| `regex` | Regular expressions, whose time grows only as fast as the text |
| `encoding/html` | Text within HTML |
| `template/pages` | The same as `template` for web pages, where no value can add a tag or a script |
| `template` | Texts with places that values of JSON fill |
| `text/scanner` | The words, numbers, texts and signs of small languages |
| `text/columns` | Columns as wide as their longest cell |
| `path` | Paths with `/`, and patterns for them |
| `encoding/utf16` | Characters in units of 16 bits |
| `uuid` | UUIDs, names that nobody else gives to anything, as a type `Id` for all versions, with those of chance (version 4), of the time (7) and of a name (5) to make |
| `collections/heap`, `collections/deque`, `collections/sorted` | The smallest value first; a queue with two ends; a `Map` in the order of its keys |
| `compress/flate`, `compress/gzip`, `compress/zlib` | Compressing and its reverse, and the files that hold such data |
| `archive/tar` | Archives of files, read and written a piece at a time, or read as a tree |
| `archive/zip` | Archives of files, read whole or as a tree, and written |
| `compress/bzip2` | Reading what bzip2 has compressed |
| `compress/lzw` | What GIF, TIFF and PDF are compressed with |
| `image`, `image/color` | Pictures in memory, their parts and colors, also in gray and with 16 bits for each part |
| `image/color/palette` | Lists of colors for pictures that have few, and the nearest in one |
| `image/draw` | Putting pictures, colors and letters on a picture |
| `image/png` | Pictures as PNG files, which lose nothing |
| `image/jpeg` | Photographs as JPEG files |
| `image/gif` | Pictures and short films with up to 256 colors each, as GIF files |
| `window` | Windows on the screen, the keys and the mouse in them, and pictures shown there; on macOS. Go has nothing like it |
| `gpu` | Drawing with the graphics processor, in a window or in memory, with shaders in the language of Metal; on macOS. Go has nothing like it |
| `sound` | Playing sounds from files or from samples that a program computes; on macOS. Go has nothing like it |
| `text/index` | Finding words in a long text that stays as it is |
| `hash` | What all hashes have in common, so that code can take any of them |
| `hash/crc32`, `hash/crc64`, `hash/adler32`, `hash/fnv` | Sums that show whether data has changed by accident |
| `internal/coroutines`, `internal/machine` | The scheduler of [coroutines and channels](../skills/saru/references/coroutines.md), and what the processor and the system do for it |
| `internal/syscall` | The calls of the system, through which all else in the library reaches it |
| `internal/unicode` | The characters of a script or a category by its name, for regular expressions |
| `internal/keychain` | The files in which macOS keeps the certificates that it trusts |
| `internal/objc` | The objects of macOS and the messages that they take, below `window`, `gpu` and `sound` |
| `internal/entry` | What a program does when its `main` is over |
| `internal/bodies` | Where the body of an HTTP message ends, whose size is said before or comes in chunks |
| `internal/httptext` | What the parts of an HTTP message consist of: tokens, fields, hosts and targets |
| `internal/dns` | Questions and answers of name servers |
| `internal/sealed` | Encryption that shows any change, from `internal/chacha20` and `internal/poly1305` |
| `internal/modular`, `internal/field25519`, `internal/scalar25519`, `internal/p256`, `internal/p384` | Arithmetic modulo a large number, any or that of a curve |
| `internal/curves`, `internal/p521` | Points of the curves P-256, P-384 and P-521, and the numbers of the last one |
| `internal/suites`, `internal/groups` | The ways to hash, to encrypt and to agree on a key that TLS knows |
| `internal/ghash` | The sum that GCM makes its tags from |
| `internal/hpack` | How HTTP/2 writes headers |
| `internal/h2`, `internal/h2serve` | HTTP/2: both sides without connections, and a server's connection with a coroutine for each request |
| `internal/patterns`, `internal/ways`, `internal/building`, `internal/matching` | Regular expressions: reading them, what they mean, the steps that search for them, and the machine that goes through the steps |
| `internal/entities` | The names that HTML has for characters |
| `internal/padding` | The end of a message that is hashed |

`sync`, `context`, the timers of `time` and Go's `io.Pipe` have no counterpart, because [coroutines and channels](../skills/saru/references/coroutines.md) do their work. Where Go guards data with a `Mutex`, one coroutine owns it and answers questions. A `WaitGroup` is the end of a scope, which waits for its coroutines. A `Context` that is cancelled is an end of a channel that is given up, a timer is a `receive` with a limit, and a pipe is a channel of `bytes`.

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
| `embed` | [`embed("file")`](../skills/saru/references/programs.md#files-in-a-program) in the language |
| `unsafe` | direct access to memory, in the [roadmap](../ROADMAP.md) |
| `testing` and what is below it, `crypto/mlkem/mlkemtest`, `net/http/httptest` | proofs, checked by `saru check` |
| `net/http/pprof`, `net/http/httptrace`, `runtime/pprof` | `saru perf` |
| `encoding/gob`, `net/rpc`, `net/rpc/jsonrpc` | `encoding/json`; `gob` and `net/rpc` speak formats of Go alone |
| `reflect` | [`implements json.Coded`](../skills/saru/references/formats.md) and the like: the compiler writes and proves what a program in Go does with the types of its fields while it runs |
| `crypto/subtle` | `hmac.isSame` |
| `crypto/des`, `crypto/dsa`, `crypto/rc4`, `crypto/md5` | left out, because they are broken |
| `runtime` and what is below it, `unique`, `weak`, `structs`, `plugin` | left out: there is no garbage collector and no type at run time |
| `go/...`, `debug/...`, `regexp/syntax`, `text/template/parse`, `crypto/fips140` | left out: they are parts of Go's tools and builds |
