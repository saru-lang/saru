# The standard library

[Libraries](../README.md#libraries) says what belongs here. This page compares the library with that of Go 1.27, package by package: what there is, what it lacks, what comes next and what will not come.

A module has the path of the package in Go's standard library that does the same. Where Go has no such package, the tables say so. Code calls a module by the last part of its path, as in `use std.encoding.json` and `json.read`, so no two modules share that part. Only the standard library can use `syscall` and what is in `internal`. Only `os`, `net`, `time`, `crypto/rand` and `net/http` call the system; the others compute.

Three differences from Go run through all modules:

- There are no functions as values. Go's `SortFunc`, `IndexFunc`, `MapFunc` and the like have no counterpart: make a list of keys and use `slices.order`, or write the loop.
- There are no streams. A module gets the bytes that came and gives the bytes to send, so readers, writers and iterators have no counterpart either.
- Text is `bytes`, which is both of Go's `string` and `[]byte`.

## What there is

"Lacks" names what Go's package has and this one should have as well.

| Module | Purpose | Lacks |
| --- | --- | --- |
| `cmp` | Which of two values comes first | |
| `slices` | Finding, changing and sorting lists of any type | `Concat`, `Chunk`, `Replace`, `Compare`; sorting numbers takes about seven times as long as in Rust |
| `map` | Hash table, which in Go is part of the language, with what `maps` does | removing, `Keys`, `Values`, `Equal`, `Copy` |
| `strings` | Text; also Go's `bytes` | `Compare`, `ContainsAny`, `Count`, `Cut`, `CutLast`, `CutPrefix`, `CutSuffix`, `IndexAny`, `LastIndexAny`, `Lines`, `Map`, `Repeat`, `SplitAfter`, `SplitN`, `ToValidUTF8`, `TrimLeft`, `TrimRight`, `TrimPrefix`, `TrimSuffix`, a replacer of several texts at once; letter case beyond ASCII |
| `strconv` | Numbers in text | floats, other bases, `ParseBool`, `Quote`, `Unquote` |
| `math/bits` | What `& \| ^ << >>` mean, and laws about them | `LeadingZeros`, `TrailingZeros`, `OnesCount`, `Reverse`, `ReverseBytes`, `Len` |
| `os` | Programs, files, arguments, the environment and the terminal | file modes and times, links, temporary files, starting programs (`os/exec`), reacting to signals (`os/signal`) |
| `net` | TCP connections, with TLS or without | listening, UDP, Unix sockets |
| `net/http` | HTTP/1.1 | in the server: TLS, more than one thread, a log that does not grow for ever; in the client: redirects, cookies, compression; HTTP/2 |
| `net/netip` | Addresses of version 4 and 6 | `Next`, `Prev`, `Compare`, `IsPrivate` and its kin |
| `net/url` | URLs and percent encoding | `JoinPath` |
| `time` | The clock | dates, durations, their text, time zones, timers |
| `crypto/tls` | TLS 1.3 | the side of a server; AES, P-256 and resuming |
| `crypto/x509` | Certificates | making them, revocation |
| `crypto/sha256`, `crypto/sha512` | SHA-2 | SHA-224; hashing piece by piece |
| `crypto/hmac`, `crypto/hkdf` | Codes and keys made with a hash | hashes other than SHA-256 |
| `crypto/ecdh` | Agreement on a key | P-256, P-384 |
| `crypto/rsa`, `crypto/ecdsa` | Signatures | making keys and signatures |
| `crypto/rand` | Bytes that nobody can foresee | |
| `encoding/hex`, `encoding/base64` | Bytes as text | `Dump` |
| `encoding/pem`, `encoding/asn1` | What certificates are written in | writing it |
| `encoding/binary` | Numbers as bytes | |
| `encoding/json` | JSON | turning values into types of the program |
| `encoding/csv` | Tables as text | |
| `syscall` | System calls, which only the library uses | |
| `internal/dns` | Questions and answers of name servers | |
| `internal/sealed` | Encryption that shows any change, from `internal/chacha20` and `internal/poly1305` | |
| `internal/modular`, `internal/padding` | Arithmetic modulo a large number; the end of a message that is hashed | |

## What comes next, in this order

1. What the table says the basic modules lack: `strings`, `strconv`, `slices`, `map`, `time`, `math/bits`.
2. More basic modules: `bufio` (lines from pieces of input), `fmt` (numbers and text in columns), `unicode`, `unicode/utf8`, `path`, `math`, `math/rand`, `container/heap`, `container/list`, `flag`, `log`, `text/tabwriter`.
3. Compression and sums: `hash/crc32`, `compress/flate`, `compress/gzip`, `compress/zlib`, `hash/adler32`, `hash/fnv`, `hash/maphash`.
4. What `net`, `net/http` and `crypto/tls` lack, with `crypto/aes`, `crypto/cipher`, `crypto/ed25519`, `crypto/sha1` (for WebSocket), `crypto/sha3`, `crypto/mlkem`, `crypto/pbkdf2`, `mime`, `mime/multipart`, `net/http/cookiejar`, `net/textproto`, `net/mail`, `net/smtp`.
5. The system: `os/exec`, `os/signal`, `os/user`, `log/slog`.
6. Text: `regexp`, `text/template`, `html`, `html/template`, `encoding/xml`, `encoding/base32`, `unicode/utf16`, `uuid`.
7. Data: `database/sql` with `database/sql/driver`, `archive/tar`, `archive/zip`, `math/big`, `encoding/json/jsontext`, `compress/bzip2`, `compress/lzw`.
8. Pictures: `image`, `image/color`, `image/draw`, `image/png`, `image/jpeg`, `image/gif`.
9. What Go does not have: sets and ordered tables (`container/set`, `container/tree`), then windows, drawing and input.

## What will not come

| Go's packages | Instead |
| --- | --- |
| `bytes` | `strings` |
| `maps` | `map` |
| `sort` | `slices` |
| `errors` | a type with a case for each outcome |
| `io`, `io/fs`, `io/ioutil`, `iter`, `embed` | `os.Read`, `os.Write` and the pieces that `net` hands over |
| `path/filepath` | `path`, as there is no Windows yet |
| `sync`, `sync/atomic`, `context` | `[parallel f(i) for i in range(n)]`; nothing else is shared between threads |
| `container/ring` | a list and `%` |
| `encoding`, `hash`, `crypto`, `crypto/subtle`, `crypto/elliptic`, `crypto/x509/pkix` | nothing: they hold interfaces and parts for other packages of Go |
| `encoding/json/v2` | `encoding/json` |
| `encoding/gob`, `net/rpc`, `net/rpc/jsonrpc` | `encoding/json`; both are formats of Go alone |
| `encoding/ascii85`, `mime/quotedprintable`, `hash/crc64`, `math/cmplx`, `index/suffixarray`, `text/scanner`, `image/color/palette`, `expvar`, `log/syslog`, `net/http/cgi`, `net/http/fcgi`, `net/http/httputil`, `crypto/hpke`, `crypto/mldsa` | packages outside of the library, as few programs need them |
| `crypto/des`, `crypto/dsa`, `crypto/rc4`, `crypto/md5` | nothing: they are broken |
| `crypto/fips140` | nothing: it is about a certified build of Go |
| `math/rand/v2` | `math/rand`, which takes its place |
| `time/tzdata` | `time`, once it has time zones |
| `runtime` and what is below it, `reflect`, `unsafe`, `unique`, `weak`, `structs`, `plugin` | nothing: there is no garbage collector and no type at run time |
| `testing` and what is below it, `crypto/mlkem/mlkemtest`, `net/http/httptest` | proofs, checked by `attest check` |
| `net/http/pprof`, `net/http/httptrace`, `runtime/pprof` | `attest perf` |
| `go/...`, `debug/...`, `regexp/syntax`, `text/template/parse` | nothing: they are parts of Go's tools |
