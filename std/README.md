# The standard library

[Libraries](../README.md#libraries) says what belongs here. This page says where each module goes and what is still to be written.

A module has the path of the package in Go's standard library that does the same. Where Go has no such package, the table says so. Code calls a module by the last part of its path, as in `use std.encoding.json` and `json.read`, so no two modules share that part. Only the standard library can use `syscall` and what is in `internal`. Only `os`, `net`, `time`, `crypto/rand` and `net/http` call the system; the others compute.

| Module | Purpose | State |
| --- | --- | --- |
| `os` | Programs, files, arguments, the environment and the terminal | cannot start programs or react to signals |
| `net` | TCP connections, with TLS or without | cannot listen |
| `time` | The clock | no dates, durations or their text |
| `syscall` | System calls | grows with the modules above it |
| `strings` | Splitting, joining, searching, replacing, letter case | done; letters are those of ASCII |
| `strconv` | Numbers in text | no floats |
| `map` | Hash table, which in Go is part of the language | no removal |
| `math/bits` | What `& \| ^ << >>` mean, and laws about them | done |
| `net/http` | HTTP/1.1 | the server has no TLS, one thread and a log that only grows; the client writes calls and reads replies, and the program that uses it sends them |
| `net/netip` | Addresses of version 4 and 6 | done |
| `net/url` | URLs and percent encoding | done |
| `crypto/tls` | TLS 1.3 | the side of a client, with X25519 and ChaCha20-Poly1305 only |
| `crypto/x509` | Certificates | done, without revocation |
| `crypto/sha256`, `crypto/sha512` | SHA-2 | done |
| `crypto/hmac`, `crypto/hkdf` | Codes and keys made with a hash | done, with SHA-256 only |
| `crypto/ecdh` | Agreement on a key | X25519 only |
| `crypto/rsa`, `crypto/ecdsa` | Signatures | checks them, makes none |
| `crypto/rand` | Bytes that nobody can foresee | done |
| `crypto/aes`, `crypto/ed25519` | Another encryption and signature | to do |
| `encoding/hex`, `encoding/base64` | Bytes as text | done |
| `encoding/pem`, `encoding/asn1` | What certificates are written in | reads them |
| `encoding/binary` | Numbers as bytes | done |
| `encoding/json` | JSON | done; a program turns values into its own types by itself |
| `encoding/csv` | Tables as text | done |
| `encoding/xml` | XML | to do |
| `internal/dns` | Questions and answers of name servers | done |
| `internal/sealed` | Encryption that shows any change, from `internal/chacha20` and `internal/poly1305` | done |
| `internal/modular` | Arithmetic modulo a large number | done |
| `hash/crc32`, `hash/maphash` | CRC-32, and a hash for tables of any kind | to do |
| `sort` | Sorting | done, for numbers, texts and whatever has one of these as a key |
| `container/heap`, `container/list` | Priority queue, queue | to do |
| `container/set`, `container/tree` | Sets and ordered tables, which Go does not have | to do |
| `math`, `math/random` | Functions of numbers, random numbers from a seed (`math/rand` in Go) | to do |
| `path`, `flag`, `log` | File paths, options of a program, log lines | to do |
| `database/sql` | What drivers of databases have in common | to do |
| `compress/flate`, `compress/gzip` | Compression | to do |
| `archive/tar`, `archive/zip` | Archives | to do |
| `unicode`, `regexp`, `text/template` | Properties of letters, patterns, text from templates | to do |
| `image/png`, `image/jpeg` | Pictures | to do |

Windows, drawing and input come after these and have no place yet. Go's library does not have them.
