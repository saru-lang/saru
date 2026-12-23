# The standard library

[Libraries](../README.md#libraries) says what belongs here. This page says where each module goes and what is still to be written.

A module sits at the top when many programs need it, and otherwise in a group, never deeper. Code calls a module by the last part of its path, as in `use std.encoding.json` and `json.read`, so no two modules share that part. Only `sys` calls the operating system, and only `app` and `net/http` build on it; the others compute.

| Module | Purpose | State |
| --- | --- | --- |
| `bits` | What `& \| ^ << >>` mean, and laws about them | done |
| `text` | Numbers in text, splitting, joining, searching, replacing, letter case | no searching, replacing, letter case or floats |
| `map` | Hash table | no removal |
| `app` | Programs that use files, the network, the clock and the terminal | cannot start programs, react to signals or listen |
| `sys` | System calls | grows with the modules above it |
| `net/http` | HTTP/1.1 | server only; one thread, no chunked requests, no time limit for idle connections, a log that only grows |
| `net/client` | What a client of HTTP/1.1 writes and reads | done; `app` does not use it yet |
| `net/ip` | Addresses of version 4 and 6 | done |
| `net/url` | URLs and percent encoding | done |
| `net/dns` | Questions and answers of name servers | done; `app` still has code of its own for it |
| `net/tls` | TLS 1.3 | to do, first |
| `hash/crc32` | CRC-32 | to do |
| `hash/fast` | A hash for tables of any kind | to do |
| `crypto/sha256`, `crypto/sha512` | SHA-2 | done |
| `crypto/hmac` | HMAC and HKDF | done, with SHA-256 only |
| `crypto/sealed` | Encryption that shows any change, from `crypto/chacha20` and `crypto/poly1305` | done |
| `crypto/x25519` | Agreement on a key | done |
| `crypto/modular` | Arithmetic modulo a large number | done |
| `crypto/rsa`, `crypto/ecdsa` | Signatures | checks them, makes none; `ecdsa` is slow |
| `crypto/x509` | Certificates | to do, first |
| `crypto/aes`, `crypto/ed25519` | Another encryption and signature | to do |
| `encoding/hex` | Bytes as hexadecimal digits | done |
| `encoding/base64` | Bytes as text | done |
| `encoding/pem`, `encoding/der` | What certificates are written in | reads them |
| `encoding/binary` | Numbers as bytes | to do |
| `encoding/json`, `encoding/csv`, `encoding/xml` | Data formats | to do; `examples/json` has a reader |
| `sort`, `set` | Sorting, sets | to do |
| `collect/heap`, `collect/queue`, `collect/tree` | Priority queue, queue, ordered table | to do |
| `math`, `random` | Functions of numbers, random numbers from a seed | to do |
| `time` | Dates, durations and their text | to do |
| `path`, `args`, `log` | File paths, options of a program, log lines | to do |
| `sql` | What drivers of databases have in common | to do |
| `compress/deflate`, `compress/gzip` | Compression | to do |
| `archive/tar`, `archive/zip` | Archives | to do |
| `unicode`, `regex`, `template` | Properties of letters, patterns, text from templates | to do |
| `image/png`, `image/jpeg` | Pictures | to do |

Windows, drawing and input come after these and have no place yet.
