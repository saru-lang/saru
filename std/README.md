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
| `net/ip` | Addresses of version 4 and 6 | to do, first |
| `net/url` | URLs and percent encoding | to do, first |
| `net/dns` | Questions and answers of name servers | to do, first; `app` has a part of it |
| `net/tls` | TLS 1.3 | to do, first |
| `hash/crc32` | CRC-32 | to do |
| `hash/fast` | A hash for tables of any kind | to do |
| `crypto/sha256`, `crypto/sha512` | SHA-2 | to do, for TLS |
| `crypto/hmac` | HMAC and HKDF | to do, for TLS |
| `crypto/chacha20`, `crypto/aes` | Encryption with a check of its integrity | to do, for TLS |
| `crypto/x25519` | Agreement on a key | to do, for TLS |
| `crypto/ecdsa`, `crypto/ed25519`, `crypto/rsa` | Signatures | to do, for TLS |
| `crypto/x509` | Certificates | to do, for TLS |
| `encoding/hex` | Bytes as hexadecimal digits | done |
| `encoding/base64`, `encoding/binary` | Bytes as text, numbers as bytes | to do |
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
