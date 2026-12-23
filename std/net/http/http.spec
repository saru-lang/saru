# HTTP/1.1 for programs that answer requests, after RFC 9112.

use std.strconv
use std.strings

# head holds the header lines, and at is when the request came, in milliseconds
# since 1970.
type Request(method: bytes, path: bytes, head: bytes, body: bytes, at: int)

type Kind = Plain | Json | Html
type Response(status: int, kind: Kind, body: bytes)

# What a request does to the state of a program, and what it is told.
type Step[S](state: S, answer: Response)

const HEAD = 16384      # the most bytes that a head may have
const BODY = 1048576    # the most bytes that a body may have, with the sizes of its chunks
const TIME = 9007199254740992   # every time is less than this

# What a connection has sent begins with a whole request, with a part of one,
# or with something else, which gets status and ends the connection.
type Message = Got(request: Request, length: int, keep: bool) | More | Bad(status: int)

# A blank line ends the head: how many of the first n bytes that takes, or 0.
def head_end(s: bytes, n: int) -> e: int:
    decreases n
    check e == 0 or 4 <= e <= n
    if n < 4: return 0
    before = head_end(s, n - 1)
    if before > 0: return before
    return n if s[n - 4:n] == "\r\n\r\n" else 0

def lower(c: int) -> int:
    return c + 32 if 'A' <= c <= 'Z' else c

def alike(a: bytes, b: bytes) -> bool:
    return len(a) == len(b) and all(lower(a[i]) == lower(b[i]) for i in range(len(a)))

def is_blank(c: int) -> bool:
    return c == ' ' or c == '\t'

def trim_front(s: bytes) -> bytes:
    decreases len(s)
    if len(s) == 0: return s
    return trim_front(s[1:]) if is_blank(s[0]) else s

def trim(s: bytes) -> bytes:
    decreases len(s)
    if len(s) == 0: return s
    return trim(s[:len(s) - 1]) if is_blank(s[len(s) - 1]) else trim_front(s)

# A header line is a name without blanks, a colon and a value. Its '\r' is
# still there.
def is_header(line: bytes) -> bool:
    return len(line) > 0 and line[len(line) - 1] == '\r'
        and any(line[i] == ':' and all('!' <= c <= '~' and c != ':' for c in line[:i]) for i in range(1, len(line)))

def is_named(line: bytes, name: bytes) -> bool:
    return len(name) < len(line) - 1 and line[len(name)] == ':' and alike(line[:len(name)], name)

def value(line: bytes, name: bytes) -> bytes:
    return trim(line[len(name) + 1:len(line) - 1])

# The values that header lines give for a name.
def values(lines: list[bytes], name: bytes) -> list[bytes]:
    return [value(line, name) for line in lines if is_named(line, name)]

def parse_request(s: bytes, end: int, lines: list[bytes], first: list[bytes], at: int) -> Message:
    if len(first) != 3 or first[0] == "" or first[1] == "": return Bad(400)
    if first[2] != "HTTP/1.1\r" and first[2] != "HTTP/1.0\r": return Bad(505)
    if not all(is_header(line) for line in lines): return Bad(400)
    codings = values(lines, "transfer-encoding")
    lengths = values(lines, "content-length")
    keep = first[2] == "HTTP/1.1\r" and not any(alike(v, "close") for v in values(lines, "connection"))
    start = len(first[0]) + len(first[1]) + len(first[2]) + 3
    if len(codings) > 0:
        # Two answers to how long a body is would let one request hide another.
        if len(codings) > 1 or len(lengths) > 0 or first[2] != "HTTP/1.1\r": return Bad(400)
        if not alike(codings[0], "chunked"): return Bad(501)
        match chunks(s[end:], 0):
            case All(body, last):
                if last > BODY: return Bad(413)
                return Got(Request(first[0], first[1], s[start:end - 3], body, at), end + last, keep)
            case Short: return Bad(413) if len(s) - end >= BODY else More
            case Wrong: return Bad(400)
    if len(lengths) > 1 or not all(strconv.is_number(v) for v in lengths): return Bad(400)
    length = strconv.number(lengths[0]) if len(lengths) > 0 else 0
    if length > BODY: return Bad(413)
    if len(s) < end + length: return More
    return Got(Request(first[0], first[1], s[start:end - 3], s[end:end + length], at), end + length, keep)

def parse(s: bytes, at: int) -> Message:
    end = head_end(s, len(s) if len(s) < HEAD else HEAD)
    if end == 0: return More if len(s) < HEAD else Bad(431)
    lines = strings.split(s[:end - 3], '\n')
    return parse_request(s, end, lines[1:], strings.split(lines[0], ' '), at)

def reason(status: int) -> bytes:
    if status == 200: return "OK"
    if status == 201: return "Created"
    if status == 400: return "Bad Request"
    if status == 404: return "Not Found"
    if status == 409: return "Conflict"
    return "Other"

def kind_text(k: Kind) -> bytes:
    match k:
        case Plain: return "text/plain; charset=utf-8"
        case Json: return "application/json"
        case Html: return "text/html; charset=utf-8"

# An answer as it is sent. The answer to HEAD is bare: it leaves out the body.
def write(r: Response, keep: bool, bare: bool) -> bytes:
    return "HTTP/1.1 " + strconv.int_text(r.status) + " " + reason(r.status)
        + "\r\nContent-Type: " + kind_text(r.kind)
        + "\r\nContent-Length: " + strconv.int_text(len(r.body))
        + ("\r\n\r\n" if keep else "\r\nConnection: close\r\n\r\n")
        + ("" if bare else r.body)

# These only look and are never written to the log.
def only_looks(r: Request) -> bool:
    return r.method == "GET" or r.method == "HEAD"

# The log on disk holds each request that may change something: its size, its
# time and a checksum as 7 bytes each, then the request as it was sent. A
# record that is cut off or damaged ends the log.

def low_bytes(n: int, count: int) -> bytes:
    decreases count
    if count <= 0: return []
    return [n % 256] + low_bytes(n // 256, count - 1)

def from_bytes(s: bytes, count: int) -> int:
    decreases count
    if count <= 0: return 0
    return s[0] + 256 * from_bytes(s[1:], count - 1)

def checksum(s: bytes, start: int, n: int) -> int:
    decreases n
    if n <= 0: return start % 2147483647
    return (checksum(s, start, n - 1) * 16807 + s[n - 1]) % 2147483647

def record(s: bytes, at: int) -> bytes:
    return low_bytes(len(s), 7) + low_bytes(at, 7) + low_bytes(checksum(s, at, len(s)), 7) + s

# The size of the record that log begins with, or 0.
def whole_record(log: bytes) -> int:
    if len(log) < 21: return 0
    n = from_bytes(log, 7)
    if n <= 0 or len(log) < 21 + n: return 0
    sum_ok = from_bytes(log[14:], 7) == checksum(log[21:21 + n], from_bytes(log[7:], 7), n)
    return 21 + n if sum_ok else 0

def request_of(m: Message) -> Request:
    match m:
        case Got(request, length, keep): return request
        case More: return Request("", "", "", "", 0)
        case Bad(status): return Request("", "", "", "", 0)

def logged(log: bytes) -> list[Request]:
    decreases len(log)
    n = whole_record(log)
    if n == 0: return []
    m = parse(log[21:n], from_bytes(log[7:], 7))
    if not m is Got: return []
    return [request_of(m)] + logged(log[n:])

# Whether log consists of whole records only.
def intact(log: bytes) -> bool:
    decreases len(log)
    if log == "": return True
    n = whole_record(log)
    return n > 0 and parse(log[21:n], from_bytes(log[7:], 7)) is Got and intact(log[n:])

# Losing power while a record is written loses that record and nothing else.
law cut_record_is_dropped(log: bytes, s: bytes, at: int, cut: int):
    require intact(log) and 0 <= at < TIME and len(s) <= HEAD + BODY
    require 0 <= cut < len(record(s, at))
    check logged(log + record(s, at)[:cut]) == logged(log)

law whole_record_is_kept(log: bytes, s: bytes, at: int):
    require intact(log) and 0 <= at < TIME and 0 < len(s) <= HEAD + BODY
    require parse(s, at) is Got
    check intact(log + record(s, at))
    check logged(log + record(s, at)) == logged(log) + [request_of(parse(s, at))]
