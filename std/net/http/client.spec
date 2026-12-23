# HTTP/1.1 for programs that ask others, after RFC 9112.

use std.strconv
use std.strings

type Header(name: bytes, value: bytes)

# target is a path with its query, such as "/a?b=1".
type Call(method: bytes, host: bytes, target: bytes, headers: list[Header], body: bytes)

# Whether nothing in a call could end a line or a word too early.
def is_word(s: bytes) -> bool:
    return len(s) > 0 and all('!' <= c <= '~' and c != ':' for c in s)

def is_line(s: bytes) -> bool:
    return all(c != '\r' and c != '\n' and c != 0 for c in s)

def is_sound(c: Call) -> bool:
    return is_word(c.method) and len(c.host) > 0 and all('!' <= x <= '~' for x in c.host)
        and len(c.target) > 0 and all('!' <= x <= '~' for x in c.target)
        and all(is_word(h.name) and is_line(h.value) for h in c.headers)

def header_lines(hs: list[Header], n: int) -> bytes:
    decreases n
    if n <= 0: return ""
    return header_lines(hs, n - 1) + hs[n - 1].name + ": " + hs[n - 1].value + "\r\n"

# The connection serves for one call.
spec write_call(c: Call) -> bytes:
    require is_sound(c)
    return c.method + " " + c.target + " HTTP/1.1\r\nHost: " + c.host + "\r\nConnection: close\r\n"
        + header_lines(c.headers, len(c.headers))
        + ("Content-Length: " + strconv.int_text(len(c.body)) + "\r\n" if c.body != "" or c.method == "POST" or c.method == "PUT" else "")
        + "\r\n" + c.body

type Reply(status: int, headers: list[Header], body: bytes)

# What came so far is a whole reply, a part of one, or something else.
type Read = Whole(reply: Reply) | Partial | Broken

def colon(line: bytes, i: int) -> at: int:
    decreases len(line) - i
    check at <= len(line) and (i > len(line) or i <= at)
    if i >= len(line): return len(line)
    return i if line[i] == ':' else colon(line, i + 1)

# line has its '\r' and is one that is_header accepts.
def header(line: bytes) -> Header:
    at = colon(line, 0)
    return Header(line[:at], trim(line[at + 1:len(line) - 1]))

# A body may come in chunks. Each is its size in hexadecimal digits, a line
# end, as many bytes and a line end. One of size 0 is the last, and header
# lines may follow it.

def digit(c: int) -> int:
    if '0' <= c <= '9': return c - '0'
    if 'a' <= c <= 'f': return c - 'a' + 10
    if 'A' <= c <= 'F': return c - 'A' + 10
    return -1

# How many digits s has from i on.
def digits(s: bytes, i: int) -> n: int:
    decreases len(s) - i
    check n >= 0 and (i > len(s) or i + n <= len(s))
    if i >= len(s) or i < 0 or digit(s[i]) < 0: return 0
    return 1 + digits(s, i + 1)

def hex_number(s: bytes, n: int) -> int:
    decreases n
    if n <= 0: return 0
    return 16 * hex_number(s, n - 1) + digit(s[n - 1])

# Where the first line end from i on begins, or -1.
def line_end(s: bytes, i: int) -> at: int:
    decreases len(s) - i
    check at == -1 or i <= at and at + 2 <= len(s)
    if i < 0 or i + 2 > len(s): return -1
    return i if s[i:i + 2] == "\r\n" else line_end(s, i + 1)

# end is how much of the text the body took.
type Chunks = All(body: bytes, end: int) | Short | Wrong

# The blank line that ends a chunked body, with the header lines before it.
def finished(s: bytes, at: int) -> Chunks:
    decreases len(s) - at
    end = line_end(s, at)
    if end < 0: return Short
    return All("", end + 2) if end == at else finished(s, end + 2)

const LINE = 4096       # the most bytes that the line with a size may have

def chunks(s: bytes, at: int) -> Chunks:
    decreases len(s) - at
    end = line_end(s, at)
    if end < 0: return Short if len(s) - at <= LINE else Wrong
    n = digits(s[at:end], 0)
    if n == 0 or n > 8: return Wrong
    length = hex_number(s[at:end], n)
    if length <= 0: return finished(s, end + 2)
    next = end + 2 + length
    if next + 2 > len(s): return Short
    if s[next:next + 2] != "\r\n": return Wrong
    match chunks(s, next + 2):
        case All(body, last): return All(s[end + 2:next] + body, last)
        case Short: return Short
        case Wrong: return Wrong

# Some replies never have a body.
def is_bare(method: bytes, status: int) -> bool:
    return method == "HEAD" or status == 204 or status == 304 or 100 <= status < 200

# rest is what follows the head. Without a length, the body goes on until the
# other side ends the connection, which ended tells.
def body_of(method: bytes, status: int, lines: list[bytes], rest: bytes, ended: bool) -> Chunks:
    if is_bare(method, status): return All("", 0)
    codings = values(lines, "transfer-encoding")
    if len(codings) > 0:
        return chunks(rest, 0) if len(codings) == 1 and alike(codings[0], "chunked") else Wrong
    lengths = values(lines, "content-length")
    if len(lengths) == 0: return All(rest, len(rest)) if ended else Short
    if not all(strconv.is_number(v) and v == lengths[0] for v in lengths): return Wrong
    n = strconv.number(lengths[0])
    return All(rest[:n], n) if len(rest) >= n else Short

def is_status(line: bytes) -> bool:
    return len(line) >= 13 and (line[:9] == "HTTP/1.1 " or line[:9] == "HTTP/1.0 ")
        and strconv.is_number(line[9:12]) and line[9] != '0' and (line[12] == ' ' or line[12] == '\r')

# method is that of the call. When ended, nothing more will come.
spec read_reply(method: bytes, s: bytes, ended: bool) -> Read:
    end = head_end(s, len(s) if len(s) < HEAD else HEAD)
    if end == 0: return Partial if len(s) < HEAD and not ended else Broken
    lines = strings.split(s[:end - 3], '\n')
    if not is_status(lines[0]) or not all(is_header(line) for line in lines[1:]): return Broken
    status = strconv.number(lines[0][9:12])
    match body_of(method, status, lines[1:], s[end:], ended):
        case All(body, last): return Whole(Reply(status, [header(line) for line in lines[1:]], body))
        case Short: return Broken if ended else Partial
        case Wrong: return Broken
