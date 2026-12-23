# Addresses of the web, after RFC 3986.
#
#   https://ann@example.com:8080/a/b?x=1#top
#
# has the scheme "https", the user "ann", the host "example.com", the port 8080,
# the path "/a/b", the query "x=1" and the fragment "top". No part has its
# percent signs decoded.

use std.strconv
use std.strings

# The port is -1 if the text names none.
type Url(scheme: bytes, user: bytes, host: bytes, port: int, path: bytes, query: bytes, fragment: bytes)
type Parsed = Good(url: Url) | Bad

def is_letter(c: int) -> bool:
    return 'a' <= c <= 'z' or 'A' <= c <= 'Z'

# Whether c needs no percent sign anywhere.
def is_plain(c: int) -> bool:
    return is_letter(c) or strconv.is_digit(c) or c == '-' or c == '.' or c == '_' or c == '~'

def lower(c: int) -> int:
    return c + 32 if 'A' <= c <= 'Z' else c

def lowered(s: bytes) -> bytes:
    return [lower(c) for c in s]

# Where c is first, looking from i on, or len(s).
def find(s: bytes, c: int, i: int) -> at: int:
    decreases len(s) - i
    check at <= len(s) and (i > len(s) or i <= at) and (at == len(s) or i < 0 or s[at] == c)
    if i >= len(s): return len(s)
    return i if s[i] == c else find(s, c, i + 1)

def before(s: bytes, c: int) -> bytes:
    return s[:find(s, c, 0)]

# What follows the first c, or "" if there is none.
def after(s: bytes, c: int) -> bytes:
    return s[find(s, c, 0) + 1:] if find(s, c, 0) < len(s) else ""

# Only the characters that RFC 3986 lets stand in an address, with two
# hexadecimal digits after each percent sign.
def is_allowed(c: int) -> bool:
    return is_plain(c) or c in ":/?#[]@!$&'()*+,;=%"

def digit(c: int) -> int:
    if '0' <= c <= '9': return c - '0'
    if 'a' <= c <= 'f': return c - 'a' + 10
    if 'A' <= c <= 'F': return c - 'A' + 10
    return -1

def is_written(s: bytes) -> bool:
    return all(is_allowed(c) for c in s)
        and all(s[i] != '%' or i + 2 < len(s) and digit(s[i + 1]) >= 0 and digit(s[i + 2]) >= 0 for i in range(len(s)))

def is_scheme(s: bytes) -> bool:
    return len(s) > 0 and is_letter(s[0]) and all(is_letter(c) or strconv.is_digit(c) or c == '+' or c == '-' or c == '.' for c in s)

# A host in brackets is an address of version 6, whose colons begin no port.
def host_end(s: bytes) -> int:
    if len(s) > 0 and s[0] == '[': return find(s, ']', 0) + 1 if find(s, ']', 0) < len(s) else -1
    return find(s, ':', 0)

# server is what stands between "//" and the path: [user@]host[:port]
def with_server(scheme: bytes, server: bytes, path: bytes, query: bytes, fragment: bytes) -> Parsed:
    user = before(server, '@') if '@' in server else ""
    place = after(server, '@') if '@' in server else server
    end = host_end(place)
    if end <= 0 or '@' in place: return Bad
    port = place[end:]
    if port != "" and port != ":" and not (port[0] == ':' and len(port) <= 6 and strconv.is_number(port[1:]) and strconv.number(port[1:]) < 65536): return Bad
    return Good(Url(lowered(scheme), user, lowered(place[:end]), strconv.number(port[1:]) if len(port) > 1 else -1,
        "/" if path == "" else path, query, fragment))

# Only addresses with a host, as those of the web have.
spec parse(s: bytes) -> Parsed:
    if not is_written(s): return Bad
    scheme = before(s, ':')
    rest = after(s, ':')
    if not is_scheme(scheme) or rest[:2] != "//": return Bad
    fragment = after(rest, '#')
    main = before(rest, '#')
    query = after(main, '?')
    place = before(main, '?')[2:]
    server = before(place, '/')
    return with_server(scheme, server, place[len(server):], query, fragment)

spec format(u: Url) -> bytes:
    require u.port < 65536
    return u.scheme + "://" + (u.user + "@" if u.user != "" else "") + u.host
        + (":" + strconv.int_text(u.port) if u.port >= 0 else "") + u.path
        + ("?" + u.query if u.query != "" else "") + ("#" + u.fragment if u.fragment != "" else "")

# Any bytes as a part of an address: all but plain characters become "%" and two
# capital hexadecimal digits.

def capital(n: int) -> int:
    return '0' + n if n < 10 else 'A' + n - 10

def encode_first(s: bytes, n: int) -> bytes:
    decreases n
    if n <= 0: return ""
    c = s[n - 1]
    return encode_first(s, n - 1) + ([c] if is_plain(c) else ['%', capital(c // 16), capital(c % 16)])

spec encode(s: bytes) -> bytes:
    return encode_first(s, len(s))

# What s stands for from i on. A percent sign without two digits stands for
# itself, and '+' for a blank if the text is a part of a query.
def decode_from(s: bytes, plus: bool, i: int) -> bytes:
    decreases len(s) - i
    if i >= len(s): return ""
    if s[i] == '%' and i + 2 < len(s) and digit(s[i + 1]) >= 0 and digit(s[i + 2]) >= 0:
        return [digit(s[i + 1]) * 16 + digit(s[i + 2])] + decode_from(s, plus, i + 3)
    return [' ' if plus and s[i] == '+' else s[i]] + decode_from(s, plus, i + 1)

spec decode(s: bytes, plus: bool) -> bytes:
    return decode_from(s, plus, 0)

law comes_back(s: bytes, plus: bool):
    require all(0 <= c < 256 for c in s)
    check decode_from(encode_first(s, len(s)), plus, 0) == s

# The fields of a query such as "name=Ann+Lee&age=30", in order.
type Field(name: bytes, value: bytes)

def field(s: bytes) -> Field:
    return Field(decode_from(before(s, '='), True, 0), decode_from(after(s, '='), True, 0))

spec fields(query: bytes) -> list[Field]:
    return [field(part) for part in strings.split(query, '&') if part != ""]

# Nothing in an address can end a word or a line where it is written down.
def is_clean(s: bytes) -> bool:
    return all('!' <= c <= '~' for c in s)

law parts_are_clean(s: bytes, u: Url):
    require parse(s) == Good(u)
    check len(u.host) > 0 and is_clean(u.host) and len(u.path) > 0 and is_clean(u.path) and is_clean(u.query)
