# Paths with "/" between their parts.

use std.strings

spec is_abs(path: bytes) -> bool:
    return len(path) > 0 and path[0] == '/'

# Goes along the parts: "." and nothing lead nowhere, and ".." leads back, if
# there is something to go back from.
def walked(parts: list[bytes], rooted: bool, n: int) -> list[bytes]:
    decreases n
    if n <= 0: return []
    done = walked(parts, rooted, n - 1)
    part = parts[n - 1]
    if part == "" or part == ".": return done
    if part != "..": return done + [part]
    if len(done) > 0 and done[len(done) - 1] != "..": return done[:len(done) - 1]
    return done if rooted else done + [".."]

# The shortest path that leads to the same place, as far as the text can tell.
spec clean(path: bytes) -> bytes:
    rooted = is_abs(path)
    parts = strings.split(path, '/')
    way = strings.join(walked(parts, rooted, len(parts)), "/")
    if rooted: return "/" + way
    return "." if way == "" else way

# One path after the other. If b is empty, it is a, and the other way round.
spec join(a: bytes, b: bytes) -> bytes:
    if a == "" and b == "": return ""
    if a == "": return clean(b)
    if b == "": return clean(a)
    return clean(a + "/" + b)

# Without the "/" at its end.
def bare(path: bytes, n: int) -> r: int:
    decreases n
    check n < 0 or 0 <= r <= n
    if n <= 0 or path[n - 1] != '/': return n
    return bare(path, n - 1)

# Where the last part of the first n bytes begins.
def last_part(path: bytes, n: int) -> r: int:
    decreases n
    check n < 0 or 0 <= r <= n
    if n <= 0 or path[n - 1] == '/': return n
    return last_part(path, n - 1)

# The last part, as "b.txt" of "/a/b.txt".
spec base(path: bytes) -> bytes:
    if path == "": return "."
    n = bare(path, len(path))
    return "/" if n == 0 else path[last_part(path, n):n]

# All but the last part, as "/a" of "/a/b.txt".
spec dir(path: bytes) -> bytes:
    return clean(path[:last_part(path, len(path))])

# Where the last "." of the last part is, or -1.
def dot(path: bytes, n: int) -> r: int:
    decreases n
    check r == -1 or 0 <= r < n
    if n <= 0 or path[n - 1] == '/': return -1
    return n - 1 if path[n - 1] == '.' else dot(path, n - 1)

# What the name ends with, as ".txt" of "/a/b.txt".
spec ext(path: bytes) -> bytes:
    at = dot(path, len(path))
    return "" if at == -1 else path[at:]

# Whether a name fits a pattern, in which "*" stands for any bytes but "/" and
# "?" for one such byte.
def fits(pattern: bytes, name: bytes, i: int, k: int) -> bool:
    decreases len(pattern) - i, len(name) - k
    if i < 0 or k < 0: return False
    if i >= len(pattern): return k >= len(name)
    if pattern[i] == '*':
        return fits(pattern, name, i + 1, k) or k < len(name) and name[k] != '/' and fits(pattern, name, i, k + 1)
    if k >= len(name): return False
    return (pattern[i] == name[k] or pattern[i] == '?' and name[k] != '/') and fits(pattern, name, i + 1, k + 1)

spec matches(pattern: bytes, name: bytes) -> bool:
    return fits(pattern, name, 0, 0)
