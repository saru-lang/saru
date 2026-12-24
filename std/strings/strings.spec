# Texts, which are bytes. Letters are those of ASCII; all other bytes stay as
# they are.

def is_space(c: int) -> bool:
    return c == ' ' or 9 <= c <= 13

def lower(c: int) -> int:
    return c + 32 if 'A' <= c <= 'Z' else c

def upper(c: int) -> int:
    return c - 32 if 'a' <= c <= 'z' else c

spec to_lower(s: bytes) -> bytes:
    return [lower(c) for c in s]

spec to_upper(s: bytes) -> bytes:
    return [upper(c) for c in s]

# Whether two texts differ in nothing but small and capital letters.
spec equal_fold(a: bytes, b: bytes) -> bool:
    return len(a) == len(b) and all(lower(a[i]) == lower(b[i]) for i in range(len(a)))

# Finding

def is_at(s: bytes, part: bytes, i: int) -> bool:
    return 0 <= i and i + len(part) <= len(s) and s[i:i + len(part)] == part

spec has_prefix(s: bytes, part: bytes) -> bool:
    return is_at(s, part, 0)

spec has_suffix(s: bytes, part: bytes) -> bool:
    return is_at(s, part, len(s) - len(part))

spec contains(s: bytes, part: bytes) -> bool:
    return any(is_at(s, part, i) for i in range(len(s) + 1))

# The first place from i on where part begins, or -1.
def index_from(s: bytes, part: bytes, i: int) -> at: int:
    decreases len(s) - i
    check at == -1 or i <= at <= len(s) and is_at(s, part, at)
    if i < 0 or i + len(part) > len(s): return -1
    return i if is_at(s, part, i) else index_from(s, part, i + 1)

spec index(s: bytes, part: bytes) -> int:
    return index_from(s, part, 0)

law index_is_first(s: bytes, part: bytes) for index:
    check index(s, part) != -1 or not contains(s, part)
    check not any(is_at(s, part, i) for i in range(index(s, part)))

# The last place up to i where part begins, or -1.
def last_index_to(s: bytes, part: bytes, i: int) -> at: int:
    decreases i
    check at == -1 or 0 <= at <= i and is_at(s, part, at)
    if i < 0: return -1
    return i if is_at(s, part, i) else last_index_to(s, part, i - 1)

spec last_index(s: bytes, part: bytes) -> int:
    return last_index_to(s, part, len(s) - len(part))

# The first place of any of the bytes in these, or -1.
def any_from(s: bytes, these: bytes, i: int) -> at: int:
    decreases len(s) - i
    check at == -1 or i <= at < len(s) and s[at] in these
    if i < 0 or i >= len(s): return -1
    return i if s[i] in these else any_from(s, these, i + 1)

spec index_any(s: bytes, these: bytes) -> int:
    return any_from(s, these, 0)

# How often part is in s, where one ends before the next begins.
def count_from(s: bytes, part: bytes, i: int) -> n: int:
    decreases len(s) - i
    check n >= 0 and (n == 0 or n <= len(s) - i)
    if i < 0 or i >= len(s) or part == "": return 0
    return 1 + count_from(s, part, i + len(part)) if is_at(s, part, i) else count_from(s, part, i + 1)

spec count(s: bytes, part: bytes) -> n: int:
    require len(part) > 0
    check 0 <= n <= len(s)
    return count_from(s, part, 0)

# Splitting and joining

# Splitting always gives at least one part: split("", c) is [""].
def split_first(s: bytes, by: int, n: int) -> list[bytes]:
    decreases n
    if n <= 0: return [""]
    before = split_first(s, by, n - 1)
    if s[n - 1] == by: return before + [""]
    last = len(before) - 1
    return set(before, last, before[last] + [s[n - 1]])

def split(s: bytes, by: int) -> list[bytes]:
    return split_first(s, by, len(s))

def join_first(parts: list[bytes], by: bytes, n: int) -> bytes:
    decreases n
    if n <= 0: return ""
    if n == 1: return parts[0]
    return join_first(parts, by, n - 1) + by + parts[n - 1]

# The parts with by between each two of them.
spec join(parts: list[bytes], by: bytes) -> bytes:
    return join_first(parts, by, len(parts))

law split_comes_back(s: bytes, by: int):
    check join_first(split(s, by), [by], len(split(s, by))) == s

# The words of s, which have white space between them. No word is empty.
def words_first(s: bytes, n: int) -> list[bytes]:
    decreases n
    if n <= 0: return []
    before = words_first(s, n - 1)
    if is_space(s[n - 1]): return before
    if n == 1 or is_space(s[n - 2]): return before + [[s[n - 1]]]
    last = len(before) - 1
    return set(before, last, before[last] + [s[n - 1]])

spec fields(s: bytes) -> list[bytes]:
    return words_first(s, len(s))

# The lines of s, each with the line feed that ends it. The last may have none.
def lines_first(s: bytes, n: int) -> list[bytes]:
    decreases n
    if n <= 0: return []
    before = lines_first(s, n - 1)
    if n == 1 or s[n - 2] == '\n': return before + [[s[n - 1]]]
    last = len(before) - 1
    return set(before, last, before[last] + [s[n - 1]])

spec lines(s: bytes) -> list[bytes]:
    return lines_first(s, len(s))

# What is ahead of the first by and what is after it.
type Cut(before: bytes, after: bytes, found: bool)

spec cut(s: bytes, by: bytes) -> Cut:
    at = index(s, by)
    return Cut(s, "", False) if at == -1 else Cut(s[:at], s[at + len(by):], True)

# The same for the last by.
spec cut_last(s: bytes, by: bytes) -> Cut:
    at = last_index(s, by)
    return Cut("", s, False) if at == -1 else Cut(s[:at], s[at + len(by):], True)

# At most n parts, the last of which may still have by in it.
spec split_n(s: bytes, by: bytes, n: int) -> list[bytes]:
    require n >= 1 and len(by) > 0
    return parts_of(s, by, n)

def parts_of(s: bytes, by: bytes, n: int) -> list[bytes]:
    decreases n
    at = index(s, by)
    return [s] if n <= 1 or at == -1 else [s[:at]] + parts_of(s[at + len(by):], by, n - 1)

# Taking off the ends

# How many bytes at the start are among these.
def left(s: bytes, these: bytes, i: int) -> n: int:
    decreases len(s) - i
    check i < 0 or i > len(s) or i <= n <= len(s)
    if i < 0 or i >= len(s) or not s[i] in these: return i
    return left(s, these, i + 1)

# Where what ends the first n bytes and is among these begins.
def right(s: bytes, these: bytes, n: int) -> at: int:
    decreases n
    check n < 0 or 0 <= at <= n
    if n <= 0 or not s[n - 1] in these: return n
    return right(s, these, n - 1)

spec trim_left(s: bytes, these: bytes) -> bytes:
    return s[left(s, these, 0):]

spec trim_right(s: bytes, these: bytes) -> bytes:
    return s[:right(s, these, len(s))]

spec trim(s: bytes, these: bytes) -> bytes:
    return trim_left(trim_right(s, these), these)

# Without the white space at both ends.
spec trim_space(s: bytes) -> bytes:
    return trim(s, " \t\n\x0b\x0c\r")

spec trim_prefix(s: bytes, part: bytes) -> bytes:
    return s[len(part):] if has_prefix(s, part) else s

spec trim_suffix(s: bytes, part: bytes) -> bytes:
    return s[:len(s) - len(part)] if has_suffix(s, part) else s

# Replacing

# s from i on, where new stands for each part. Looking goes on after a part, so
# "aaa" has "aa" once.
def replaced(s: bytes, part: bytes, new: bytes, i: int) -> bytes:
    decreases len(s) - i
    if i < 0 or i >= len(s): return ""
    if part != "" and is_at(s, part, i): return new + replaced(s, part, new, i + len(part))
    return [s[i]] + replaced(s, part, new, i + 1)

spec replace(s: bytes, part: bytes, new: bytes) -> bytes:
    return replaced(s, part, new, 0)

# Several changes in one pass. Where more than one part begins, the first in
# the list counts, and what is put in is not looked at again.
type Change(part: bytes, new: bytes)

def fitting(s: bytes, i: int, changes: list[Change], k: int) -> at: int:
    decreases len(changes) - k
    check at == -1 or k <= at < len(changes) and changes[at].part != "" and is_at(s, changes[at].part, i)
    if k < 0 or k >= len(changes): return -1
    if changes[k].part != "" and is_at(s, changes[k].part, i): return k
    return fitting(s, i, changes, k + 1)

def changed(s: bytes, changes: list[Change], i: int) -> bytes:
    decreases len(s) - i
    if i < 0 or i >= len(s): return ""
    at = fitting(s, i, changes, 0)
    if at == -1: return [s[i]] + changed(s, changes, i + 1)
    return changes[at].new + changed(s, changes, i + len(changes[at].part))

spec replace_each(s: bytes, changes: list[Change]) -> bytes:
    return changed(s, changes, 0)
