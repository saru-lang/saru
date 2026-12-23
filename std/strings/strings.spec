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

spec starts_with(s: bytes, part: bytes) -> bool:
    return is_at(s, part, 0)

spec ends_with(s: bytes, part: bytes) -> bool:
    return is_at(s, part, len(s) - len(part))

spec contains(s: bytes, part: bytes) -> bool:
    return any(is_at(s, part, i) for i in range(len(s) + 1))

# The first place where part begins, or -1.
spec index(s: bytes, part: bytes) -> at: int:
    check at == -1 or is_at(s, part, at)
    check not any(is_at(s, part, i) for i in range(len(s) + 1 if at == -1 else at))

# The last place where part begins, or -1.
spec last_index(s: bytes, part: bytes) -> at: int:
    check at == -1 or is_at(s, part, at)
    check not any(is_at(s, part, i) for i in range(at + 1, len(s) + 1))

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

# Without the white space at both ends: s is front + t + back.
spec trim(s: bytes) -> t: bytes:
    check t == "" or not is_space(t[0]) and not is_space(t[len(t) - 1])
    check any(s[i:i + len(t)] == t and all(is_space(c) for c in s[:i]) and all(is_space(c) for c in s[i + len(t):])
        for i in range(len(s) - len(t) + 1))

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
