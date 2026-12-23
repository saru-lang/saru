# Reads JSON (RFC 8259) and writes it back without the spaces.
# Numbers and strings keep the characters they were written with.

const DEEPEST = 1000   # arrays and objects may nest this far

type Json = Null | Bool(value: bool) | Number(digits: bytes) | Text(raw: bytes) | Array(items: list[Json]) | Object(members: list[Member])
type Member(key: bytes, value: Json)

# The character at i, or -1 outside the text.
def char(s: bytes, i: int) -> int:
    if 0 <= i < len(s): return s[i]
    return -1

# Lexical rules. Each gives the position after what it reads, or -1.

def is_space(c: int) -> bool:
    return c == ' ' or c == '\t' or c == '\n' or c == '\r'

def is_digit(c: int) -> bool:
    return '0' <= c <= '9'

def is_hex(c: int) -> bool:
    return is_digit(c) or 'a' <= c <= 'f' or 'A' <= c <= 'F'

def after_spaces(s: bytes, at: int) -> end: int:
    decreases len(s) - at
    check end >= at
    if not is_space(char(s, at)): return at
    return after_spaces(s, at + 1)

def after_digits(s: bytes, at: int) -> end: int:
    decreases len(s) - at
    check end >= at
    if not is_digit(char(s, at)): return at
    return after_digits(s, at + 1)

def after_integer(s: bytes, at: int) -> end: int:
    check end == -1 or end > at
    if char(s, at) == '0': return at + 1
    end = after_digits(s, at)
    return end if end > at else -1

def after_fraction(s: bytes, at: int) -> end: int:
    check end == -1 or end >= at
    if char(s, at) != '.': return at
    end = after_digits(s, at + 1)
    return end if end > at + 1 else -1

def after_exponent(s: bytes, at: int) -> end: int:
    check end == -1 or end >= at
    if char(s, at) != 'e' and char(s, at) != 'E': return at
    start = at + 2 if char(s, at + 1) == '+' or char(s, at + 1) == '-' else at + 1
    end = after_digits(s, start)
    return end if end > start else -1

def after_number(s: bytes, at: int) -> end: int:
    check end == -1 or end > at
    whole = after_integer(s, at + 1 if char(s, at) == '-' else at)
    if whole == -1: return -1
    part = after_fraction(s, whole)
    if part == -1: return -1
    return after_exponent(s, part)

def is_escaped(c: int) -> bool:
    return any(c == e for e in "\"\\/bfnrt")

def is_unicode(s: bytes, at: int) -> bool:
    return all(is_hex(char(s, at + k)) for k in range(4))

# Reads the rest of a string and its closing quote.
def after_string(s: bytes, at: int) -> end: int:
    decreases len(s) - at
    check end == -1 or end > at
    c = char(s, at)
    if c < ' ': return -1
    if c == '"': return at + 1
    if c != '\\': return after_string(s, at + 1)
    if is_escaped(char(s, at + 1)): return after_string(s, at + 2)
    if char(s, at + 1) == 'u' and is_unicode(s, at + 2): return after_string(s, at + 6)
    return -1

# Grammar.

type Read = Bad | Good(value: Json, end: int)

def moves(r: Read, at: int) -> bool:
    match r:
        case Bad: return True
        case Good(v, end): return end > at

def read_word(s: bytes, at: int, word: bytes, value: Json) -> r: Read:
    check len(word) > 0 and moves(r, at) or len(word) == 0
    if s[at:at + len(word)] == word: return Good(value, at + len(word))
    return Bad

def read_value(s: bytes, start: int, depth: int) -> r: Read:
    decreases len(s) - start, 1
    check moves(r, start)
    at = after_spaces(s, start)
    c = char(s, at)
    if c == -1: return Bad
    if c == 'n': return read_word(s, at, "null", Null)
    if c == 't': return read_word(s, at, "true", Bool(True))
    if c == 'f': return read_word(s, at, "false", Bool(False))
    if c == '"':
        end = after_string(s, at + 1)
        if end == -1: return Bad
        return Good(Text(s[at + 1:end - 1]), end)
    if c == '[':
        if depth <= 0: return Bad
        first = after_spaces(s, at + 1)
        if char(s, first) == ']': return Good(Array([]), first + 1)
        return read_items(s, at + 1, depth - 1, [])
    if c == '{':
        if depth <= 0: return Bad
        first = after_spaces(s, at + 1)
        if char(s, first) == '}': return Good(Object([]), first + 1)
        return read_members(s, at + 1, depth - 1, [])
    end = after_number(s, at)
    if end == -1: return Bad
    return Good(Number(s[at:end]), end)

def read_items(s: bytes, at: int, depth: int, done: list[Json]) -> r: Read:
    decreases len(s) - at, 2
    check moves(r, at)
    match read_value(s, at, depth):
        case Bad: return Bad
        case Good(value, end):
            next = after_spaces(s, end)
            if char(s, next) == ',': return read_items(s, next + 1, depth, done + [value])
            if char(s, next) == ']': return Good(Array(done + [value]), next + 1)
            return Bad

def read_members(s: bytes, start: int, depth: int, done: list[Member]) -> r: Read:
    decreases len(s) - start, 2
    check moves(r, start)
    at = after_spaces(s, start)
    if char(s, at) != '"': return Bad
    quote = after_string(s, at + 1)
    if quote == -1: return Bad
    colon = after_spaces(s, quote)
    if char(s, colon) != ':': return Bad
    match read_value(s, colon + 1, depth):
        case Bad: return Bad
        case Good(value, end):
            all_done = done + [Member(s[at + 1:quote - 1], value)]
            next = after_spaces(s, end)
            if char(s, next) == ',': return read_members(s, next + 1, depth, all_done)
            if char(s, next) == '}': return Good(Object(all_done), next + 1)
            return Bad

# Writing.

def show(v: Json) -> bytes:
    decreases size(v), 0
    match v:
        case Null: return "null"
        case Bool(b): return "true" if b else "false"
        case Number(digits): return digits
        case Text(raw): return "\"" + raw + "\""
        case Array(items): return "[" + show_items(items, len(items)) + "]"
        case Object(members): return "{" + show_members(members, len(members)) + "}"

def show_items(items: list[Json], n: int) -> bytes:
    decreases size(items), n
    if n <= 0 or n > len(items): return ""
    comma = "," if n > 1 else ""
    return show_items(items, n - 1) + comma + show(items[n - 1])

def show_members(members: list[Member], n: int) -> bytes:
    decreases size(members), n
    if n <= 0 or n > len(members): return ""
    comma = "," if n > 1 else ""
    m = members[n - 1]
    return show_members(members, n - 1) + comma + "\"" + m.key + "\":" + show(m.value)

spec compact(input: bytes) -> bytes:
    match read_value(input, 0, DEEPEST):
        case Bad: return "not JSON\n"
        case Good(value, end):
            if after_spaces(input, end) < len(input): return "not JSON\n"
            return show(value) + "\n"
