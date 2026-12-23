# JSON, after RFC 8259.
#
# The text of a string is what it means, with \n and é decoded to UTF-8.
# A number keeps the characters it is written with, so none loses a digit.
# Members of an object keep their order, and all of those with one name are kept.

const DEEPEST = 1000    # arrays and objects may nest this far

type Value = Null | Bool(value: bool) | Number(digits: bytes) | Text(value: bytes)
    | Array(items: list[Value]) | Object(members: list[Member])
type Member(name: bytes, value: Value)

type Read = Good(value: Value) | Bad(at: int)       # at is where it goes wrong

# The character at i, or -1 outside the text.
def char(s: bytes, i: int) -> int:
    return s[i] if 0 <= i < len(s) else -1

def is_space(c: int) -> bool:
    return c == ' ' or c == '\t' or c == '\n' or c == '\r'

def is_digit(c: int) -> bool:
    return '0' <= c <= '9'

def after_spaces(s: bytes, at: int) -> end: int:
    decreases len(s) - at
    check end >= at
    return after_spaces(s, at + 1) if is_space(char(s, at)) else at

# Numbers. Each def gives the place after what it reads, or -1.

def after_digits(s: bytes, at: int) -> end: int:
    decreases len(s) - at
    check end >= at
    return after_digits(s, at + 1) if is_digit(char(s, at)) else at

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
    return -1 if part == -1 else after_exponent(s, part)

# Strings

def hex_digit(c: int) -> int:
    if '0' <= c <= '9': return c - '0'
    if 'a' <= c <= 'f': return c - 'a' + 10
    if 'A' <= c <= 'F': return c - 'A' + 10
    return -1

# What four hexadecimal digits at a place say, or -1.
def unit(s: bytes, at: int) -> n: int:
    check -1 <= n < 65536
    if not all(hex_digit(char(s, at + k)) >= 0 for k in range(4)): return -1
    return hex_digit(char(s, at)) * 4096 + hex_digit(char(s, at + 1)) * 256 + hex_digit(char(s, at + 2)) * 16 + hex_digit(char(s, at + 3))

def utf8(c: int) -> bytes:
    if c < 0x80: return [c]
    if c < 0x800: return [0xc0 + c // 64, 0x80 + c % 64]
    if c < 0x10000: return [0xe0 + c // 4096, 0x80 + c // 64 % 64, 0x80 + c % 64]
    return [0xf0 + c // 262144, 0x80 + c // 4096 % 64, 0x80 + c // 64 % 64, 0x80 + c % 64]

# What one character of a string means and how long it is written, or a length
# of 0 if it is wrong. s[at] is not the end of the string.
type Piece(means: bytes, length: int)

def escaped(s: bytes, at: int) -> p: Piece:
    check 0 <= p.length <= 12
    c = char(s, at + 1)
    if c == '"' or c == '\\' or c == '/': return Piece([c], 2)
    if c == 'b': return Piece([8], 2)
    if c == 'f': return Piece([12], 2)
    if c == 'n': return Piece([10], 2)
    if c == 'r': return Piece([13], 2)
    if c == 't': return Piece([9], 2)
    if c != 'u' or unit(s, at + 2) < 0: return Piece("", 0)
    high = unit(s, at + 2)
    low = unit(s, at + 8) if char(s, at + 6) == '\\' and char(s, at + 7) == 'u' else -1
    # Two halves make a character beyond 0xffff. A half alone has no meaning, and
    # U+FFFD stands for it.
    if 0xd800 <= high < 0xdc00 and 0xdc00 <= low < 0xe000: return Piece(utf8(0x10000 + (high - 0xd800) * 1024 + low - 0xdc00), 12)
    return Piece(utf8(0xfffd if 0xd800 <= high < 0xe000 else high), 6)

def piece(s: bytes, at: int) -> p: Piece:
    check 0 <= p.length <= 12
    c = char(s, at)
    if c < ' ': return Piece("", 0)
    return escaped(s, at) if c == '\\' else Piece([c], 1)

type Quoted = Is(value: bytes, end: int) | Wrong(at: int)

def goes_on(q: Quoted, at: int) -> bool:
    match q:
        case Is(value, end): return end > at
        case Wrong(where): return True

# The rest of a string from at on, with its closing quote.
def quoted(s: bytes, at: int, done: bytes) -> q: Quoted:
    decreases len(s) - at
    check goes_on(q, at)
    if at < 0 or at >= len(s): return Wrong(at)
    if s[at] == '"': return Is(done, at + 1)
    p = piece(s, at)
    if p.length == 0: return Wrong(at)
    return quoted(s, at + p.length, done + p.means)

# Values

type Found = Some(value: Value, end: int) | Nothing(at: int)

def moves(f: Found, at: int) -> bool:
    match f:
        case Some(value, end): return end > at
        case Nothing(where): return True

def word(s: bytes, at: int, name: bytes, value: Value) -> f: Found:
    check len(name) == 0 or moves(f, at)
    return Some(value, at + len(name)) if s[at:at + len(name)] == name else Nothing(at)

def value_at(s: bytes, start: int, depth: int) -> r: Found:
    decreases len(s) - start, 1
    check moves(r, start)
    at = after_spaces(s, start)
    c = char(s, at)
    if c == 'n': return word(s, at, "null", Null)
    if c == 't': return word(s, at, "true", Bool(True))
    if c == 'f': return word(s, at, "false", Bool(False))
    if c == '"':
        match quoted(s, at + 1, ""):
            case Is(value, end): return Some(Text(value), end)
            case Wrong(where): return Nothing(where)
    if c == '[':
        if depth <= 0: return Nothing(at)
        first = after_spaces(s, at + 1)
        if char(s, first) == ']': return Some(Array([]), first + 1)
        return items_at(s, at + 1, depth - 1, [])
    if c == '{':
        if depth <= 0: return Nothing(at)
        first = after_spaces(s, at + 1)
        if char(s, first) == '}': return Some(Object([]), first + 1)
        return members_at(s, at + 1, depth - 1, [])
    end = after_number(s, at)
    return Nothing(at) if end == -1 else Some(Number(s[at:end]), end)

def items_at(s: bytes, at: int, depth: int, done: list[Value]) -> r: Found:
    decreases len(s) - at, 2
    check moves(r, at)
    match value_at(s, at, depth):
        case Nothing(where): return Nothing(where)
        case Some(value, end):
            next = after_spaces(s, end)
            if char(s, next) == ',': return items_at(s, next + 1, depth, done + [value])
            return Some(Array(done + [value]), next + 1) if char(s, next) == ']' else Nothing(next)

def members_at(s: bytes, start: int, depth: int, done: list[Member]) -> r: Found:
    decreases len(s) - start, 2
    check moves(r, start)
    at = after_spaces(s, start)
    if char(s, at) != '"': return Nothing(at)
    match quoted(s, at + 1, ""):
        case Wrong(where): return Nothing(where)
        case Is(name, quote):
            colon = after_spaces(s, quote)
            if char(s, colon) != ':': return Nothing(colon)
            match value_at(s, colon + 1, depth):
                case Nothing(where): return Nothing(where)
                case Some(value, end):
                    next = after_spaces(s, end)
                    if char(s, next) == ',': return members_at(s, next + 1, depth, done + [Member(name, value)])
                    return Some(Object(done + [Member(name, value)]), next + 1) if char(s, next) == '}' else Nothing(next)

# A text is one value with nothing but spaces around it.
spec read(s: bytes) -> Read:
    match value_at(s, 0, DEEPEST):
        case Nothing(at): return Bad(at)
        case Some(value, end):
            rest = after_spaces(s, end)
            return Good(value) if rest >= len(s) else Bad(rest)

# The first member of an object with a name, or Null.
def member_from(members: list[Member], name: bytes, i: int) -> Value:
    decreases len(members) - i
    if i < 0 or i >= len(members): return Null
    return members[i].value if members[i].name == name else member_from(members, name, i + 1)

spec member(v: Value, name: bytes) -> Value:
    match v:
        case Object(members): return member_from(members, name, 0)
        case _: return Null

# Writing, without any spaces

def hex_letter(n: int) -> int:
    return '0' + n if n < 10 else 'a' + n - 10

def in_string(c: int) -> bytes:
    if c == '"': return "\\\""
    if c == '\\': return "\\\\"
    if c == 10: return "\\n"
    if c == 13: return "\\r"
    if c == 9: return "\\t"
    if 0 <= c < ' ': return "\\u00" + [hex_letter(c // 16), hex_letter(c % 16)]
    return [c]

def in_quotes(s: bytes, n: int) -> bytes:
    decreases n
    if n <= 0: return ""
    return in_quotes(s, n - 1) + in_string(s[n - 1])

def text(s: bytes) -> bytes:
    return "\"" + in_quotes(s, len(s)) + "\""

def written(v: Value) -> bytes:
    decreases size(v), 0
    match v:
        case Null: return "null"
        case Bool(b): return "true" if b else "false"
        case Number(digits): return digits
        case Text(value): return text(value)
        case Array(items): return "[" + items_written(items, len(items)) + "]"
        case Object(members): return "{" + members_written(members, len(members)) + "}"

def items_written(items: list[Value], n: int) -> bytes:
    decreases size(items), n
    if n <= 0 or n > len(items): return ""
    return items_written(items, n - 1) + ("," if n > 1 else "") + written(items[n - 1])

def members_written(members: list[Member], n: int) -> bytes:
    decreases size(members), n
    if n <= 0 or n > len(members): return ""
    m = members[n - 1]
    return members_written(members, n - 1) + ("," if n > 1 else "") + text(m.name) + ":" + written(m.value)

spec write(v: Value) -> bytes:
    return written(v)

def is_text(s: bytes) -> bool:
    return all(0 <= c < 256 for c in s)

# Whether v is a value that JSON can hold, with at most depth levels.
def is_sound(v: Value, depth: int) -> bool:
    decreases size(v)
    match v:
        case Number(digits): return len(digits) > 0 and after_number(digits, 0) == len(digits)
        case Text(value): return is_text(value)
        case Array(items): return depth > 0 and all(is_sound(x, depth - 1) for x in items)
        case Object(members): return depth > 0 and all(is_text(m.name) and is_sound(m.value, depth - 1) for m in members)
        case _: return True

law comes_back(v: Value):
    require is_sound(v, DEEPEST)
    check read(written(v)) == Good(v)
