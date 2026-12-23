# The binary form of ASN.1 that certificates and signatures have, after X.690.
# Everything is an item: a byte that says its kind, a length and as many bytes,
# which for some kinds are items themselves.

type Item(kind: int, whole: bytes, body: bytes)     # whole is the item with its kind and length
type Items = All(items: list[Item]) | Broken

const NUMBER = 0x02
const BITS = 0x03
const BYTES = 0x04
const NAME = 0x06       # an object identifier
const ROW = 0x30        # a sequence of items
const SET = 0x31

# The number that n bytes from at on give, the largest place first.
def big(s: bytes, at: int, n: int) -> int:
    decreases n
    if n <= 0: return 0
    return 256 * big(s, at, n - 1) + s[at + n - 1]

# How many bytes say the length of the item that begins at at, or 0 if they are
# wrong. A length below 128 is one byte. Otherwise the first byte says how many
# follow, which must be as few as possible.
def width(s: bytes, at: int) -> n: int:
    check n == 0 or 1 <= n <= 4 and at + 1 + n <= len(s)
    if at < 0 or at + 2 > len(s): return 0
    if s[at + 1] < 128: return 1
    count = s[at + 1] - 128
    if count < 1 or count > 3 or at + 2 + count > len(s) or s[at + 2] == 0: return 0
    return 0 if count == 1 and s[at + 2] < 128 else 1 + count

def length(s: bytes, at: int) -> int:
    return s[at + 1] if width(s, at) == 1 else big(s, at + 2, width(s, at) - 1)

# Where the item that begins at at ends, or -1.
def item_end(s: bytes, at: int) -> end: int:
    check end == -1 or at + 2 <= end <= len(s)
    if width(s, at) == 0 or length(s, at) < 0: return -1
    end = at + 1 + width(s, at) + length(s, at)
    return end if end <= len(s) else -1

def items_from(s: bytes, at: int) -> Items:
    decreases len(s) - at
    if at >= len(s): return All([])
    end = item_end(s, at)
    if end < 0: return Broken
    match items_from(s, end):
        case All(more): return All([Item(s[at], s[at:end], s[at + 1 + width(s, at):end])] + more)
        case Broken: return Broken

# The items that s consists of.
spec items(s: bytes) -> Items:
    return items_from(s, 0)

# The items within the only item of s, which must be of a certain kind.
spec within(s: bytes, kind: int) -> Items:
    end = item_end(s, 0)
    if end != len(s) or s[0] != kind: return Broken
    return items(s[1 + width(s, 0):])
