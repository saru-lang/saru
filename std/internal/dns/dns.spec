# Asking name servers for the addresses of hosts, after RFC 1035 and RFC 3596.

use std.strings

type Kind = V4 | V6

def number_of(k: Kind) -> int:
    match k:
        case V4: return 1
        case V6: return 28

def size_of(k: Kind) -> int:
    match k:
        case V4: return 4
        case V6: return 16

# A name is one or more labels with dots between them. One more dot may follow.
def bare(name: bytes) -> bytes:
    return name[:len(name) - 1] if len(name) > 1 and name[len(name) - 1] == '.' else name

def is_name(name: bytes) -> bool:
    return len(bare(name)) <= 253 and all(1 <= len(label) <= 63 for label in strings.split(bare(name), '.'))

# In a message, the length of each label comes before it, and 0 ends the name.
def labels(parts: list[bytes], n: int) -> bytes:
    decreases n
    if n <= 0: return ""
    return labels(parts, n - 1) + [len(parts[n - 1])] + parts[n - 1]

def name_bytes(name: bytes) -> bytes:
    parts = strings.split(bare(name), '.')
    return labels(parts, len(parts)) + [0]

type Question = Ask(message: bytes) | NoName

# id is a number that nobody can foresee, so that others cannot send an answer
# that passes for one of the server.
spec question(id: int, name: bytes, kind: Kind) -> Question:
    require 0 <= id < 65536
    if not is_name(name): return NoName
    return Ask([id // 256, id % 256] + [1, 0, 0, 1, 0, 0, 0, 0, 0, 0] + name_bytes(name) + [0, number_of(kind), 0, 1])

type Answer =
      Found(addresses: list[bytes])     # none if the host has none of this kind
    | Unknown                           # there is no such host
    | Cut                               # the answer is too long and must be asked for over TCP
    | Bad                               # not an answer to the question, or one that says nothing

def pair(s: bytes, at: int) -> int:
    return s[at] * 256 + s[at + 1]

# Where the name that begins at at ends, or -1. A length above 191 is the first
# of two bytes that say where in the message the rest of the name is.
def name_end(s: bytes, at: int) -> end: int:
    decreases len(s) - at
    check end == -1 or at < end <= len(s)
    if at < 0 or at >= len(s): return -1
    if s[at] <= 0: return at + 1
    if s[at] >= 192: return at + 2 if at + 2 <= len(s) else -1
    if s[at] >= 64: return -1
    return name_end(s, at + s[at] + 1)

# What count records from at on say: each is a name, a kind, a class, how long
# it holds, a size and as many bytes.
def records(s: bytes, at: int, count: int, kind: Kind) -> Answer:
    decreases count
    if count <= 0: return Found([])
    end = name_end(s, at)
    if end < 0 or end + 10 > len(s): return Bad
    next = end + 10 + pair(s, end + 8)
    if next > len(s): return Bad
    match records(s, next, count - 1, kind):
        case Found(more):
            if pair(s, end) == number_of(kind) and pair(s, end + 2) == 1 and next == end + 10 + size_of(kind):
                return Found([s[end + 10:next]] + more)
            return Found(more)
        case _: return Bad

# What a reply says to the question asked. It repeats the question.
spec answer(asked: bytes, reply: bytes, kind: Kind) -> Answer:
    require len(asked) >= 12
    if len(reply) < len(asked) or reply[:2] != asked[:2] or reply[2] < 128 or reply[4:6] != asked[4:6]: return Bad
    if reply[12:len(asked)] != asked[12:]: return Bad
    if reply[2] // 2 % 2 == 1: return Cut
    if reply[3] % 16 == 3: return Unknown
    if reply[3] % 16 != 0: return Bad
    return records(reply, len(asked), pair(reply, 6), kind)
