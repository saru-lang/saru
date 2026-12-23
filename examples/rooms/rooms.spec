# Room bookings read from text, one request a line:
#   ROOM,START,END    asks for ROOM from START up to END
# A request is accepted when START < END and it overlaps no booking accepted
# before it for the same room; bookings that only touch (one ends where the
# other starts) do not overlap. Any other line is ignored.
# The output has one line ROOM,START,END for each accepted booking, in the
# order accepted.

use std.strconv
use std.strings

type Booking(room: int, start: int, end: int)

# Two bookings clash when they are for one room and share some time.
def clash(a: Booking, b: Booking) -> bool:
    return a.room == b.room and a.start < b.end and b.start < a.end

def conflicts(book: list[Booking], b: Booking) -> bool:
    return any(clash(x, b) for x in book)

def accept(book: list[Booking], b: Booking) -> list[Booking]:
    if b.start < b.end and not conflicts(book, b): return book + [b]
    return book

def entry(book: list[Booking], line: bytes) -> list[Booking]:
    parts = strings.split(line, ',')
    if len(parts) != 3: return book
    if not all(strconv.is_number(p) for p in parts): return book
    return accept(book, Booking(strconv.number(parts[0]), strconv.number(parts[1]), strconv.number(parts[2])))

def replay(lines: list[bytes], n: int) -> list[Booking]:
    decreases n
    if n <= 0: return []
    return entry(replay(lines, n - 1), lines[n - 1])

def report(book: list[Booking], n: int) -> bytes:
    decreases n
    if n <= 0: return ""
    b = book[n - 1]
    return report(book, n - 1) + strconv.int_text(b.room) + "," + strconv.int_text(b.start) + "," + strconv.int_text(b.end) + "\n"

def bookings(input: bytes) -> list[Booking]:
    lines = strings.split(input, '\n')
    return replay(lines, len(lines))

# No two different bookings of a list share a room and some time.
def disjoint(book: list[Booking]) -> bool:
    return all(all(i == j or not clash(book[i], book[j]) for j in range(len(book))) for i in range(len(book)))

# Whatever the input, no two accepted bookings of one room overlap.
law accepted_never_overlap(input: bytes):
    check disjoint(bookings(input))

spec rooms(input: bytes) -> bytes:
    book = bookings(input)
    return report(book, len(book))
