# A ledger read from text, one entry a line:
#   ID,BALANCE        opens an account
#   FROM,TO,AMOUNT    moves money
# An entry that breaks a rule changes nothing.

use std.text

const LIMIT = 1000000000000000000   # the most one account may hold

type Account(id: int, balance: int)

# Where the account named id is among the first n, or -1.
def position(book: list[Account], id: int, n: int) -> int:
    decreases n
    if n <= 0: return -1
    if book[n - 1].id == id: return n - 1
    return position(book, id, n - 1)

def find(book: list[Account], id: int) -> int:
    return position(book, id, len(book))

def open(book: list[Account], id: int, balance: int) -> list[Account]:
    if find(book, id) >= 0: return book
    return book + [Account(id, balance)]

def allowed(book: list[Account], source: int, target: int, amount: int) -> bool:
    s = find(book, source)
    t = find(book, target)
    return s >= 0 and t >= 0 and s != t
        and 0 < amount <= book[s].balance
        and book[t].balance + amount <= LIMIT

def transfer(book: list[Account], source: int, target: int, amount: int) -> list[Account]:
    if not allowed(book, source, target, amount): return book
    s = find(book, source)
    t = find(book, target)
    paid = set(book, s, Account(source, book[s].balance - amount))
    return set(paid, t, Account(target, book[t].balance + amount))

def total(book: list[Account], n: int) -> int:
    decreases n
    if n <= 0: return 0
    return total(book, n - 1) + book[n - 1].balance

def sound(book: list[Account]) -> bool:
    return all(0 <= a.balance <= LIMIT for a in book)

# A transfer neither creates nor destroys money.
law transfer_keeps_total(book: list[Account], source: int, target: int, amount: int):
    check total(transfer(book, source, target, amount), len(book)) == total(book, len(book))

# No transfer overdraws an account.
law transfer_never_overdraws(book: list[Account], source: int, target: int, amount: int):
    require sound(book)
    check sound(transfer(book, source, target, amount))

def entry(book: list[Account], line: bytes) -> list[Account]:
    parts = text.split(line, ',')
    if not all(text.is_number(p) for p in parts): return book
    if len(parts) == 2: return open(book, text.number(parts[0]), text.number(parts[1]))
    if len(parts) == 3: return transfer(book, text.number(parts[0]), text.number(parts[1]), text.number(parts[2]))
    return book

def replay(lines: list[bytes], n: int) -> list[Account]:
    decreases n
    if n <= 0: return []
    return entry(replay(lines, n - 1), lines[n - 1])

def report(book: list[Account], n: int) -> bytes:
    decreases n
    if n <= 0: return ""
    a = book[n - 1]
    return report(book, n - 1) + text.int_text(a.id) + "," + text.int_text(a.balance) + "\n"

spec ledger(input: bytes) -> bytes:
    lines = text.split(input, '\n')
    book = replay(lines, len(lines))
    return report(book, len(book))
