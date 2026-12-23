# Sorting. What is equal keeps its order.
#
# To sort anything else, such as records by their price, make the list of keys
# and ask for their order: [items[i] for i in sort.order(prices)].

# Text comes in the order of its bytes, and before any longer text that starts
# with it.
def before(a: bytes, b: bytes) -> bool:
    decreases len(a)
    if len(b) == 0: return False
    if len(a) == 0: return True
    return a[0] < b[0] or a[0] == b[0] and before(a[1:], b[1:])

# How many of the first n numbers come before a new x, if all are in order.
def place(xs: list[int], x: int, n: int) -> k: int:
    decreases n
    check k >= 0 and (n < 0 or k <= n)
    if n <= 0: return 0
    return place(xs, x, n - 1) if xs[n - 1] > x else n

def ints_first(xs: list[int], n: int) -> list[int]:
    decreases n
    if n <= 0: return []
    done = ints_first(xs, n - 1)
    k = place(done, xs[n - 1], len(done))
    return done[:k] + [xs[n - 1]] + done[k:]

spec ints(xs: list[int]) -> list[int]:
    return ints_first(xs, len(xs))

def text_place(xs: list[bytes], x: bytes, n: int) -> k: int:
    decreases n
    check k >= 0 and (n < 0 or k <= n)
    if n <= 0: return 0
    return text_place(xs, x, n - 1) if before(x, xs[n - 1]) else n

def texts_first(xs: list[bytes], n: int) -> list[bytes]:
    decreases n
    if n <= 0: return []
    done = texts_first(xs, n - 1)
    k = text_place(done, xs[n - 1], len(done))
    return done[:k] + [xs[n - 1]] + done[k:]

spec texts(xs: list[bytes]) -> list[bytes]:
    return texts_first(xs, len(xs))

# The numbers of the keys, that of the smallest key first.
def order_place(keys: list[int], done: list[int], x: int, n: int) -> k: int:
    decreases n
    check k >= 0 and (n < 0 or k <= n)
    if n <= 0: return 0
    return order_place(keys, done, x, n - 1) if keys[done[n - 1]] > x else n

def order_first(keys: list[int], n: int) -> list[int]:
    decreases n
    if n <= 0: return []
    done = order_first(keys, n - 1)
    k = order_place(keys, done, keys[n - 1], len(done))
    return done[:k] + [n - 1] + done[k:]

spec order(keys: list[int]) -> list[int]:
    return order_first(keys, len(keys))

def text_order_place(keys: list[bytes], done: list[int], x: bytes, n: int) -> k: int:
    decreases n
    check k >= 0 and (n < 0 or k <= n)
    if n <= 0: return 0
    return text_order_place(keys, done, x, n - 1) if before(x, keys[done[n - 1]]) else n

def text_order_first(keys: list[bytes], n: int) -> list[int]:
    decreases n
    if n <= 0: return []
    done = text_order_first(keys, n - 1)
    k = text_order_place(keys, done, keys[n - 1], len(done))
    return done[:k] + [n - 1] + done[k:]

spec text_order(keys: list[bytes]) -> list[int]:
    return text_order_first(keys, len(keys))

# Where x is among numbers in order, or where it would have to go: the first
# place whose number is not smaller.
def smaller(xs: list[int], x: int, n: int) -> int:
    decreases n
    if n <= 0: return 0
    return smaller(xs, x, n - 1) + (1 if xs[n - 1] < x else 0)

def rises(xs: list[int]) -> bool:
    return all(xs[i - 1] <= xs[i] for i in range(1, len(xs)))

spec search(xs: list[int], x: int) -> int:
    require rises(xs)
    return smaller(xs, x, len(xs))

def count(xs: list[int], x: int, n: int) -> int:
    decreases n
    if n <= 0: return 0
    return count(xs, x, n - 1) + (1 if xs[n - 1] == x else 0)

law ints_are_sorted(xs: list[int], x: int):
    check rises(ints(xs)) and len(ints(xs)) == len(xs)
    check count(ints(xs), x, len(xs)) == count(xs, x, len(xs))

law order_is_sorted(keys: list[int]):
    check ints(keys) == [keys[i] for i in order(keys)]

law texts_are_sorted(xs: list[bytes]):
    check all(not before(texts(xs)[i], texts(xs)[i - 1]) for i in range(1, len(xs)))
    check texts(xs) == [xs[i] for i in text_order(xs)]
