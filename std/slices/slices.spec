# Lists of any type: finding, changing and sorting. Two lists are compared with
# ==, and a list is copied with clone().
#
# To sort by something else than the values themselves, such as people by age
# and then by name, make a list of keys and ask for their order:
# [people[i] for i in slices.order(keys)].

use std.cmp

# Where x is first, or -1.
def index_from[T](xs: list[T], x: T, i: int) -> at: int:
    decreases len(xs) - i
    check at == -1 or i <= at < len(xs) and xs[at] == x
    if i < 0 or i >= len(xs): return -1
    return i if xs[i] == x else index_from(xs, x, i + 1)

spec index[T](xs: list[T], x: T) -> int:
    return index_from(xs, x, 0)

law index_finds[T](xs: list[T], x: T) for index:
    check (index(xs, x) >= 0) == (x in xs)

spec contains[T](xs: list[T], x: T) -> bool:
    return x in xs

spec reverse[T](xs: list[T]) -> list[T]:
    return [xs[len(xs) - 1 - i] for i in range(len(xs))]

# x stands at place at afterwards.
spec insert[T](xs: list[T], at: int, x: T) -> list[T]:
    require 0 <= at <= len(xs)
    return xs[:at] + [x] + xs[at:]

# What stands from one place to before another goes.
spec delete[T](xs: list[T], from: int, to: int) -> list[T]:
    require 0 <= from <= to <= len(xs)
    return xs[:from] + xs[to:]

# Of values that repeat each other directly, one stays.
def compact_first[T](xs: list[T], n: int) -> list[T]:
    decreases n
    if n <= 0: return []
    if n > 1 and xs[n - 1] == xs[n - 2]: return compact_first(xs, n - 1)
    return compact_first(xs, n - 1) + [xs[n - 1]]

spec compact[T](xs: list[T]) -> list[T]:
    return compact_first(xs, len(xs))

def repeat_first[T](xs: list[T], n: int) -> r: list[T]:
    decreases n
    check n < 0 or len(r) == n * len(xs)
    if n <= 0: return []
    return repeat_first(xs, n - 1) + xs

spec repeat[T](xs: list[T], n: int) -> list[T]:
    require 0 <= n and n * len(xs) <= 0x1000000000000
    return repeat_first(xs, n)

def concat_first[T](parts: list[list[T]], n: int) -> list[T]:
    decreases n
    if n <= 0: return []
    return concat_first(parts, n - 1) + parts[n - 1]

spec concat[T](parts: list[list[T]]) -> list[T]:
    return concat_first(parts, len(parts))

# Pieces of n elements each. The last may be shorter.
def chunks_from[T](xs: list[T], n: int, i: int) -> list[list[T]]:
    decreases len(xs) - i
    if n <= 0 or i < 0 or i >= len(xs): return []
    return [xs[i:i + n]] + chunks_from(xs, n, i + n)

spec chunk[T](xs: list[T], n: int) -> list[list[T]]:
    require 0 < n <= 0x1000000000000
    return chunks_from(xs, n, 0)

# Whether a comes before b, by the first element in which they differ. A list
# comes before any longer one that starts with it.
def before_from[T: cmp.Ordered](a: list[T], b: list[T], i: int) -> bool:
    decreases len(a) - i
    if i < 0 or i >= len(b): return False
    if i >= len(a) or a[i].before(b[i]): return True
    return a[i] == b[i] and before_from(a, b, i + 1)

spec is_before[T: cmp.Ordered](a: list[T], b: list[T]) -> bool:
    return before_from(a, b, 0)

def min_first[T: cmp.Ordered](xs: list[T], n: int) -> T:
    decreases n
    if n <= 1: return xs[0]
    return cmp.min(min_first(xs, n - 1), xs[n - 1])

spec min[T: cmp.Ordered](xs: list[T]) -> T:
    require len(xs) > 0
    return min_first(xs, len(xs))

law min_is_least[T: cmp.Ordered](xs: list[T]) for min:
    require len(xs) > 0
    check min(xs) in xs and all(not x.before(min(xs)) for x in xs)

def max_first[T: cmp.Ordered](xs: list[T], n: int) -> T:
    decreases n
    if n <= 1: return xs[0]
    return cmp.max(max_first(xs, n - 1), xs[n - 1])

spec max[T: cmp.Ordered](xs: list[T]) -> T:
    require len(xs) > 0
    return max_first(xs, len(xs))

law max_is_largest[T: cmp.Ordered](xs: list[T]) for max:
    require len(xs) > 0
    check max(xs) in xs and all(not max(xs).before(x) for x in xs)

# Where x goes among the first n numbers in done, which stand for keys in
# order: after all that are not larger, so that equal keys keep their order.
def place[T: cmp.Ordered](keys: list[T], done: list[int], x: T, n: int) -> k: int:
    decreases n
    check k >= 0 and (n < 0 or k <= n)
    if n <= 0: return 0
    return place(keys, done, x, n - 1) if x.before(keys[done[n - 1]]) else n

def order_first[T: cmp.Ordered](keys: list[T], n: int) -> o: list[int]:
    decreases n
    check n < 0 or len(o) == n
    if n <= 0: return []
    done = order_first(keys, n - 1)
    k = place(keys, done, keys[n - 1], len(done))
    return done[:k] + [n - 1] + done[k:]

# The numbers of the keys, that of the smallest key first.
spec order[T: cmp.Ordered](keys: list[T]) -> o: list[int]:
    check len(o) == len(keys)
    return order_first(keys, len(keys))

spec sort[T: cmp.Ordered](xs: list[T]) -> list[T]:
    return [xs[i] for i in order(xs)]

spec is_sorted[T: cmp.Ordered](xs: list[T]) -> bool:
    return all(not xs[i].before(xs[i - 1]) for i in range(1, len(xs)))

# There are as many as keys, so each is there once.
law order_has_each[T: cmp.Ordered](keys: list[T], i: int):
    require 0 <= i < len(keys)
    check i in order(keys)

# What is equal keeps its order.
law order_goes_up[T: cmp.Ordered](keys: list[T], i: int):
    require 0 < i < len(keys)
    a = order(keys)[i - 1]
    b = order(keys)[i]
    check keys[a].before(keys[b]) or keys[a] == keys[b] and a < b

law sort_is_sorted[T: cmp.Ordered](xs: list[T]):
    check is_sorted(sort(xs))

# Where x is in a sorted list, or where it has to go: how many are before it.
spec search[T: cmp.Ordered](xs: list[T], x: T) -> at: int:
    require is_sorted(xs)
    check 0 <= at <= len(xs) and all(y.before(x) for y in xs[:at]) and all(not y.before(x) for y in xs[at:])
