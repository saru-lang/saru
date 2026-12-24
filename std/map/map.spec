# A table from keys to values, seen as the list of its entries in the order
# their keys were first put. No key appears twice.

type Entry[K, V](key: K, value: V)
type Table[K, V] = list[Entry[K, V]]

# Where key is among the first n entries, or -1.
def find[K, V](m: Table[K, V], key: K, n: int) -> at: int:
    decreases n
    check at == -1 or 0 <= at < n and m[at].key == key
    if n <= 0: return -1
    if m[n - 1].key == key: return n - 1
    return find(m, key, n - 1)

def get[K, V](m: Table[K, V], key: K, missing: V) -> V:
    at = find(m, key, len(m))
    return missing if at == -1 else m[at].value

def put[K, V](m: Table[K, V], key: K, value: V) -> Table[K, V]:
    at = find(m, key, len(m))
    return m + [Entry(key, value)] if at == -1 else set(m, at, Entry(key, value))

def has[K, V](m: Table[K, V], key: K) -> bool:
    return find(m, key, len(m)) != -1

# Whether no key appears twice, as is true of every map.Map.
def unique[K, V](m: Table[K, V]) -> bool:
    return all(find(m, m[i].key, i) == -1 for i in range(len(m)))

# Without key. The last entry takes its place, so nothing else moves.
def remove[K, V](m: Table[K, V], key: K) -> Table[K, V]:
    at = find(m, key, len(m))
    last = len(m) - 1
    if at == -1: return m
    return m[:last] if at == last else set(m, at, m[last])[:last]

# Whether two tables give the same value for every key.
def same[K, V](a: Table[K, V], b: Table[K, V]) -> bool:
    return len(a) == len(b) and all(has(b, e.key) and b[find(b, e.key, len(b))].value == e.value for e in a)

law remove_removes[K, V](m: Table[K, V], key: K, other: K):
    require unique(m)
    check unique(remove(m, key)) and not has(remove(m, key), key)
    check other == key or has(remove(m, key), other) == has(m, other)

law remove_keeps[K, V](m: Table[K, V], key: K, other: K, missing: V):
    require unique(m) and other != key
    check get(remove(m, key), other, missing) == get(m, other, missing)
