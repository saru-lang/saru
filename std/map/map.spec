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
