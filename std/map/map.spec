# A table from byte strings to integers, seen as the list of its entries in the
# order their keys were first put. No key appears twice.

type Entry(key: bytes, value: int)

# Where key is among the first n entries, or -1.
def map_find(m: list[Entry], key: bytes, n: int) -> at: int:
    decreases n
    check at == -1 or 0 <= at < n and m[at].key == key
    if n <= 0: return -1
    if m[n - 1].key == key: return n - 1
    return map_find(m, key, n - 1)

def map_get(m: list[Entry], key: bytes, missing: int) -> int:
    at = map_find(m, key, len(m))
    return missing if at == -1 else m[at].value

def map_put(m: list[Entry], key: bytes, value: int) -> list[Entry]:
    at = map_find(m, key, len(m))
    return m + [Entry(key, value)] if at == -1 else set(m, at, Entry(key, value))
