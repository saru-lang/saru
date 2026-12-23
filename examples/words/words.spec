# Counts how often each word occurs. A word is a run of letters, and capital
# letters count as small ones. Words are listed in the order they first occur.

use std.text
use std.map

def lower(c: int) -> int:
    return c + 32 if 'A' <= c <= 'Z' else c

def is_letter(c: int) -> bool:
    return 'a' <= c <= 'z'

type State(counts: list[Entry], word: bytes)

def finish(s: State) -> list[Entry]:
    if s.word == "": return s.counts
    return map_put(s.counts, s.word, map_get(s.counts, s.word, 0) + 1)

def read(text: bytes, n: int) -> State:
    decreases n
    if n <= 0: return State([], "")
    before = read(text, n - 1)
    c = lower(text[n - 1])
    if is_letter(c): return State(before.counts, before.word + [c])
    return State(finish(before), "")

def list_counts(counts: list[Entry], n: int) -> bytes:
    decreases n
    if n <= 0: return ""
    return list_counts(counts, n - 1) + counts[n - 1].key + " " + int_text(counts[n - 1].value) + "\n"

spec words(text: bytes) -> bytes:
    counts = finish(read(text, len(text)))
    return list_counts(counts, len(counts))
