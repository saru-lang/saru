# Rows of cells as text with straight columns.

use std.fmt
use std.unicode.utf8

# The most characters that a cell of column k has in the first n rows.
def widest(rows: list[list[bytes]], k: int, n: int) -> w: int:
    decreases n
    check w >= 0
    if n <= 0: return 0
    before = widest(rows, k, n - 1)
    here = utf8.count(rows[n - 1][k]) if 0 <= k < len(rows[n - 1]) else 0
    return here if here > before else before

# The first n cells of a row. All but the last of the row end where the next
# column begins.
def line_first(rows: list[list[bytes]], row: list[bytes], gap: int, n: int) -> bytes:
    decreases n
    if n <= 0: return ""
    cell = row[n - 1]
    room = 0 if n == len(row) else widest(rows, n - 1, len(rows)) + gap - utf8.count(cell)
    return line_first(rows, row, gap, n - 1) + cell + [' ' for i in range(room)]

def text_first(rows: list[list[bytes]], gap: int, n: int) -> bytes:
    decreases n
    if n <= 0: return ""
    return text_first(rows, gap, n - 1) + line_first(rows, rows[n - 1], gap, len(rows[n - 1])) + "\n"

# Each row on a line, with at least gap spaces between two columns.
spec write(rows: list[list[bytes]], gap: int) -> bytes:
    require 0 <= gap <= 1000
    return text_first(rows, gap, len(rows))
