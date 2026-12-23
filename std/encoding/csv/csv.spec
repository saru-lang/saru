# Tables as text after RFC 4180: a line for each row, and a separator, most
# often ',', between the fields.
#
# A field in quotes may hold anything, with each quote in it written twice. It
# is kept as it is, line breaks included. Empty lines do not count as rows, and
# rows may differ in length.

def is_separator(c: int) -> bool:
    return 0 <= c < 256 and c != '"' and c != '\n' and c != '\r'

# The length of the line break at i, or 0.
def break_at(s: bytes, i: int) -> n: int:
    check 0 <= n <= 2 and (i < 0 or i + n <= len(s) or n == 0)
    if not (0 <= i < len(s)): return 0
    if s[i] == '\n': return 1
    return 2 if s[i] == '\r' and i + 1 < len(s) and s[i + 1] == '\n' else 0

# Where a field without quotes that goes on at i ends.
def plain_end(s: bytes, i: int, separator: int) -> e: int:
    decreases len(s) - i
    check e >= i and (i > len(s) or e <= len(s))
    if i >= len(s) or s[i] == separator or break_at(s, i) > 0: return i
    return plain_end(s, i + 1, separator)

# Where the quote is that ends a field which goes on at i, or -1.
def closing(s: bytes, i: int) -> e: int:
    decreases len(s) - i
    check e == -1 or i <= e < len(s)
    if i >= len(s): return -1
    if s[i] != '"': return closing(s, i + 1)
    return closing(s, i + 2) if i + 1 < len(s) and s[i + 1] == '"' else i

# With one quote for every two.
def undoubled(s: bytes) -> bytes:
    decreases len(s)
    if len(s) == 0: return ""
    if s[0] == '"': return ['"'] + undoubled(s[2:])
    return [s[0]] + undoubled(s[1:])

# Bad tells where the field starts that has a quote in the wrong place.
type Table = Rows(rows: list[list[bytes]]) | Bad(at: int)

# Reads on from i, where a field or a row starts. row has the fields before it.
def table(s: bytes, separator: int, i: int, rows: list[list[bytes]], row: list[bytes]) -> Table:
    decreases len(s) - i
    if row == [] and i >= len(s): return Rows(rows)
    if row == [] and break_at(s, i) > 0: return table(s, separator, i + break_at(s, i), rows, [])
    quoted = i < len(s) and s[i] == '"'
    e = closing(s, i + 1) if quoted else plain_end(s, i, separator)
    if e == -1 or not quoted and '"' in s[i:e]: return Bad(i)
    now = row + [undoubled(s[i + 1:e]) if quoted else s[i:e]]
    next = e + 1 if quoted else e
    if next >= len(s): return Rows(rows + [now])
    if s[next] == separator: return table(s, separator, next + 1, rows, now)
    if break_at(s, next) == 0: return Bad(i)
    return table(s, separator, next + break_at(s, next), rows + [now], [])

spec read(s: bytes, separator: int) -> Table:
    require is_separator(separator)
    return table(s, separator, 0, [], [])

def doubled(s: bytes) -> bytes:
    decreases len(s)
    if len(s) == 0: return ""
    return ("\"\"" if s[0] == '"' else [s[0]]) + doubled(s[1:])

def is_plain(field: bytes, separator: int) -> bool:
    return all(c != separator and c != '"' and c != '\n' and c != '\r' for c in field)

def field_text(field: bytes, separator: int) -> bytes:
    return field if is_plain(field, separator) else "\"" + doubled(field) + "\""

# The first n fields of a row.
def fields_text(row: list[bytes], separator: int, n: int) -> bytes:
    decreases n
    if n <= 0: return ""
    if n == 1: return field_text(row[0], separator)
    return fields_text(row, separator, n - 1) + [separator] + field_text(row[n - 1], separator)

# A row with one empty field has quotes, so that it is not an empty line.
def row_text(row: list[bytes], separator: int) -> bytes:
    return ("\"\"" if row == [""] else fields_text(row, separator, len(row))) + "\n"

def rows_text(rows: list[list[bytes]], separator: int, n: int) -> bytes:
    decreases n
    if n <= 0: return ""
    return rows_text(rows, separator, n - 1) + row_text(rows[n - 1], separator)

spec write(rows: list[list[bytes]], separator: int) -> bytes:
    require is_separator(separator)
    return rows_text(rows, separator, len(rows))

law comes_back(rows: list[list[bytes]], separator: int):
    require is_separator(separator) and all(len(row) > 0 for row in rows)
    check read(write(rows, separator), separator) == Rows(rows)
