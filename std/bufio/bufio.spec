# Whole lines from input that comes in pieces. A program keeps what is left and
# puts the next piece after it.

use std.strings

type Lines(lines: list[bytes], rest: bytes)

# A line without the carriage return that some systems write at its end.
def bare(line: bytes) -> bytes:
    return line[:len(line) - 1] if len(line) > 0 and line[len(line) - 1] == '\r' else line

# The lines that a line feed ends, and what comes after the last of them.
spec scan_lines(s: bytes) -> Lines:
    parts = strings.split(s, '\n')
    return Lines([bare(p) for p in parts[:len(parts) - 1]], parts[len(parts) - 1])

# The same at the end of the input, where the last line needs no line feed.
spec last_lines(s: bytes) -> list[bytes]:
    r = scan_lines(s)
    return r.lines if r.rest == "" else r.lines + [bare(r.rest)]
