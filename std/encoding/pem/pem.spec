# Text that carries bytes, after RFC 7468, as files with keys and certificates
# do. Each block has a line that begins it, lines of base64 and a line that
# ends it. What stands between blocks says nothing.

use std.encoding.base64
use std.strings

# A line may end with a carriage return or spaces.
def bare(line: bytes) -> bytes:
    decreases len(line)
    if len(line) == 0: return line
    last = line[len(line) - 1]
    return bare(line[:len(line) - 1]) if last == ' ' or last == '\r' or last == '\t' else line

def begins(label: bytes) -> bytes: return "-----BEGIN " + label + "-----"
def ends(label: bytes) -> bytes: return "-----END " + label + "-----"

# The first line from i on that is line, or the number of lines.
def next_line(lines: list[bytes], line: bytes, i: int) -> at: int:
    decreases len(lines) - i
    check i > len(lines) or i <= at <= len(lines)
    if i >= len(lines): return len(lines)
    return i if bare(lines[i]) == line else next_line(lines, line, i + 1)

def joined(lines: list[bytes], from_line: int, to: int) -> bytes:
    decreases to - from_line
    if from_line >= to: return ""
    return joined(lines, from_line, to - 1) + bare(lines[to - 1])

# The blocks from line i on. One that is no base64 is left out, and so is one without an end.
def blocks(lines: list[bytes], label: bytes, i: int) -> list[bytes]:
    decreases len(lines) - i
    first = next_line(lines, begins(label), i)
    last = next_line(lines, ends(label), first + 1)
    if i < 0 or last >= len(lines): return []
    match base64.decode(joined(lines, first + 1, last), base64.Standard):
        case Good(data): return [data] + blocks(lines, label, last + 1)
        case _: return blocks(lines, label, last + 1)

# What the blocks with a label such as "CERTIFICATE" carry.
spec read(s: bytes, label: bytes) -> list[bytes]:
    return blocks(strings.split(s, '\n'), label, 0)
