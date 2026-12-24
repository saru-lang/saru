# The options of a program, as in: grep -count=3 --quiet -name x file

use std.strings
use std.text.tabwriter

# A switch needs no value: "-quiet" means "-quiet=true".
type Flag(name: bytes, value: bytes, switch: bool, about: bytes)

# The values are in the order of the flags, and those that were not given are as
# they were declared. rest is what follows the options.
type Parsed = Good(values: list[bytes], rest: list[bytes]) | Unknown(name: bytes) | NoValue(name: bytes)

def place(flags: list[Flag], name: bytes, i: int) -> at: int:
    decreases len(flags) - i
    check at == -1 or i <= at < len(flags) and flags[at].name == name
    if i < 0 or i >= len(flags): return -1
    return i if flags[i].name == name else place(flags, name, i + 1)

# Without the one or two "-" ahead of it.
def bare(arg: bytes) -> bytes:
    return arg[2:] if len(arg) > 1 and arg[1] == '-' else arg[1:]

# Options end at "--", at "-" and at the first argument that has no "-" ahead.
# Of an option that is there twice the last one counts.
def parsed(flags: list[Flag], values: list[bytes], args: list[bytes], i: int) -> Parsed:
    decreases len(args) - i
    if i < 0 or i >= len(args) or len(args[i]) < 2 or args[i][0] != '-': return Good(values, args[i:])
    if args[i] == "--": return Good(values, args[i + 1:])
    part = strings.cut(bare(args[i]), "=")
    at = place(flags, part.before, 0)
    if at == -1: return Unknown(part.before)
    if part.found: return parsed(flags, set(values, at, part.after), args, i + 1)
    if flags[at].switch: return parsed(flags, set(values, at, "true"), args, i + 1)
    if i + 1 >= len(args): return NoValue(part.before)
    return parsed(flags, set(values, at, args[i + 1]), args, i + 2)

spec parse(flags: list[Flag], args: list[bytes]) -> Parsed:
    return parsed(flags, [f.value for f in flags], args, 0)

def line(f: Flag) -> list[bytes]:
    return ["  -" + f.name + ("" if f.switch else " VALUE"), f.about + ("" if f.value == "" or f.switch else " (" + f.value + ")")]

# What to print for somebody who asks for help.
spec usage(flags: list[Flag]) -> bytes:
    return tabwriter.write([line(f) for f in flags], 2)
