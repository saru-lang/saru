# Programs that use files, the network and the clock. A program is a function
# of its state and of what happened last:
#
#   program copy = os.Program(start, step)
#
# start() is the first state, and step(state, event) the next state and what to
# do. The first event is Begin. After that, each event tells how the last thing
# that the program asked for turned out. A law can speak of copy_after(events),
# the state after any events.

use std.crypto.rand
use std.net
use std.time

type Event = Begin(args: list[bytes])   # the arguments after the program's name
    | Fine                              # it is done, and there is nothing to tell
    | Got(data: bytes)
    | Names(names: list[bytes])
    | Opened(id: int)
    | Clock(ms: int)                    # milliseconds since 1970
    | Failed(error: int)

type Ask =
    # The whole file.
      Read(path: bytes)
    # Up to most bytes of the file from start on, and "" at its end.
    | ReadPart(path: bytes, start: int, most: int)
    # Makes the file or replaces all of it. Whatever goes wrong, the file has
    # either all of data or what it had before.
    | Write(path: bytes, data: bytes)
    # Adds data to the end of the file, which is made if there is none.
    | Append(path: bytes, data: bytes)
    # Removes a file or an empty directory.
    | Remove(path: bytes)
    | Rename(path: bytes, to: bytes)
    | MakeDirectory(path: bytes)
    # The names in a directory, in no certain order. Those of directories end
    # with "/".
    | List(path: bytes)
    # The next part of the standard input, and "" at its end.
    | Input
    | Print(data: bytes)
    | Warn(data: bytes)                 # prints to the standard error
    # What a variable of the environment has.
    | Variable(name: bytes)
    | Net(ask: net.Ask)
    | Time(ask: time.Ask)
    # Got tells the bytes.
    | Rand(ask: rand.Ask)
    # Ends the program. The code is 0 to 255, and 0 when all went well.
    | Done(code: int)

type Next[S](state: S, ask: Ask)

const MISSING = 2           # there is no such file or variable
const DENIED = 13
const EXISTS = 17
const NOT_DIRECTORY = 20
const DIRECTORY = 21
const INVALID = 22          # such as a path with a zero in it
const FULL = 28
const NOT_EMPTY = 66

# What the system can tell. A program need not get anything else right.
def possible(e: Event) -> bool:
    match e:
        case Begin(args): return True
        case Fine: return True
        case Got(data): return True
        case Names(names): return True
        case Opened(id): return 0 <= id < 1073741824
        case Clock(ms): return 0 <= ms < time.END
        case Failed(error): return 0 < error < 4096
