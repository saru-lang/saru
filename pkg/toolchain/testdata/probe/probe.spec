# Asks for one thing after the other, as its arguments say, and prints what
# comes of each. A test runs it.

use std.app
use std.text

# id is the connection that was opened last.
type State(args: list[bytes], id: int, told: bool)

def start() -> State:
    return State([], 0, False)

def number(s: bytes) -> int:
    return text.number(s) if text.is_number(s) else 0

# What to ask for, and how many arguments say so.
type Order(ask: app.Ask, length: int)

def order_one(id: int, args: list[bytes]) -> Order:
    if args[0] == "input": return Order(app.Input, 1)
    if args[0] == "receive": return Order(app.Receive(id), 1)
    if args[0] == "close": return Order(app.Close(id), 1)
    if args[0] == "now": return Order(app.Now, 1)
    return Order(app.Warn(args[0]), 1)

def order_two(id: int, args: list[bytes]) -> Order:
    if args[0] == "read": return Order(app.Read(args[1]), 2)
    if args[0] == "remove": return Order(app.Remove(args[1]), 2)
    if args[0] == "directory": return Order(app.MakeDirectory(args[1]), 2)
    if args[0] == "list": return Order(app.List(args[1]), 2)
    if args[0] == "send": return Order(app.Send(id, args[1]), 2)
    if args[0] == "variable": return Order(app.Variable(args[1]), 2)
    if args[0] == "sleep": return Order(app.Sleep(number(args[1])), 2)
    if args[0] == "random": return Order(app.Random(number(args[1])), 2)
    if args[0] == "done": return Order(app.Done(number(args[1])), 2)
    return order_one(id, args)

def order(id: int, args: list[bytes]) -> Order:
    if len(args) == 0: return Order(app.Done(0), 0)
    if len(args) == 1: return order_one(id, args)
    if len(args) == 2: return order_two(id, args)
    if args[0] == "write": return Order(app.Write(args[1], args[2]), 3)
    if args[0] == "append": return Order(app.Append(args[1], args[2]), 3)
    if args[0] == "rename": return Order(app.Rename(args[1], args[2]), 3)
    if args[0] == "connect": return Order(app.Connect(args[1], number(args[2])), 3)
    if args[0] == "part" and len(args) > 3: return Order(app.ReadPart(args[1], number(args[2]), number(args[3])), 4)
    return order_two(id, args)

def joined(names: list[bytes], n: int) -> bytes:
    decreases n
    if n <= 0: return ""
    return joined(names, n - 1) + names[n - 1] + " "

def shown(e: app.Event) -> bytes:
    match e:
        case Begin(args): return "begin\n"
        case Fine: return "fine\n"
        case Got(data): return "got " + data + "\n"
        case Names(names): return "names " + joined(names, len(names)) + "\n"
        case Opened(id): return "opened\n"
        case Time(ms): return "time " + text.int_text(ms) + "\n"
        case Failed(error): return "failed " + text.int_text(error) + "\n"

def ask_next(args: list[bytes], id: int) -> app.Next[State]:
    now = order(id, args)
    return app.Next(State(args[now.length:], id, False), now.ask)

def step(s: State, e: app.Event) -> app.Next[State]:
    if s.told: return ask_next(s.args, s.id)
    match e:
        case Begin(args): return ask_next(args, s.id)
        case Opened(id): return app.Next(State(s.args, id, True), app.Print(shown(e)))
        case _: return app.Next(State(s.args, s.id, True), app.Print(shown(e)))

program probe = app.Program(start, step)
