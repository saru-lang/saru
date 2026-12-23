# Asks for one thing after the other, as its arguments say, and prints what
# comes of each. A test runs it.

use std.crypto.rand
use std.net
use std.os
use std.strconv
use std.time

# id is the connection that was opened last.
type State(args: list[bytes], id: int, told: bool)

def start() -> State:
    return State([], 0, False)

def number(s: bytes) -> int:
    return strconv.number(s) if strconv.is_number(s) else 0

# What to ask for, and how many arguments say so.
type Order(ask: os.Ask, length: int)

def order_one(id: int, args: list[bytes]) -> Order:
    if args[0] == "input": return Order(os.Input, 1)
    if args[0] == "receive": return Order(os.Net(net.Receive(id)), 1)
    if args[0] == "close": return Order(os.Net(net.Close(id)), 1)
    if args[0] == "now": return Order(os.Time(time.Now), 1)
    return Order(os.Warn(args[0]), 1)

def order_two(id: int, args: list[bytes]) -> Order:
    if args[0] == "read": return Order(os.Read(args[1]), 2)
    if args[0] == "remove": return Order(os.Remove(args[1]), 2)
    if args[0] == "directory": return Order(os.MakeDirectory(args[1]), 2)
    if args[0] == "list": return Order(os.List(args[1]), 2)
    if args[0] == "send": return Order(os.Net(net.Send(id, args[1])), 2)
    if args[0] == "variable": return Order(os.Variable(args[1]), 2)
    if args[0] == "sleep": return Order(os.Time(time.Sleep(number(args[1]))), 2)
    if args[0] == "random": return Order(os.Rand(rand.Read(number(args[1]))), 2)
    if args[0] == "done": return Order(os.Done(number(args[1])), 2)
    return order_one(id, args)

def order(id: int, args: list[bytes]) -> Order:
    if len(args) == 0: return Order(os.Done(0), 0)
    if len(args) == 1: return order_one(id, args)
    if len(args) == 2: return order_two(id, args)
    if args[0] == "write": return Order(os.Write(args[1], args[2]), 3)
    if args[0] == "append": return Order(os.Append(args[1], args[2]), 3)
    if args[0] == "rename": return Order(os.Rename(args[1], args[2]), 3)
    if args[0] == "connect": return Order(os.Net(net.Connect(args[1], number(args[2]))), 3)
    if args[0] == "part" and len(args) > 3: return Order(os.ReadPart(args[1], number(args[2]), number(args[3])), 4)
    return order_two(id, args)

def joined(names: list[bytes], n: int) -> bytes:
    decreases n
    if n <= 0: return ""
    return joined(names, n - 1) + names[n - 1] + " "

def shown(e: os.Event) -> bytes:
    match e:
        case Begin(args): return "begin\n"
        case Fine: return "fine\n"
        case Got(data): return "got " + data + "\n"
        case Names(names): return "names " + joined(names, len(names)) + "\n"
        case Opened(id): return "opened\n"
        case Clock(ms): return "time " + strconv.int_text(ms) + "\n"
        case Failed(error): return "failed " + strconv.int_text(error) + "\n"

def ask_next(args: list[bytes], id: int) -> os.Next[State]:
    now = order(id, args)
    return os.Next(State(args[now.length:], id, False), now.ask)

def step(s: State, e: os.Event) -> os.Next[State]:
    if s.told: return ask_next(s.args, s.id)
    match e:
        case Begin(args): return ask_next(args, s.id)
        case Opened(id): return os.Next(State(s.args, id, True), os.Print(shown(e)))
        case _: return os.Next(State(s.args, s.id, True), os.Print(shown(e)))

program probe = os.Program(start, step)
