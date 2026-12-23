# Prints what an address of the web gives.
#
#   fetch https://example.com/a?b=1

use std.net
use std.net.http
use std.net.url
use std.os
use std.strconv

type State = Fresh
    | Opening(call: bytes)              # call is what to send
    | Sending(id: int)
    | Waiting(id: int, got: bytes)      # got is what came so far
    | Ending(code: int)

def start() -> State:
    return Fresh

def stop(why: bytes) -> os.Next[State]:
    return os.Next(Ending(1), os.Warn(why))

def call(u: url.Url) -> http.Call:
    host = u.host + (":" + strconv.int_text(u.port) if u.port >= 0 else "")
    target = u.path + ("?" + u.query if u.query != "" else "")
    return http.Call("GET", host, target, [http.Header("User-Agent", "attest")], "")

def port(u: url.Url, usual: int) -> int:
    return u.port if u.port >= 0 else usual

def begin(address: bytes) -> os.Next[State]:
    match url.parse(address):
        case Good(u):
            if u.scheme == "https": return os.Next(Opening(http.write_call(call(u))), os.Net(net.Secure(u.host, port(u, 443))))
            if u.scheme == "http": return os.Next(Opening(http.write_call(call(u))), os.Net(net.Connect(u.host, port(u, 80))))
            return stop("the address does not begin with http\n")
        case Bad: return stop("this is no address of the web\n")

# Only a whole reply is shown. When the connection was cut, the reply must say how
# long it is.
def finish(got: bytes, ended: bool) -> os.Next[State]:
    match http.read_reply("GET", got, ended):
        case Whole(r):
            if 200 <= r.status < 300: return os.Next(Ending(0), os.Print(r.body))
            return stop("the answer is " + strconv.int_text(r.status) + "\n")
        case Partial: return stop("the answer is not whole\n")
        case Broken: return stop("the answer is not whole\n")

def step(s: State, e: os.Event) -> os.Next[State]:
    match s:
        case Fresh:
            match e:
                case Begin(args): return begin(args[0]) if len(args) == 1 else stop("usage: fetch ADDRESS\n")
                case _: return stop("the program did not begin\n")
        case Opening(call):
            match e:
                case Opened(id): return os.Next(Sending(id), os.Net(net.Send(id, call)))
                case Failed(error):
                    if error == net.UNKNOWN_HOST: return stop("nobody knows this host\n")
                    if error == net.UNTRUSTED: return stop("this host cannot show that it is the right one\n")
                    return stop("cannot connect\n")
                case _: return stop("cannot connect\n")
        case Sending(id):
            return os.Next(Waiting(id, ""), os.Net(net.Receive(id))) if e is Fine else stop("cannot send\n")
        case Waiting(id, got):
            match e:
                case Got(data): return finish(got, True) if data == "" else os.Next(Waiting(id, got + data), os.Net(net.Receive(id)))
                case _: return finish(got, False)
        case Ending(code): return os.Next(s, os.Done(code))

program fetch = os.Program(start, step)
