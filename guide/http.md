# Servers, web applications and clients

## Connections

A server starts a coroutine for each connection, and the coroutine is plain code that reads, writes and waits:

```python main.sa
use std::errors
use std::net
use std::time

fn main(args: List[bytes]) -> Result[Void, errors.Problem]:
    listener = try net.listen("127.0.0.1:8080")
    for connection in listener:
        spawn talk(connection)
    return Ok

fn talk(move given: net.Connection):
    mut connection = given
    connection.setTimeout(time.minute)
    for data in connection:
        sent = connection.write(data)
        if sent is Err:
            return
```

- An address to listen at always has a host and a port. `127.0.0.1:8080` and `localhost:8080` are for this computer only, `0.0.0.0:8080` and `[::]:8080` for every network that it has, and `:8080` fails with `NoHost`. With port 0 the system picks one.
- A connection is closed when its owner gives it up. The loop over a listener ends when another coroutine calls `listener.stop()`.
- A coroutine without a name that runs out of memory ends alone, so one client cannot stop the server.
- `net.connect` takes the same addresses, also with a name for the host, and `:8080` is this computer.
- `net.connectTls(address, protocols)` opens a connection with TLS 1.3, or with 1.2 where the server has nothing newer. `net.connectTlsWith` and `setTls` of an `http.Client` take a `net.ClientTls`, where `oldest = tls.Tls13` asks for 1.3 alone and `trusted = None` stands for the certificates of the system. A `ticket` of an earlier connection to the host is as secret as a key.

## Handlers

For HTTP, a type `implements http.Handler`:

```python main.sa
use std::errors
use std::net
use std::net::http

type Hello(greeting: string) implements http.Handler:
    fn isRight(self, request: http.Request, response: http.Response) -> bool:
        return response.status == (200 if request.method == "GET" else 405)

    fn serve(self, request: http.Request, client: net.Address) -> http.Response:
        if request.method != "GET":
            return http.Response(405, http.Plain, [], "only GET")
        return http.Response(200, http.Plain, [], f"{self.greeting} {request.target}")

fn main(args: List[bytes]) -> Result[Void, errors.Problem]:
    return http.serveAt("127.0.0.1:8080", Hello("hello"))
```

- `isRight` says which responses are right for a request, and `serve` is proved to give one.
- Many coroutines call `serve` at once and only read the handler. What changes is a `Shared[Atomic[T]]` in a field if it is replaced as a whole, or else belongs to one coroutine that the handler asks through a `Sender` in a field (`saru doc guide coroutines`). A type with a `Sender` in a field is declared next to its `impl`, because `spec.sa` says nothing of channels.
- `isSafe` must hold for a response, which the literal cases prove by themselves: names and values of headers are plain text, and the headers that say where a message ends are not among them.
- `request.method`, `request.target` with the query, and `request.path()` without it are strings of visible ASCII signs. What comes as `request.body`, `request.header(name)`, `request.cookie(name)`, `request.field(name)` of a form or the query, and `request.login()` is `bytes`, and `string.from` says whether it is text.
- `request.hasLogin(login)` compares a password without telling by its time how much was right. `cookie.newCookie(name, value).encode(now)` of `std::net::http::cookie` is the value of a header `Set-Cookie`, which scripts and other sites cannot use.
- `http.redirect("/notes", 303)` sends the browser on. It requires a place without blanks and line breaks, so text from a request goes through `url.encode` first.
- `http.serve` takes a listener that can be stopped, and `http.serveWith` also limits of time.
- For HTTPS and HTTP/2, `tls.parseIdentity` makes an identity from the bytes of the file with the certificates and of that with their key, and `http.serveTlsAt(address, tls.newConfig([identity], []), handler)` serves with it. `http.serveTls` takes a listener and an `Atomic[http.ServerTls]`, so that new certificates count without a restart.

## Web applications

`std::net::http::routes` chooses a handler by method and path, and `stream.serveAt` serves the table:

```python main.sa
use std::encoding::html
use std::errors
use std::log
use std::net
use std::net::http
use std::net::http::files
use std::net::http::routes
use std::net::http::stream

type Greeting(polite: bool) implements http.Handler:
    fn isRight(self, request: http.Request, response: http.Response) -> bool:
        return response.status in [200, 404]

    fn serve(self, request: http.Request, client: net.Address) -> http.Response:
        part = request.part("name")
        if part is None:
            return http.Response(404, http.Plain, [], "")
        name = html.escapeBytes(part.value)
        return http.Response(200, http.Html, [], f"<p>{"Dear" if self.polite else "Hi"} {name}")

type Logged(to: stream.Handler) implements stream.Handler:
    fn serve(
        self, request: http.Request, client: net.Address, mut talk: stream.Talk
    ) -> Result[Void, errors.Problem]:
        decreases size(self)
        served = self.to.serve(request, client, mut talk)
        status = talk.status()
        log.print(f"{request.method} {request.target} {status.value if status is Some else 0}")
        return served

fn about(request: http.Request) -> http.Response:
    return http.Response(200, http.Html, [], "<p>A page of its own")

fn main(args: List[bytes]) -> Result[Void, errors.Problem]:
    public = try files.openDirectory("public")
    site = routes.newTable(
        [
            routes.get("/hello/{name}", Greeting(true)),
            routes.get("/about", routes.Page(about)),
            routes.below("/static", public)
        ]
    )
    return stream.serveAt("127.0.0.1:8080", Logged(routes.ForgeryGuard([], site)))
```

- `request.part("name")` is the text for `{name}`, or `None` where the route has no such part. It comes without percent signs, and can be any text, also `..` or one with a `/`. `{rest...}` at the end of a path stands for all that follows, and is safe as a path below a directory.
- The order of routes means nothing. Two routes for the same requests fail as the `require` of `newTable`. A proof sees that routes are clear for about eighty in one table. More of them go into tables below a path, `routes.below("/api", api)`, each made by a function of its own. Ask `if routes.areClear(list)` where a program computes them.
- `routes.get`, `post`, `put`, `patch` and `delete` take an `http.Handler`, whose request has its whole body, up to 1 MiB. `routes.Route(method, path, handler)` takes a `stream.Handler`, such as `routes.Whole(handler, most)` with another limit, or `routes.TimeLimit(limit, handler)`.
- `routes.Page(f)` responds with what a function gives, which cannot wait or ask anybody. A handler that does is a type with what it asks in a field.
- What runs ahead of a handler, or after it, is a type that holds a `stream.Handler` and calls it, as `Logged`. `routes.LoginGuard(realm, logins, handler)` asks for a password, which anybody on the way can read unless the connection has TLS. `routes.ForgeryGuard([], handler)` belongs around an application that knows its users by cookies or a password: it refuses what a page of another site makes a browser send.
- Every text that comes from others and is shown as HTML goes through `html.escape`, or `html.escapeBytes` while it is `bytes`, or a template of `std::template::pages`. A file that comes from others runs its scripts when it is served as `text/html`, which `mime.guessType` can give for it.
- `files.newTree(assets)` serves a tree, such as files within the program. Files that begin with a dot, and links, are 404.

### WebSocket

```python main.sa
use std::errors
use std::net
use std::net::http
use std::net::http::routes
use std::net::http::stream
use std::net::http::websocket

type Echo(name: string) implements websocket.Handler:
    fn talk(self, request: http.Request, client: net.Address, socket: websocket.Socket):
        for message in socket:
            match message:
                case Text(text):
                    if socket.send(websocket.Text(f"{self.name}: {text}")) is Err:
                        return
                case Binary(_):
                    socket.close(1003, "only texts")

fn main(args: List[bytes]) -> Result[Void, errors.Problem]:
    live = routes.Route("GET", "/live", websocket.newUpgrade(Echo("echo")))
    return stream.serveAt("127.0.0.1:8080", routes.newTable([live]))
```

- The connection ends when `talk` returns. `websocket.newUpgrade` refuses pages of other sites, and `websocket.Upgrade` names sites that may.
- `socket.sender()` is for other coroutines, which send with it at any time. One that tells many uses `sender.sendWithin(message, time.zero)` and leaves out whoever is too slow, because otherwise one of them holds up all.
- `websocket.connect(url, handler, limit)` is a client with the same kind of handler.

## Clients

```python fetch.sa
use std::encoding::json
use std::errors
use std::net::http
use std::time

type Weather(place: string, degrees: f64) implements json.Coded

type Problem = NoAnswer(why: errors.Problem) | Refused(status: int) | NotWeather(why: json.Problem)

fn fetchWeather(address: bytes) -> Result[Weather, Problem]:
    response = try http.get(address) else why: Err(NoAnswer(why))
    if response.status != 200:
        return Err(Refused(response.status))
    return Ok(try json.decode[Weather](response.body) else why: Err(NotWeather(why)))

fn report(address: bytes, weather: Weather) -> Result[int, errors.Problem]:
    require weather.hasJson()
    mut client = http.newClient(timeout = time.minute, mostRedirects = 0)
    body = json.encode(weather)
    request = try http.newClientRequest("POST", address, "application/json", body) else Err(errors.Invalid)
    response = try client.send(request)
    return Ok(response.status)
```

A client keeps cookies and connections between requests, and uses the proxy that the environment names. `client.setJar(cookie.Jar([], cookie.Suffixes.parse(file)))` keeps a site from setting cookies for a whole ending such as `co.uk`. The file is `public_suffix_list.dat` of publicsuffix.org, which changes often. `client.open(request)` leaves the body to be read piece by piece with `client.read`. Forms with files are in `std::mime::multipart`.

For mail, `std::net::smtp` has `connectTls` for servers with TLS from the start, usually at port 465, and `connect` for the others.

## Servers that keep their state

When the state must survive a restart, or laws are to speak of it, a type `implements http.Server`. `http.serveLogged(address, file, first)` adds each request that may change something to a file, and syncs the file before it sends the response. When it starts, it does the requests in the file again. It responds to one request after the other:

```python spec.sa
use std::net::http

type Counter(count: int) implements Clone:
    invariant 0 <= self.count < 1_000_000

fn act(counter: Counter, request: http.Request) -> http.Step[Counter]:
    if request.target != "/add":
        return http.Step(counter, http.Response(404, http.Plain, [], ""))
    return http.Step(Counter((counter.count + 1) % 1_000_000), http.Response(200, http.Plain, [], ""))

fn after(log: List[http.Request]) -> Counter:
    decreases len(log)
    if len(log) == 0:
        return Counter(0)
    return act(after(log[:len(log) - 1]), log[len(log) - 1]).state

type Online(counter: Counter) implements http.Server:
    fn isAfter(self, saved: bytes, log: List[http.Request]) -> bool:
        return saved == "" and self.counter == after(log)

    fn shown(self, request: http.Request) -> http.Response:
        return http.Response(200, http.Plain, [], f"{self.counter.count}")

    fn responseTo(self, request: http.Request) -> http.Response:
        return act(self.counter, request).response

    fn canFollow(self, was: Online, request: http.Request) -> bool:
        return self.counter == act(was.counter, request).state
```

```python main.sa
use std::net::http

impl Online:
    counter: Counter

    proof goesOn(self, was: Online, saved: bytes, log: List[http.Request], request: http.Request):
        assert (log + [request])[:len(log)] == log

    fn look(self, request: http.Request) -> http.Response:
        return http.Response(200, http.Plain, [], f"{self.counter.count}")

    fn act(mut self, request: http.Request) -> http.Response:
        step = act(self.counter, request)
        self.counter = step.state.clone()
        return step.response.clone()

    fn save(self) -> Option[bytes]:
        return None

    fn load(saved: bytes) -> Option[Online]:
        return None

fn main(args: List[bytes]) -> int:
    return 0 if http.serveLogged("127.0.0.1:8080", "counter.log", Online(Counter(0))) is Ok else 1
```

`shown` is the response to a `GET` or `HEAD`, which changes nothing, and `responseTo` that to any other request. A `law` can promise something of `after(log)` for every `log`, which holds however often the server starts again. The file grows for as long as the server runs, unless `save` gives a text that stands for the state and `load` reads it. If the file has a whole record that cannot be read, the server does not start, changes nothing and gives `Err(http.Unreadable(at))`.
