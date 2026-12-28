package toolchain

import (
	"bufio"
	"fmt"
	"io"
	"net"
	"net/http"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

const router = `use std::errors
use std::mime
use std::net
use std::net::http
use std::net::http::routes
use std::net::http::stream
use std::net::url
use std::time

# Says who it is and what it was asked for.
type Echo(name: bytes) implements http.Handler:
    fn isRight(self, request: http.Request, response: http.Response) -> bool:
        return response.status == 200

impl Echo:
    name: bytes

    fn serve(self, request: http.Request, client: net.Address) -> http.Response:
        mut said: bytes = f"{self.name} {request.method} {request.target}"
        for p in request.parts:
            said = f"{said} {p.name}={p.value}"
        x = request.field("x")
        if x is Some:
            said = f"{said} x:{x.value}"
        form = request.form()
        if len(request.body) > 0 and len(form) == 0:
            said = f"{said} {len(request.body)} {mime.guessType(request.body)}"
        return http.Response(200, http.Plain, [], said)

type Slow(ms: int) implements http.Handler:
    invariant 0 < self.ms < 100000

    fn isRight(self, request: http.Request, response: http.Response) -> bool:
        return true

impl Slow:
    ms: int

    fn serve(self, request: http.Request, client: net.Address) -> http.Response:
        _ = time.sleep(self.ms * time.millisecond)
        return http.Response(200, http.Plain, [], "slow")

# Adds a trailer that says what the handler inside has answered.
type Told(to: stream.Handler) implements stream.Handler

impl Told:
    to: stream.Handler

    fn serve(self, request: http.Request, client: net.Address, mut talk: stream.Talk) -> Result[Void, errors.Problem]:
        decreases size(self)
        if request.target == "/told/early":
            return talk.respond(http.redirect("/a?b=c", 303))
        try self.to.serve(request, client, mut talk)
        if talk.status() == Some(200):
            return Ok
        return Err(errors.Invalid)

fn page(request: http.Request) -> http.Response:
    id = request.part("id")
    if id is None:
        return http.Response(500, http.Html, [], "")
    return http.Response(200, http.Html, [], f"<p>{id.value}")

fn broken(request: http.Request) -> http.Response:
    return http.Response(99, http.Html, [], "")

fn echo(name: bytes) -> Echo:
    return Echo(name.clone())

fn admin() -> routes.Table:
    return routes.newTable([routes.get("/", echo("panel")), routes.get("/{id}", echo("one")), routes.post("/", echo("change"))])

fn site() -> routes.Table:
    return routes.newTable([
        routes.get("/notes/{rest...}", echo("rest")),
        routes.get("/notes/{id}", echo("id")),
        routes.get("/notes/new", echo("new")),
        routes.post("/notes/{id}", echo("save")),
        routes.Route("", "/any", routes.newWhole(echo("any"))),
        routes.delete("/any", echo("delete")),
        routes.get("/{a}/x/{b}", echo("two")),
        routes.get("/", echo("home")),
        routes.get("/page/{id}", routes.Page(page)),
        routes.get("/broken", routes.Page(broken)),
        routes.Route("GET", "/slow", routes.TimeLimit(200 * time.millisecond, Slow(1000))),
        routes.Route("GET", "/quick", routes.TimeLimit(5 * time.second, Slow(1))),
        routes.Route("POST", "/small", routes.Whole(echo("small"), 10)),
        routes.below("/told", Told(routes.newWhole(echo("told")))),
        routes.below("/admin", routes.LoginGuard("the panel", [http.Login("ann", "s3:cret"), http.Login("bob", "b")], admin())),
        routes.below("/own", routes.ForgeryGuard(["https://friend.example"], routes.newWhole(echo("own"))))
    ])

impl f(address: bytes) -> int:
    return 0 if stream.serveAt(address, site()) is Ok else 1
`

// started runs a program that serves at an address, which it reads from a file, and
// gives the address once somebody answers there.
func started(t *testing.T, exe string, more ...string) string {
	t.Helper()
	address := "127.0.0.1:" + freePort(t)
	file := filepath.Join(t.TempDir(), "address")
	if err := os.WriteFile(file, []byte(address), 0o600); err != nil {
		t.Fatal(err)
	}
	runs(t, address, exe, append([]string{file}, more...)...)
	return address
}

// runs starts a program and returns once somebody answers at the address.
func runs(t *testing.T, address, exe string, args ...string) {
	t.Helper()
	cmd := exec.Command(exe, args...)
	if err := cmd.Start(); err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { cmd.Process.Kill(); cmd.Wait() })
	for n := 0; ; n++ {
		if c, err := net.Dial("tcp", address); err == nil {
			c.Close()
			return
		} else if n == 200 {
			t.Fatal(err)
		}
		time.Sleep(20 * time.Millisecond)
	}
}

func TestRoutes(t *testing.T) {
	address := started(t, program(t, router, "fn f(address: bytes) -> int:\n    ensure true\n", "f"))
	c, err := net.Dial("tcp", address)
	if err != nil {
		t.Fatal(err)
	}
	defer c.Close()
	c.SetDeadline(time.Now().Add(20 * time.Second))
	in := bufio.NewReader(c)
	const form = "Content-Type: application/x-www-form-urlencoded; charset=utf-8\r\n"
	for _, x := range []struct {
		ask, headers, body string
		status             int
		want, header       string
	}{
		{"GET /", "", "", 200, "home GET /", ""},
		{"GET /?x=1+2", "", "", 200, "home GET /?x=1+2 x:1 2", ""},
		{"GET /notes/new", "", "", 200, "new GET /notes/new", ""},
		{"GET /notes/7", "", "", 200, "id GET /notes/7 id=7", ""},
		{"GET /notes/a%2Fb%20c", "", "", 200, "id GET /notes/a%2Fb%20c id=a/b c", ""},
		{"GET /notes/n%65w", "", "", 200, "new GET /notes/n%65w", ""},
		{"GET /notes/7/8", "", "", 200, "rest GET /notes/7/8 rest=7/8", ""},
		{"GET /notes/", "", "", 200, "rest GET /notes/ rest=", ""},
		{"GET /notes", "", "", 200, "rest GET /notes rest=", ""},
		{"GET /notes/x/y", "", "", 200, "rest GET /notes/x/y rest=x/y", ""},
		{"GET /q/x/y", "", "", 200, "two GET /q/x/y a=q b=y", ""},
		{"HEAD /notes/7", "", "", 200, "", "Content-Length: 21"},
		{"POST /notes/7?x=2", form, "x=%C3%A4&x=3", 200, "save POST /notes/7?x=2 id=7 x:\xc3\xa4", ""},
		{"POST /notes/7?x=2", "", "\x89PNG\r\n\x1a\n", 200, "save POST /notes/7?x=2 id=7 x:2 8 image/png", ""},
		{"PUT /notes/7", "", "", 405, "Method Not Allowed\n", "Allow: GET, HEAD, POST"},
		{"GET /small", "", "", 405, "Method Not Allowed\n", "Allow: POST"},
		{"GET /missing", "", "", 404, "Not Found\n", ""},
		{"GET //", "", "", 404, "Not Found\n", ""},
		{"OPTIONS *", "", "", 404, "Not Found\n", ""},
		{"DELETE /any", "", "", 200, "delete DELETE /any", ""},
		{"PATCH /any", "", "", 200, "any PATCH /any", ""},
		{"GET /page/%3Cb%3E", "", "", 200, "<p><b>", "Content-Type: text/html; charset=utf-8"},
		{"GET /broken", "", "", 500, "Internal Server Error\n", ""},
		{"GET /slow", "", "", 503, "Service Unavailable\n", ""},
		{"GET /quick", "", "", 200, "slow", ""},
		{"POST /small", "", "0123456789", 200, "small POST /small 10 text/plain; charset=utf-8", ""},
		{"POST /small", "", "0123456789a", 413, "Request Entity Too Large\n", ""},
		{"GET /told/a/b?c", "", "", 200, "told GET /a/b?c", ""},
		{"GET /told?c=/d", "", "", 308, "", "Location: /told/?c=/d"},
		{"POST /told?c=/d", "", "", 200, "told POST /?c=/d", ""},
		{"GET /admin/", "", "", 401, "Unauthorized\n", `WWW-Authenticate: Basic realm="the panel", charset="UTF-8"`},
		{"GET /admin/", "Authorization: Basic YW5uOnMzOmNyZXQ=\r\n", "", 200, "panel GET /", ""},
		{"GET /admin/9", "Authorization: basic Ym9iOmI=\r\n", "", 200, "one GET /9 id=9", ""},
		{"GET /admin/9", "Authorization: Basic Ym9iOmE=\r\n", "", 401, "Unauthorized\n", ""},
		{"GET /admin/9", "Authorization: Basic ####\r\n", "", 401, "Unauthorized\n", ""},
		{"PUT /admin/", "Authorization: Basic Ym9iOmI=\r\n", "", 405, "Method Not Allowed\n", "Allow: GET, HEAD, POST"},
		{"POST /own/", "", "", 200, "own POST /", ""},
		{"POST /own/", "Sec-Fetch-Site: cross-site\r\n", "", 403, "Forbidden\n", ""},
		{"POST /own/", "Sec-Fetch-Site: same-site\r\n", "", 403, "Forbidden\n", ""},
		{"POST /own/", "Sec-Fetch-Site: same-origin\r\n", "", 200, "own POST /", ""},
		{"GET /own/", "Sec-Fetch-Site: cross-site\r\n", "", 200, "own GET /", ""},
		{"POST /own/", "Sec-Fetch-Site: cross-site\r\nOrigin: https://friend.example\r\n", "", 200, "own POST /", ""},
		{"POST /own/", "Origin: https://evil.example\r\n", "", 403, "Forbidden\n", ""},
		{"POST /own/", "Origin: null\r\n", "", 403, "Forbidden\n", ""},
		{"POST /own/", "Origin: https://here.example\r\n", "", 200, "own POST /", ""},
	} {
		method, _, _ := strings.Cut(x.ask, " ")
		fmt.Fprintf(c, "%s HTTP/1.1\r\nHost: here.example\r\n%sContent-Length: %d\r\n\r\n%s", x.ask, x.headers, len(x.body), x.body)
		q, _ := http.NewRequest(method, "/", nil)
		a, err := http.ReadResponse(in, q)
		if err != nil {
			t.Fatal(x.ask, err)
		}
		got, err := io.ReadAll(a.Body)
		if name, value, _ := strings.Cut(x.header, ": "); err != nil || a.StatusCode != x.status || string(got) != x.want || a.Header.Get(name) != value {
			t.Errorf("%s %s gave %d %q %v, %v", x.ask, x.headers, a.StatusCode, got, a.Header, err)
		}
	}
	// The path of the request, and not that behind a prefix, is what a redirect is for.
	fmt.Fprintf(c, "GET /told/told/early HTTP/1.1\r\nHost: a\r\n\r\n")
	if a, err := http.ReadResponse(in, nil); err != nil || a.StatusCode != 303 || a.Header.Get("Location") != "/a?b=c" {
		t.Errorf("a redirect came as %v, %v", a, err)
	}
}

// What a check refuses: routes for the same requests, paths that make no sense, and a
// redirect that could begin another header.
func TestRoutesRefused(t *testing.T) {
	t.Parallel()
	const head = "use std::net::http\nuse std::net::http::routes\n\nfn page(r: http.Request) -> http.Response:\n    return http.redirect(%s, 303)\n\nfn main(args: List[bytes]) -> int:\n    t = routes.newTable([routes.get(\"/a/{id}\", routes.Page(page)), routes.%s])\n    return len(args) + len(t.routes)\n"
	for _, x := range []struct {
		to, route string
		ok        bool
	}{
		{`"/a"`, `post("/a/{id}", routes.Page(page))`, true},
		{`"/a"`, `get("/a/new", routes.Page(page))`, true},
		{`"/a"`, `get("/a/{name}", routes.Page(page))`, false},
		{`"/a"`, `get("/b/{rest...}/c", routes.Page(page))`, false},
		{`"/a"`, `get("/b{c}", routes.Page(page))`, false},
		{`"/a"`, `get("b", routes.Page(page))`, false},
		{`r.body`, `get("/b", routes.Page(page))`, false},
		{`"/a\r\nSet-Cookie: a=b"`, `get("/b", routes.Page(page))`, false},
	} {
		t.Run(x.to+" "+x.route, func(t *testing.T) {
			t.Parallel()
			dir := t.TempDir()
			if err := os.WriteFile(filepath.Join(dir, "main.sa"), fmt.Appendf(nil, head, x.to, x.route), 0o600); err != nil {
				t.Fatal(err)
			}
			if r, err := Check(dir); err != nil || (len(r.Diagnostics) == 0) != x.ok {
				t.Errorf("%v, %v", r, err)
			}
		})
	}
}

// The board of examples/notes, as a browser and a program use it.
func TestNotes(t *testing.T) {
	address := "127.0.0.1:" + freePort(t)
	runs(t, address, tool(t, "../../examples/notes"), address)
	client := &http.Client{Timeout: 20 * time.Second}
	defer client.CloseIdleConnections()
	live, a := shake(t, func() (net.Conn, error) { return net.Dial("tcp", address) }, "/live", upgrading)
	if a.StatusCode != 101 {
		t.Fatal(a.Status)
	}
	for _, x := range []struct {
		method, path, kind, body string
		status                   int
		want                     string
	}{
		{"POST", "/notes", "application/x-www-form-urlencoded", "text=%3Cb%3E+one", 200, "<a href=\"/notes/1\">1</a> &lt;b&gt; one\n"},
		{"POST", "/api/notes", "application/json", `{"text": "two"}`, 201, `{"id":2,"text":"two"}`},
		{"POST", "/api/notes", "application/json", `{"text": 2}`, 400, "text is not a string"},
		{"POST", "/api/notes", "application/json", `{"text": ""}`, 422, "does not fit"},
		{"GET", "/api/notes", "", "", 200, `{"notes":[{"id":1,"text":"<b> one"},{"id":2,"text":"two"}]}`},
		{"GET", "/notes/2", "", "", 200, "<p>two"},
		{"GET", "/notes/3", "", "", 404, "No such note"},
		{"GET", "/about", "", "", 200, "About"},
		{"GET", "/static/style.css", "", "", 200, "system-ui"},
	} {
		q, _ := http.NewRequest(x.method, "http://"+address+x.path, strings.NewReader(x.body))
		q.Header.Set("Content-Type", x.kind)
		a, err := client.Do(q)
		if err != nil {
			t.Fatal(x.path, err)
		}
		got, err := io.ReadAll(a.Body)
		a.Body.Close()
		if err != nil || a.StatusCode != x.status || !strings.Contains(string(got), x.want) {
			t.Errorf("%s %s gave %d %q, %v", x.method, x.path, a.StatusCode, got, err)
		}
	}
	// Whoever watches has heard of both, and can add one too.
	live.write(0x81, "three")
	for i, text := range []string{"<b> one", "two", "three"} {
		live.want(0x81, fmt.Sprintf(`{"id":%d,"text":"%s"}`, i+1, text))
	}
}
