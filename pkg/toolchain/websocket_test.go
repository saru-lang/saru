package toolchain

import (
	"bufio"
	"crypto/sha1"
	"crypto/tls"
	"encoding/base64"
	"encoding/binary"
	"fmt"
	"io"
	"net"
	"net/http"
	"strings"
	"testing"
	"time"
)

const talkers = `use std::crypto::tls
use std::errors
use std::net
use std::net::http
use std::net::http::routes
use std::net::http::stream
use std::net::http::websocket
use std::net::url
use std::time

type Echo() implements websocket.Handler

impl Echo:
    fn talk(self, request: http.Request, client: net.Address, socket: websocket.Socket):
        for m in socket:
            _ = socket.send(m)

# Says who came, and then something without being asked, while it listens.
type Clock() implements websocket.Handler

impl Clock:
    fn talk(self, request: http.Request, client: net.Address, socket: websocket.Socket):
        mut from: bytes = "nobody"
        match move request.header("origin"):
            case Some(origin):
                from = origin
            case None:
                pass
        name = request.part("name")
        chosen = socket.protocol()
        if name is None or chosen is None:
            return
        _ = socket.send(websocket.Text(f"{name.value.quote()} {from.quote()} {chosen.value}"))
        t = spawn tick(socket.sender())
        for m in socket:
            match m:
                case Text(text):
                    _ = socket.send(websocket.Text(f"heard {text}"))
                case Binary(_):
                    socket.close(4000, "no more")
        _ = t.wait()

fn tick(move to: websocket.MessageSender) -> int:
    for i in range(3):
        _ = time.sleep(50 * time.millisecond)
        if to.sendWithin(websocket.Text(f"tick {i}"), time.second) is Err:
            return i
    return 3

# Listens to nothing for a while, so that messages pile up.
type Deaf() implements websocket.Handler

impl Deaf:
    fn talk(self, request: http.Request, client: net.Address, socket: websocket.Socket):
        _ = time.sleep(300 * time.millisecond)
        mut n = 0
        for _ in socket:
            if n < 1000000:
                n += 1
            if n == 200:
                _ = socket.send(websocket.Text(f"{n} came"))
                return

# Asks another server, as a client.
type Ask(told: Sender[bytes]) implements websocket.Handler

impl Ask:
    told: Sender[bytes]

    fn talk(self, request: http.Request, client: net.Address, socket: websocket.Socket):
        _ = socket.send(websocket.Text("hello"))
        _ = socket.send(websocket.Binary([0, 255]))
        for m in socket:
            _ = self.told.send(m.toBytes().clone())

type Asks() implements http.Handler

impl Asks:
    fn isRight(self, request: http.Request, response: http.Response) -> bool:
        return response.status == 200

    fn serve(self, request: http.Request, client: net.Address) -> http.Response:
        told, heard = Channel[bytes].new(100)
        mut all_: bytes = []
        place = request.field("to")
        if place is Some:
            to = url.parse(place.value)
            if to is Some:
                if to.value.isValid():
                    done = websocket.connect(to.value, Ask(told), 5 * time.second)
                    for text in heard:
                        all_.append(text)
                        all_.push(' ')
                    match done:
                        case Ok: all_.append("done")
                        case Err(why): all_.append(why.text())
        return http.Response(200, http.Plain, [], all_)

fn site() -> routes.Table:
    return routes.newTable([
        routes.Route("GET", "/echo", websocket.newUpgrade(Echo())),
        routes.Route("GET", "/small", websocket.Upgrade(Echo(), ["https://friend.example"], ["b", "a"], 1000, time.second)),
        routes.Route("GET", "/clock/{name}", websocket.Upgrade(Clock(), ["https://friend.example"], ["b", "a"], 1000, 5 * time.second)),
        routes.Route("GET", "/deaf", websocket.newUpgrade(Deaf())),
        routes.get("/ask", Asks())
    ])

impl f(address: bytes, certificate: bytes, key: bytes) -> int:
    match tls.parseIdentity(certificate, key):
        case Some(id):
            return 0 if stream.serveTlsAt(address, tls.newConfig([id], []), site()) is Ok else 1
        case None:
            return 0 if stream.serveAt(address, site()) is Ok else 1
`

// line is a WebSocket of the tests, which knows as little as it can: it writes what it is
// told, also what is wrong.
type line struct {
	t      *testing.T
	c      net.Conn
	in     *bufio.Reader
	masked bool
}

func (l line) write(first byte, data string) {
	l.t.Helper()
	b := []byte{first}
	mark := byte(0)
	if l.masked {
		mark = 128
	}
	switch n := len(data); {
	case n < 126:
		b = append(b, mark|byte(n))
	case n < 65536:
		b = binary.BigEndian.AppendUint16(append(b, mark|126), uint16(n))
	default:
		b = binary.BigEndian.AppendUint64(append(b, mark|127), uint64(n))
	}
	if l.masked {
		key := []byte{1, 2, 255, 128}
		b = append(b, key...)
		for i := range len(data) {
			b = append(b, data[i]^key[i%4])
		}
	} else {
		b = append(b, data...)
	}
	if _, err := l.c.Write(b); err != nil {
		l.t.Log(err) // the other side may have ended it already
	}
}

// read gives the first byte of the next frame and its data, or 0 at the end.
func (l line) read() (byte, string) {
	l.t.Helper()
	b := make([]byte, 2)
	if _, err := io.ReadFull(l.in, b); err != nil {
		return 0, err.Error()
	}
	first, n := b[0], uint64(b[1]&127)
	if b[1]&128 != 0 != !l.masked {
		l.t.Errorf("a frame with the start %v", b)
	}
	switch n {
	case 126:
		b = make([]byte, 2)
		io.ReadFull(l.in, b)
		n = uint64(binary.BigEndian.Uint16(b))
	case 127:
		b = make([]byte, 8)
		io.ReadFull(l.in, b)
		n = binary.BigEndian.Uint64(b)
	}
	key := make([]byte, 4)
	if !l.masked {
		io.ReadFull(l.in, key)
	}
	data := make([]byte, n)
	if _, err := io.ReadFull(l.in, data); err != nil {
		return 0, err.Error()
	}
	for i := range data {
		data[i] ^= key[i%4]
	}
	return first, string(data)
}

func (l line) want(first byte, data string) {
	l.t.Helper()
	if f, got := l.read(); f != first || got != data {
		l.t.Errorf("got %d %.60q, not %d %.60q", f, got, first, data)
	}
}

// ends says that the other side ends the connection with a code.
func (l line) ends(code int, why string) {
	l.t.Helper()
	l.want(0x88, string(binary.BigEndian.AppendUint16(nil, uint16(code)))+why)
}

const upgrading = "Connection: keep-alive, Upgrade\r\nUpgrade: WebSocket\r\nSec-WebSocket-Version: 13\r\nSec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\n"

func shake(t *testing.T, dial func() (net.Conn, error), path, headers string) (line, *http.Response) {
	t.Helper()
	c, err := dial()
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { c.Close() })
	c.SetDeadline(time.Now().Add(20 * time.Second))
	fmt.Fprintf(c, "GET %s HTTP/1.1\r\nHost: here.example\r\n%s\r\n", path, headers)
	in := bufio.NewReader(c)
	a, err := http.ReadResponse(in, nil)
	if err != nil {
		t.Fatal(path, err)
	}
	return line{t, c, in, true}, a
}

func TestWebSocket(t *testing.T) {
	exe := program(t, talkers, "fn f(address: bytes, certificate: bytes, key: bytes) -> int:\n    ensure true\n", "f")
	none := fileOf(t, nil)
	certificate, key, pool := identityFiles(t)
	address, safe := started(t, exe, none, none), started(t, exe, certificate, key)
	plain := func() (net.Conn, error) { return net.Dial("tcp", address) }
	for name, dial := range map[string]func() (net.Conn, error){
		"plain": plain,
		"TLS": func() (net.Conn, error) {
			return tls.Dial("tcp", safe, &tls.Config{RootCAs: pool, ServerName: "localhost"})
		},
	} {
		t.Run(name, func(t *testing.T) { t.Parallel(); talks(t, dial) })
	}
	t.Run("client", func(t *testing.T) { t.Parallel(); asksServer(t, address) })
}

func talks(t *testing.T, dial func() (net.Conn, error)) {
	open := func(path, headers string) line {
		t.Helper()
		l, a := shake(t, dial, path, upgrading+headers)
		if a.StatusCode != 101 || a.Header.Get("Sec-WebSocket-Accept") != "s3pPLMBiTxaQ9kYGzzhZRbK+xOo=" || a.Header.Get("Upgrade") != "websocket" {
			t.Fatalf("%s gave %d %v", path, a.StatusCode, a.Header)
		}
		return l
	}
	l := open("/echo", "")
	for _, n := range []int{0, 1, 125, 126, 127, 65535, 65536, 1 << 20} {
		l.write(0x82, strings.Repeat("\xfe", n))
		l.want(0x82, strings.Repeat("\xfe", n))
	}
	l.write(0x81, "gr\xc3\xbc\xc3\x9fe")
	l.want(0x81, "gr\xc3\xbc\xc3\x9fe")
	// A message in parts, which break a character, with a ping in between.
	l.write(0x01, "gr\xc3")
	l.write(0x89, "there?")
	l.want(0x8a, "there?")
	l.write(0x00, "\xbc")
	l.write(0x8a, "a pong that nobody asked for")
	l.write(0x80, "\xc3\x9fe")
	l.want(0x81, "gr\xc3\xbc\xc3\x9fe")
	l.write(0x88, "\x03\xe8bye")
	l.ends(1000, "")
	if first, got := l.read(); first != 0 {
		t.Errorf("after the end came %d %q", first, got)
	}
	l = open("/echo", "")
	l.write(0x88, "")
	l.ends(1000, "")

	// Frames that come in one packet with the request, and byte by byte.
	c, err := dial()
	if err != nil {
		t.Fatal(err)
	}
	defer c.Close()
	c.SetDeadline(time.Now().Add(20 * time.Second))
	io.WriteString(c, "GET /echo HTTP/1.1\r\nHost: a\r\n"+upgrading+"\r\n\x81\x83\x00\x00\x00\x00one")
	for _, b := range []byte("\x81\x83\x00\x00\x00\x00two") {
		c.Write([]byte{b})
	}
	in := bufio.NewReader(c)
	if a, err := http.ReadResponse(in, nil); err != nil || a.StatusCode != 101 {
		t.Fatal(a, err)
	}
	l = line{t, c, in, true}
	l.want(0x81, "one")
	l.want(0x81, "two")

	// What breaks the rules.
	for _, x := range []struct {
		why    string
		first  byte
		data   string
		masked bool
		code   int
	}{
		{"no mask", 0x81, "a", false, 1002},
		{"a reserved bit", 0xc1, "a", true, 1002},
		{"an unknown kind", 0x83, "a", true, 1002},
		{"an unknown control frame", 0x8b, "a", true, 1002},
		{"a ping in parts", 0x09, "a", true, 1002},
		{"a long ping", 0x89, strings.Repeat("a", 126), true, 1002},
		{"nothing to go on with", 0x80, "a", true, 1002},
		{"no text", 0x81, "\xff", true, 1007},
		{"half a character", 0x81, "\xc3", true, 1007},
		{"too much", 0x82, strings.Repeat("a", 1001), true, 1009},
		{"half a code", 0x88, "\x03", true, 1002},
		{"a code that nobody sends", 0x88, "\x03\xed", true, 1002},
		{"a reason that is no text", 0x88, "\x03\xe8\xff", true, 1007},
	} {
		l := open("/small", "")
		l.masked = x.masked
		l.write(x.first, x.data)
		l.masked = true
		if first, got := l.read(); first != 0x88 || got != string(binary.BigEndian.AppendUint16(nil, uint16(x.code))) {
			t.Errorf("%s: got %d %q, not the end with %d", x.why, first, got, x.code)
		}
	}
	l = open("/small", "")
	l.write(0x02, strings.Repeat("a", 600))
	l.write(0x80, strings.Repeat("a", 600))
	l.ends(1009, "")
	l = open("/small", "")
	l.write(0x01, "a")
	l.write(0x81, "b")
	l.ends(1002, "")
	// A length that a frame only claims to have is refused at once.
	l = open("/small", "")
	l.c.Write([]byte("\x82\xff\x7f\xff\xff\xff\xff\xff\xff\xff"))
	l.ends(1009, "")
	l = open("/small", "")
	l.c.Write([]byte("\x82\xfe\x00\x05"))
	l.ends(1002, "")
	// Somebody who says nothing is asked, and is gone without an answer.
	l = open("/small", "")
	l.want(0x89, "")
	l.write(0x8a, "")
	l.want(0x89, "")
	if first, got := l.read(); first != 0 {
		t.Errorf("a silent client got %d %q", first, got)
	}

	// The server speaks by itself, and ends the connection with a reason.
	l = open("/clock/ann", "Origin: https://friend.example\r\nSec-WebSocket-Protocol: x, a, b\r\n")
	l.want(0x81, `"ann" "https://friend.example" b`)
	l.write(0x81, "me")
	l.want(0x81, "heard me")
	for i := range 3 {
		l.want(0x81, fmt.Sprintf("tick %d", i))
	}
	l.write(0x82, "")
	l.ends(4000, "no more")

	// Messages that nobody takes wait, and none is lost.
	l = open("/deaf", "")
	for i := range 200 {
		l.write(0x82, strings.Repeat("a", i*100))
	}
	l.want(0x81, "200 came")
	l.ends(1000, "")

	for _, x := range []struct {
		headers string
		status  int
	}{
		{"", 426},
		{strings.Replace(upgrading, "13", "12", 1), 426},
		{strings.Replace(upgrading, "Upgrade: WebSocket\r\n", "", 1), 426},
		{strings.Replace(upgrading, "keep-alive, Upgrade", "keep-alive", 1), 426},
		{strings.Replace(upgrading, "dGhlIHNhbXBsZSBub25jZQ==", "dGhl", 1), 400},
		{upgrading + "Origin: https://evil.example\r\n", 403},
		{upgrading + "Origin: https://here.example.evil.example\r\n", 403},
		{upgrading + "Origin: null\r\n", 403},
		{upgrading + "Origin: https://here.example\r\n", 101},
	} {
		if _, a := shake(t, dial, "/echo", x.headers); a.StatusCode != x.status || x.status == 426 && a.Header.Get("Sec-WebSocket-Version") != "13" {
			t.Errorf("%q gave %d %v", x.headers, a.StatusCode, a.Header)
		}
	}
}

// asksServer lets the program be the client of a server in Go.
func asksServer(t *testing.T, address string) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	defer l.Close()
	server := &http.Server{Handler: http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		if r.URL.Path != "/live" || r.Header.Get("Upgrade") != "websocket" || r.Header.Get("Sec-WebSocket-Version") != "13" {
			http.Error(w, "no", 404)
			return
		}
		sum := sha1.Sum([]byte(r.Header.Get("Sec-WebSocket-Key") + "258EAFA5-E914-47DA-95CA-C5AB0DC85B11"))
		accept := base64.StdEncoding.EncodeToString(sum[:])
		if r.URL.RawQuery == "wrong" {
			accept = "wrong"
		}
		c, in, err := w.(http.Hijacker).Hijack()
		if err != nil {
			t.Error(err)
			return
		}
		defer c.Close()
		c.SetDeadline(time.Now().Add(10 * time.Second))
		fmt.Fprintf(c, "HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: %s\r\n\r\n", accept)
		if accept == "wrong" {
			return
		}
		o := line{t, c, in.Reader, false}
		o.want(0x81, "hello")
		o.want(0x82, "\x00\xff")
		o.write(0x89, "x")
		o.want(0x8a, "x")
		o.write(0x01, "wel")
		o.write(0x80, "come")
		o.write(0x81, "friend")
		o.write(0x88, "\x03\xe8")
		o.ends(1000, "")
	})}
	go server.Serve(l)
	defer server.Close()
	for to, want := range map[string]string{
		"http://" + l.Addr().String() + "/live":     "welcome friend done",
		"ws://" + l.Addr().String() + "/live?wrong": "connection refused",
		"ws://" + l.Addr().String() + "/other":      "connection refused",
		"ws://127.0.0.1:1/live":                     "connection refused",
	} {
		a, err := http.Get("http://" + address + "/ask?to=" + strings.ReplaceAll(to, "?", "%3F"))
		if err != nil {
			t.Fatal(err)
		}
		got, _ := io.ReadAll(a.Body)
		a.Body.Close()
		if string(got) != want {
			t.Errorf("%s gave %q, not %q", to, got, want)
		}
	}
}
