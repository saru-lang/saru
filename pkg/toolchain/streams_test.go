package toolchain

import (
	"bufio"
	"bytes"
	"io"
	"math/rand/v2"
	"net"
	"net/http"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

const streamer = `use std::errors
use std::net
use std::net::http
use std::net::http::stream
use std::time

type App(n: int) implements stream.Handler:
    fn serve(self, request: http.Request, client: net.Address, mut talk: stream.Talk) -> Result[Void, errors.Problem]:
        ok = http.Response(200, http.Plain, [], "")
        if request.target == "/echo":
            try talk.begin(ok)
            mut piece: bytes = []
            while true:
                piece.clear()
                n = try talk.read(mut piece, 50000)
                if n == 0:
                    return Ok
                try talk.write(piece)
        if request.target == "/ticks":
            try talk.begin(ok)
            for _ in range(4):
                try talk.write("tick")
                try time.sleep(100 * time.millisecond)
            return Ok
        if request.target == "/broken":
            try talk.begin(ok)
            try talk.write("half")
            return Err(errors.Invalid)
        if request.target == "/silent":
            return Ok
        return talk.respond(http.Response(200, http.Plain, [], "whole"))

impl f(address: bytes) -> int:
    match stream.serveAt(address, App(1)):
        case Ok:
            return 0
        case Err(_):
            return 1
`

func TestServerInPieces(t *testing.T) {
	exe := program(t, streamer, "fn f(address: bytes) -> int:\n    ensure true\n", "f")
	address := "127.0.0.1:" + freePort(t)
	file := filepath.Join(t.TempDir(), "address")
	if err := os.WriteFile(file, []byte(address), 0o600); err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command(exe, file)
	if err := cmd.Start(); err != nil {
		t.Fatal(err)
	}
	defer func() { cmd.Process.Kill(); cmd.Wait() }()
	for n := 0; ; n++ {
		if c, err := net.Dial("tcp", address); err == nil {
			c.Close()
			break
		} else if n == 200 {
			t.Fatal(err)
		}
		time.Sleep(20 * time.Millisecond)
	}
	client := &http.Client{Timeout: 30 * time.Second, Transport: &http.Transport{ExpectContinueTimeout: 10 * time.Second}}
	defer client.CloseIdleConnections()

	big := make([]byte, 5_000_000)
	r := rand.New(rand.NewPCG(3, 4))
	for i := range big {
		big[i] = byte(r.Uint32())
	}
	for _, how := range []string{"length", "chunks", "expect"} {
		var body io.Reader = bytes.NewReader(big)
		if how == "chunks" {
			body = io.MultiReader(body) // its length is not known
		}
		q, _ := http.NewRequest("POST", "http://"+address+"/echo", body)
		if how == "expect" {
			q.Header.Set("Expect", "100-continue")
		}
		start := time.Now()
		a, err := client.Do(q)
		if err != nil {
			t.Fatal(how, err)
		}
		got, err := io.ReadAll(a.Body)
		a.Body.Close()
		if err != nil || !bytes.Equal(got, big) || time.Since(start) > 9*time.Second {
			t.Errorf("%s: %d bytes came back in %v, %v", how, len(got), time.Since(start), err)
		}
	}

	a, err := client.Get("http://" + address + "/ticks")
	if err != nil {
		t.Fatal(err)
	}
	start := time.Now()
	first := make([]byte, 4)
	if _, err := io.ReadFull(a.Body, first); err != nil {
		t.Fatal(err)
	}
	early := time.Since(start)
	rest, err := io.ReadAll(a.Body)
	a.Body.Close()
	if err != nil || string(first)+string(rest) != "tickticktick"+"tick" || early > time.Since(start)-200*time.Millisecond {
		t.Errorf("%q, the first after %v, all after %v, %v", rest, early, time.Since(start), err)
	}

	if a, err := client.Get("http://" + address + "/broken"); err != nil {
		t.Error(err)
	} else {
		got, err := io.ReadAll(a.Body)
		a.Body.Close()
		if string(got) != "half" || err == nil {
			t.Errorf("a broken answer gave %q and no error", got)
		}
	}

	// Several requests at once on one connection, whose bodies are not all read.
	c, err := net.Dial("tcp", address)
	if err != nil {
		t.Fatal(err)
	}
	defer c.Close()
	c.SetDeadline(time.Now().Add(10 * time.Second))
	io.WriteString(c, "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 5\r\n\r\nabcde"+
		"HEAD /ticks HTTP/1.1\r\nHost: a\r\n\r\n"+
		"GET /silent HTTP/1.1\r\nHost: a\r\n\r\n"+
		"POST /echo HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nabc\r\n0\r\n\r\n"+
		"GET / HTTP/1.0\r\n\r\n")
	in := bufio.NewReader(c)
	for i, want := range []struct {
		method string
		status int
		body   string
	}{{"POST", 200, "whole"}, {"HEAD", 200, ""}, {"GET", 500, "Internal Server Error"}, {"POST", 200, "abc"}, {"GET", 200, "whole"}} {
		a, err := http.ReadResponse(in, &http.Request{Method: want.method})
		if err != nil {
			t.Fatal(i, err)
		}
		body, err := io.ReadAll(a.Body)
		if err != nil || a.StatusCode != want.status || strings.TrimSpace(string(body)) != want.body {
			t.Errorf("answer %d is %d %q, %v", i, a.StatusCode, body, err)
		}
	}
	if _, err := in.ReadByte(); err != io.EOF {
		t.Errorf("the connection of an old client goes on: %v", err)
	}
}
