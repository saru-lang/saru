package toolchain

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

const listeners = `use std::crypto::tls
use std::errors
use std::net
use std::net::http
use std::net::http::stream
use std::net::ip

type Silent(n: int) implements http.Handler

impl Silent:
    n: int

    fn isRight(self, request: http.Request, response: http.Response) -> bool:
        return true

    fn serve(self, request: http.Request, client: net.Address) -> http.Response:
        return http.Response(200, http.Plain, [], "")

type Piecewise(n: int) implements stream.Handler:
    fn serve(self, request: http.Request, client: net.Address, mut talk: stream.Talk) -> Result[Void, errors.Problem]:
        return Ok

fn said(r: Result[Void, errors.Problem]) -> string:
    if r is Ok:
        return "it served"
    return r.why.text()

fn placed(a: net.Address) -> string:
    if len(a.ip) != 4 and len(a.ip) != 16:
        return "nowhere"
    return ip.format(a.ip)

# What each function that listens says of an address that has no host, or the two that only
# open something of one that has.
impl f(address: bytes) -> bytes:
    mut out: List[string] = []
    match net.listen(address):
        case Ok(l): out.push(f"at {placed(l.address())}")
        case Err(why): out.push(why.text())
    match net.openDatagramSocket(address):
        case Ok(s): out.push(f"at {placed(s.localAddress())}")
        case Err(why): out.push(why.text())
    if not net.hasHost(address):
        out.push(said(http.serveAt(address, Silent(1))))
        out.push(said(http.serveSecureAt(address, tls.newConfig([], []), Silent(1))))
        out.push(said(stream.serveAt(address, Piecewise(1))))
        out.push(said(stream.serveSecureAt(address, tls.newConfig([], []), Piecewise(1))))
    return string.join(out, "\n").toBytes()
`

// Whoever listens says for whom, so a port alone is refused everywhere, with both ways to
// write it.
func TestAddressesToListenAt(t *testing.T) {
	t.Parallel()
	exe := program(t, listeners, "fn f(address: bytes) -> bytes:\n    ensure true\n", "f")
	const refused = `an address to listen at has a host and a port: "127.0.0.1:8080" is for this computer only, and "0.0.0.0:8080" for every network`
	const senseless = "this makes no sense"
	six := strings.Repeat(refused+"\n", 5) + refused
	for address, want := range map[string]string{
		"0": six, ":0": six, "": six, "localhost": six, ":": six,
		"127.0.0.1:0": "at 127.0.0.1\nat 127.0.0.1", "0.0.0.0:0": "at 0.0.0.0\nat 0.0.0.0",
		"[::1]:0": "at ::1\nat ::1", "[::]:0": "at ::\nat ::",
		"::1:0": senseless + "\n" + senseless, "[127.0.0.1]:0": senseless + "\n" + senseless,
		"127.0.0.1:65536": senseless + "\n" + senseless, "127.0.0.1:": senseless + "\n" + senseless,
		"[]:0": senseless + "\n" + senseless,
	} {
		in := filepath.Join(t.TempDir(), "in")
		if err := os.WriteFile(in, []byte(address), 0o644); err != nil {
			t.Fatal(err)
		}
		if got, err := output(t, exe, in); err != nil || got != want {
			t.Errorf("%q: %v\n%s\nnot\n%s", address, err, got, want)
		}
	}
	in := filepath.Join(t.TempDir(), "in")
	if err := os.WriteFile(in, []byte("localhost:0"), 0o644); err != nil {
		t.Fatal(err)
	}
	if got, err := output(t, exe, in); err != nil || !strings.HasPrefix(got, "at 127.0.0.1\n") && !strings.HasPrefix(got, "at ::1\n") {
		t.Errorf("localhost: %v %s", err, got)
	}
}
