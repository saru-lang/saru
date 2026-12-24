package toolchain

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

const streams = `use std.bufio
use std.errors
use std.io
fn lines(s: Bytes) -> int:
    mut from = bufio.Reader.new(io.Buffer.of(s))
    mut line: Bytes = []
    mut n = 0
    while true:
        invariant 0 <= n <= 1000
        match from.readLine(mut line, 1000):
            case Ok(more):
                if not more or n == 1000:
                    return n
                n += 1
            case Err(why):
                return 0 - 1
fn copied(s: Bytes) -> Bytes:
    mut from = io.Buffer.of(s)
    mut to = io.Buffer.new()
    match io.copy(mut from, mut to):
        case Ok(n):
            match io.readAll(mut to, 1000):
                case Ok(whole):
                    return whole
                case Err(why):
                    return "no"
        case Err(why):
            return "no"
impl f(s: Bytes) -> Bytes:
    n = lines(s)
    mut out = copied(s)
    if 0 <= n < 10:
        out.push('0' + n)
    return out
`

// A type that is told to be another one, as io.Buffer is told to be Bytes, can
// stand where any type with an interface can.
func TestTypesThatAreToldToBeOthers(t *testing.T) {
	exe := program(t, streams, "fn f(s: Bytes) -> Bytes:\n    ensure true\n", "f")
	for in, want := range map[string]string{"": "0", "ab\ncd\r\nef": "3", "ab\n": "1", "\n\n": "2"} {
		file := filepath.Join(t.TempDir(), "in")
		if err := os.WriteFile(file, []byte(in), 0o644); err != nil {
			t.Fatal(err)
		}
		if out, err := output(t, exe, file); err != nil || strings.TrimSuffix(out, "\n") != in+want {
			t.Errorf("%q gives %q, %v", in, out, err)
		}
	}
}
