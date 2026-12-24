package toolchain

import (
	"math/rand"
	"os"
	"path/filepath"
	"runtime"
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

// Each two bytes of the input say which part of what there is comes again.
const again = `type Box(n: int, xs: List[int])
impl f(s: Bytes) -> Bytes:
    mut out = "seed".own()
    mut box = Box(1, [1, 2, 3])
    mut words: List[Bytes] = ["ab".own(), "c".own()]
    for i in range(len(s) // 2):
        invariant len(out) >= 4 and len(words) >= 2
        from = s[2 * i] * 97 % len(out)
        size = s[2 * i + 1] * 31 % (len(out) - from + 1)
        if len(out) < 100000:
            out.append(out[from:from + size])
        if i < 4:
            box.xs.append(box.xs)
            words.append(words[1:2])
    for w in range(len(words)):
        out.append(words[w])
    for k in range(len(box.xs)):
        x = box.xs[k]
        out.push('0' + x if 0 <= x < 10 else 'x')
    return out
`

func TestListsThatTakeTheirOwnParts(t *testing.T) {
	exe := program(t, again, "fn f(s: Bytes) -> Bytes:\n    ensure true\n", "f")
	r := rand.New(rand.NewSource(1))
	for range 60 {
		in := make([]byte, 2*(4+r.Intn(200)))
		r.Read(in)
		want := []byte("seed")
		for i := 0; i < len(in); i += 2 {
			from := int(in[i]) * 97 % len(want)
			size := int(in[i+1]) * 31 % (len(want) - from + 1)
			if len(want) < 100000 {
				want = append(want, want[from:from+size]...)
			}
		}
		want = append(append(want, "abccccc"...), strings.Repeat("123", 16)...)
		file := filepath.Join(t.TempDir(), "in")
		if err := os.WriteFile(file, in, 0o644); err != nil {
			t.Fatal(err)
		}
		if out, err := output(t, exe, file); err != nil || strings.TrimSuffix(out, "\n") != string(want) {
			t.Fatalf("%d bytes instead of %d, %v", len(out), len(want), err)
		}
	}
}

// The search for an input that breaks the code tries large numbers, too.
func TestListsThatDoubleDoNotFillTheMemory(t *testing.T) {
	var before, after runtime.MemStats
	runtime.ReadMemStats(&before)
	r := check(t, map[string]string{"spec.sa": "fn f(n: int) -> int:\n    require 0 <= n < 0x1000000000000\n    ensure true\n", "a.sa": `impl f(n: int) -> int:
    mut out = "ab".own()
    while len(out) < n:
        decreases n - len(out)
        out.append(out)
    return len(out)
`})
	runtime.ReadMemStats(&after)
	if r.OK || after.TotalAlloc-before.TotalAlloc > 6<<30 {
		t.Errorf("%d MB, %v", (after.TotalAlloc-before.TotalAlloc)>>20, r.Diagnostics)
	}
}
