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

const many = `
fn made(s: Bytes, i: int) -> Kind:
    require 0 <= i
    ensure result == (Big(Many(s[0:], s[1:], s[2:], s[3:], s[4:], s[5:], s[6:], s[7:], s[8:])) if i % 3 == 0 else Small(s) if i % 3 == 1 else Nought)
    if i % 3 == 0:
        return Big(Many(from(s, 0), from(s, 1), from(s, 2), from(s, 3), from(s, 4), from(s, 5), from(s, 6), from(s, 7), from(s, 8)))
    if i % 3 == 1:
        return Small(s.own())
    return Nought
fn from(s: Bytes, k: int) -> Bytes:
    require 0 <= k
    ensure result == s[k:]
    if k > len(s):
        return []
    return s[k:].own()
impl turned(s: Bytes, n: int) -> List[Kind]:
    mut out: List[Kind] = []
    for i in range(n):
        invariant out == turned(s, i)
        out.push(made(s, i))
    return out
impl show(s: Bytes) -> Bytes:
    mut out: Bytes = []
    first = turned(s, 200)
    second = first.clone()
    third = made(s, 0)
    fourth = third.clone()
    for i in range(len(second)):
        match second[i]:
            case Big(m):
                if i < 4:
                    out.append(m.a)
                    out.append(m.i)
            case Small(n):
                if i < 4:
                    out.append(n)
            case Nought:
                pass
    if first == second and third == fourth and third == first[3]:
        out.append(" same")
    if first[1] == third or first[2] == third:
        out.append(" wrong")
    return out
`

const manySpec = `
type Many(a: Bytes, b: Bytes, c: Bytes, d: Bytes, e: Bytes, f: Bytes, g: Bytes, h: Bytes, i: Bytes)
type Kind = Big(m: Many) | Small(n: Bytes) | Nought
fn turned(s: Bytes, n: int) -> List[Kind]:
    require 0 <= n <= 1000
    return [Big(Many(s[0:], s[1:], s[2:], s[3:], s[4:], s[5:], s[6:], s[7:], s[8:])) if i % 3 == 0 else Small(s) if i % 3 == 1 else Nought for i in range(n)]
fn show(s: Bytes) -> Bytes:
    ensure true
`

// A value with more parts than a call has registers for is copied, compared
// and freed like any other. The program checks its memory.
func TestValuesWithManyParts(t *testing.T) {
	exe := program(t, many, manySpec, "show")
	file := filepath.Join(t.TempDir(), "in")
	if err := os.WriteFile(file, []byte("0123456789abc"), 0o644); err != nil {
		t.Fatal(err)
	}
	const want = "0123456789abc89abc" + "0123456789abc" + "0123456789abc89abc" + " same"
	if out, err := output(t, exe, file); err != nil || strings.TrimSuffix(out, "\n") != want {
		t.Errorf("got %q, %v", out, err)
	}
}
