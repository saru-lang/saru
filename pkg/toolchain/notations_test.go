package toolchain

import (
	"bytes"
	"encoding/ascii85"
	"encoding/hex"
	"fmt"
	"io"
	"math/rand"
	"mime/quotedprintable"
	"path"
	"strings"
	"testing"
	"unicode/utf16"
	"uuid"
)

const notations = `use std::encoding::ascii85
use std::encoding::hex
use std::encoding::quotedprintable
use std::encoding::utf16
use std::path
use std::uuid

fn put(mut out: bytes, data: Option[bytes]):
    match data:
        case None:
            out.append("none")
        case Some(s):
            out.append(hex.encode(s))
    out.push('\n')

fn units(s: bytes) -> List[int]:
    mut out: List[int] = []
    for i in range(len(s) // 2):
        invariant len(out) == i
        out.push(s[2 * i] * 256 + s[2 * i + 1])
    return out

fn chars(s: bytes) -> List[int]:
    mut out: List[int] = []
    for i in range(len(s) // 3):
        invariant len(out) == i
        out.push(s[3 * i] * 65536 + s[3 * i + 1] * 256 + s[3 * i + 2])
    return out

fn numbers(xs: List[int]) -> bytes:
    mut out: bytes = []
    for i in range(len(xs)):
        out.append(xs[i].decimal())
        out.push(' ')
    return out

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    lines = s.split('\n')
    for i in range(len(lines)):
        words = lines[i].split(' ')
        if len(words) != 3:
            break
        kind = words[0]
        a = hex.decode(words[1])
        b = hex.decode(words[2])
        if a is None or b is None:
            break
        if kind == "85":
            put(mut out, Some(ascii85.encode(a.value)))
        if kind == "58":
            put(mut out, ascii85.decode(a.value))
        if kind == "text":
            put(mut out, Some(quotedprintable.encode(a.value, false)))
        if kind == "binary":
            put(mut out, Some(quotedprintable.encode(a.value, true)))
        if kind == "read":
            put(mut out, quotedprintable.decode(a.value))
        if kind == "uuid":
            match uuid.parse(a.value):
                case Some(id): put(mut out, Some(id.toBytes()))
                case None: put(mut out, None)
        if kind == "id":
            match uuid.Id.fromBytes(a.value):
                case Some(id): put(mut out, Some(id.text().toBytes()))
                case None: put(mut out, None)
        if kind == "units" and len(a.value) < 1000:
            put(mut out, Some(numbers(utf16.encode(chars(a.value)))))
        if kind == "chars":
            put(mut out, Some(numbers(utf16.decode(units(a.value)))))
        if kind == "path":
            if not path.isPattern(a.value):
                out.append("wrong\n")
            elif path.matches(a.value, b.value):
                out.append("fits\n")
            else:
                out.append("no\n")
    return out
`

func TestNotationsAreThoseOfGo(t *testing.T) {
	t.Parallel()
	var in, want strings.Builder
	ask := func(kind string, a, b []byte) { fmt.Fprintf(&in, "%s %x %x\n", kind, a, b) }
	is := func(b []byte, err error) {
		if err != nil {
			fmt.Fprintln(&want, "none")
		} else {
			fmt.Fprintln(&want, hex.EncodeToString(b))
		}
	}
	numbers := func(n int, at func(int) int) {
		var s string
		for i := range n {
			s += fmt.Sprint(at(i), " ")
		}
		is([]byte(s), nil)
	}
	r := rand.New(rand.NewSource(5))
	of := func(most int, these ...string) (out []byte) {
		for range r.Intn(most) {
			out = append(out, these[r.Intn(len(these))]...)
		}
		return out
	}
	for range 1500 {
		a := make([]byte, r.Intn(30))
		if r.Intn(4) > 0 {
			r.Read(a)
		}
		out := make([]byte, ascii85.MaxEncodedLen(len(a)))
		ask("85", a, nil)
		is(out[:ascii85.Encode(out, a)], nil)

		// The largest characters would be too much for 32 bits, which Go does
		// not see.
		a = of(20, "!", "5", "a", "r", "z", " ", "\n", "Q", "k", "G")
		if r.Intn(9) == 0 {
			a = append(a, 'v')
		}
		out = make([]byte, 4*len(a))
		n, _, err := ascii85.Decode(out, a, true)
		ask("58", a, nil)
		is(out[:n], err)

		// After a "\r" alone and a byte that needs digits, Go forgets a "\n".
		a = of(120, "a", "Z", " ", "\t", "=", "\r\n", "\n", "\x00", "é", "~", "long words ")
		for kind, binary := range map[string]bool{"text": false, "binary": true} {
			var b bytes.Buffer
			w := quotedprintable.NewWriter(&b)
			w.Binary = binary
			w.Write(a)
			w.Close()
			ask(kind, a, nil)
			is(b.Bytes(), nil)
		}
		a = of(14, "a", "Z", " ", "\t", "=", "=\r\n", "=\n", "\r\n", "\n", "\r", "=3D", "=c3", "=0", "é", "~")
		if r.Intn(9) == 0 {
			a = append(a, 1)
		}
		b, err := io.ReadAll(quotedprintable.NewReader(bytes.NewReader(a)))
		ask("read", a, nil)
		is(b, err)

		var id uuid.UUID
		r.Read(id[:])
		s := id.String()
		ask("id", id[:], nil)
		is([]byte(s), nil)
		switch r.Intn(7) {
		case 0:
			s = strings.ReplaceAll(s, "-", "")
		case 1:
			s = "{" + s + "}"
		case 2:
			s = "urn:uuid:" + s
		case 3:
			s = strings.ToUpper(s)
		case 4:
			i := r.Intn(len(s))
			s = s[:i] + []string{"", "-", "g", "a", "{"}[r.Intn(5)] + s[i+1:]
		case 5:
			s = "(" + s + ")"
		}
		id, err = uuid.Parse(s)
		ask("uuid", []byte(s), nil)
		is(id[:], err)

		var cs []rune
		a = nil
		for range r.Intn(8) {
			c := []int{r.Intn(0x80), r.Intn(0x10000), 0xd800 + r.Intn(0x800), 0x10000 + r.Intn(0x100000), 0x110000 + r.Intn(100)}[r.Intn(5)]
			cs, a = append(cs, rune(c)), append(a, byte(c>>16), byte(c>>8), byte(c))
		}
		us := utf16.Encode(cs)
		ask("units", a, nil)
		numbers(len(us), func(i int) int { return int(us[i]) })
		us, a = nil, nil
		for range r.Intn(8) {
			u := []int{r.Intn(0x10000), 0xd800 + r.Intn(0x400), 0xdc00 + r.Intn(0x400)}[r.Intn(3)]
			us, a = append(us, uint16(u)), append(a, byte(u>>8), byte(u))
		}
		cs = utf16.Decode(us)
		ask("chars", a, nil)
		numbers(len(cs), func(i int) int { return int(cs[i]) })
	}
	for range 20000 {
		p, name := of(8, "a", "b", "*", "?", "[", "]", "^", "-", `\`, "[a-b]", "[^a]", "/", "é", "[à-ü]"), of(6, "a", "b", "é", "/", "-", "]", "*")
		fits, err := path.Match(string(p), string(name))
		ask("path", p, name)
		switch {
		case err != nil:
			fmt.Fprintln(&want, "wrong")
		case fits:
			fmt.Fprintln(&want, "fits")
		default:
			fmt.Fprintln(&want, "no")
		}
	}
	alike(t, notations, []byte(in.String()), []byte(strings.TrimSuffix(want.String(), "\n")))
}
