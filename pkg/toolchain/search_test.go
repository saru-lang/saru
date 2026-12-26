package toolchain

import (
	"bytes"
	"fmt"
	"math/rand"
	"strings"
	"testing"
)

const searchCode = `use std::strconv
use std::strings

fn say(mut out: bytes, found: Option[int]):
    match found:
        case Some(at):
            strconv.appendInt(mut out, at)
        case None:
            out.push('-')
    out.push(' ')

# Each case is the lengths of a part and of a text, 3 bytes each, and then both.
impl f(s: bytes) -> bytes:
    mut out: bytes = []
    mut at = 0
    while at + 6 <= len(s):
        invariant 0 <= at <= len(s)
        decreases len(s) - at
        m = s[at] * 65536 + s[at + 1] * 256 + s[at + 2]
        n = s[at + 3] * 65536 + s[at + 4] * 256 + s[at + 5]
        start = at + 6
        if m <= 0 or n < 0 or m + n > len(s) - start:
            break
        part = s[start:start + m]
        text = s[start + m:start + m + n]
        say(mut out, strings.index(text, part))
        say(mut out, strings.lastIndex(text, part))
        strconv.appendInt(mut out, strings.count(text, part))
        new = strings.replace(text, part, "<>")
        out.push(' ')
        strconv.appendInt(mut out, len(new))
        out.push('\n')
        at = start + m + n
    return out
`

func TestSearchesAreThoseOfGo(t *testing.T) {
	t.Parallel()
	r := rand.New(rand.NewSource(7))
	var data, want bytes.Buffer
	add := func(text, part string) {
		m, n := len(part), len(text)
		data.Write([]byte{byte(m >> 16), byte(m >> 8), byte(m), byte(n >> 16), byte(n >> 8), byte(n)})
		data.WriteString(part + text)
		place := func(i int) string {
			if i < 0 {
				return "-"
			}
			return fmt.Sprint(i)
		}
		fmt.Fprintf(&want, "%s %s %d %d\n", place(strings.Index(text, part)), place(strings.LastIndex(text, part)),
			strings.Count(text, part), len(strings.ReplaceAll(text, part, "<>")))
	}
	some := func(n, letters int) string {
		b := make([]byte, n)
		for i := range b {
			b[i] = byte(r.Intn(letters)) * 85
		}
		return string(b)
	}
	for range 3000 {
		add(some(r.Intn(90), 1+r.Intn(4)), some(1+r.Intn(6), 1+r.Intn(4)))
	}
	// Texts where nearly every place is nearly right, so that comparing them all
	// takes too long.
	long := strings.Repeat("a", 40000)
	for _, part := range []string{strings.Repeat("a", 900) + "b", "b" + strings.Repeat("a", 900), strings.Repeat("a", 450) + "b" + strings.Repeat("a", 450), strings.Repeat("a", 901)} {
		add(long, part)
		add(long+part, part)
		add(part+long, part)
		add(long[:20000]+part+long[20000:]+part+"b", part)
	}
	alike(t, searchCode, data.Bytes(), bytes.TrimSuffix(want.Bytes(), []byte("\n")))
}
