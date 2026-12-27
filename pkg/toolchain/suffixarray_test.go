package toolchain

import (
	"bytes"
	"fmt"
	"index/suffixarray"
	"math/rand/v2"
	"slices"
	"strings"
	"testing"
)

// The index finds each word where that of Go does.
func TestWordsOfTexts(t *testing.T) {
	t.Parallel()
	r := rand.New(rand.NewPCG(7, 8))
	var data []byte
	var want strings.Builder
	line := func(b []byte) { data = append(append(data, b...), '\n') }
	some := func(letters, n int) []byte {
		b := make([]byte, n)
		for i := range b {
			b[i] = byte(' ' + r.IntN(letters)*(224/letters))
		}
		return b
	}
	for _, text := range [][]byte{nil, []byte("a"), []byte("banana"), bytes.Repeat([]byte("a"), 300), bytes.Repeat([]byte("ab"), 200), some(2, 3000), some(4, 5000), some(200, 5000)} {
		for range 40 {
			word := some(4, 1+r.IntN(3))
			if len(text) > 10 && r.IntN(4) > 0 {
				at := r.IntN(len(text) - 9)
				word = text[at:][:1+r.IntN(9)]
			}
			if len(text) > 0 && len(text) < 10 {
				word = text[r.IntN(len(text)):]
			}
			line(text)
			line(word)
			at := suffixarray.New(text).Lookup(word, -1)
			slices.Sort(at)
			fmt.Fprintf(&want, "%d %d", len(at), min(len(at), 3))
			for _, i := range at {
				fmt.Fprintf(&want, " %d", i)
			}
			want.WriteByte('\n')
		}
	}
	alike(t, `use std::index::suffixarray
use std::slices
use std::strconv
use std::strings

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    lines = strings.split(s, '\n')
    mut i = 0
    while i + 1 < len(lines):
        invariant 0 <= i and i <= len(lines)
        decreases len(lines) - i
        if len(lines[i]) < 0x80000000 and len(lines[i + 1]) > 0:
            index = suffixarray.Index.new(lines[i].clone())
            out.append(strconv.formatInt(index.count(lines[i + 1]), 10))
            out.push(' ')
            few = index.findAll(lines[i + 1], 3)
            out.append(strconv.formatInt(len(few), 10))
            mut found = index.findAll(lines[i + 1], 1000000)
            slices.sort(mut found)
            for k in range(len(found)):
                out.push(' ')
                out.append(strconv.formatInt(found[k], 10))
            out.push('\n')
        i += 2
    return out
`, data, []byte(strings.TrimSuffix(want.String(), "\n")))
}
