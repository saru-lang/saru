package toolchain

import (
	"bytes"
	"compress/lzw"
	"fmt"
	"io"
	"math/rand"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

const lzwCode = `use std::compress::lzw

# Each case is the order, the width and the length of what follows.
impl f(s: bytes) -> bytes:
    mut out: bytes = []
    mut at = 0
    while at + 5 <= len(s):
        invariant 0 <= at <= len(s)
        decreases len(s) - at
        mut order = lzw.HighBitsFirst
        if s[at] == 'L':
            order = lzw.LowBitsFirst
        width = s[at + 1] - '0'
        n = s[at + 2] * 65536 + s[at + 3] * 256 + s[at + 4]
        start = at + 5
        if width < 2 or width > 8 or n < 0 or n > len(s) - start:
            break
        data = s[start:start + n]
        match lzw.decompress(data, order, width, 1000000):
            case Ok(whole):
                out.append("ok ")
                out.append(whole)
            case Err(_):
                out.append("bad")
        out.append("\n--\n")
        at = start + n
    return out
`

const lzwWrites = `use std::compress::lzw

impl f(s: bytes) -> bytes:
    if len(s) < 1 or len(s) > 1000000 or s[0] >= 128 or not isData(s[1:]):
        return []
    if s[0] == 'L':
        return lzw.compress(s[1:], lzw.LowBitsFirst, 7)
    return lzw.compress(s[1:], lzw.HighBitsFirst, 7)

fn isData(s: bytes) -> bool:
    ensure result == all(b < 128 for b in s)
    for i in range(len(s)):
        invariant all(b < 128 for b in s[:i])
        if s[i] >= 128:
            return false
    return true
`

func TestLZWWrites(t *testing.T) {
	t.Parallel()
	exe := program(t, lzwWrites, "fn f(s: bytes) -> bytes:\n    ensure true\n", "f")
	r := rand.New(rand.NewSource(4))
	data := make([]byte, 300000)
	for i := range data {
		if data[i] = byte(r.Intn(1 + i/3000)); i > 200 && r.Intn(5) > 0 {
			data[i] = data[i-200]
		}
	}
	for _, order := range []lzw.Order{lzw.LSB, lzw.MSB} {
		for _, n := range []int{0, 1, 2, 3, 1000, len(data)} {
			file := filepath.Join(t.TempDir(), "in")
			os.WriteFile(file, append([]byte{"LM"[order]}, data[:n]...), 0o644)
			out, err := output(t, exe, file)
			if err != nil {
				t.Fatal(err)
			}
			got, err := io.ReadAll(lzw.NewReader(strings.NewReader(out), order, 7))
			if err != nil || !bytes.Equal(got, data[:n]) {
				t.Errorf("%v, %d bytes: Go reads %d bytes, %v", order, n, len(got), err)
			}
		}
	}
}

func TestLZW(t *testing.T) {
	t.Parallel()
	r := rand.New(rand.NewSource(3))
	var in, want bytes.Buffer
	put := func(order lzw.Order, width int, data []byte) {
		in.WriteByte("LM"[order])
		in.Write([]byte{'0' + byte(width), byte(len(data) >> 16), byte(len(data) >> 8), byte(len(data))})
		in.Write(data)
		// What Go says of broken data can come after a part of it.
		out, err := io.ReadAll(lzw.NewReader(bytes.NewReader(data), order, width))
		if err != nil {
			fmt.Fprint(&want, "bad\n--\n")
		} else {
			fmt.Fprintf(&want, "ok %s\n--\n", out)
		}
	}
	for _, order := range []lzw.Order{lzw.LSB, lzw.MSB} {
		for width := 2; width <= 8; width++ {
			for _, n := range []int{0, 1, 2, 300, 5000, 60000} {
				data := make([]byte, n)
				few := 1 + r.Intn(1<<width)
				for i := range data {
					data[i] = byte(r.Intn(few))
					if i > 50 && r.Intn(4) > 0 {
						data[i] = data[i-50]
					}
				}
				var packed bytes.Buffer
				w := lzw.NewWriter(&packed, order, width)
				w.Write(data)
				w.Close()
				b := packed.Bytes()
				put(order, width, b)
				put(order, width, b[:r.Intn(len(b))])
				if len(b) > 4 {
					b[r.Intn(len(b)-2)] ^= 1 << r.Intn(8)
					put(order, width, b)
				}
			}
		}
	}
	alike(t, lzwCode, in.Bytes(), bytes.TrimSuffix(want.Bytes(), []byte("\n")))
}
