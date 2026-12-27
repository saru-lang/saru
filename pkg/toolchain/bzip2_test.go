package toolchain

import (
	"bytes"
	"compress/bzip2"
	"io"
	"math/rand"
	"os/exec"
	"testing"
)

const bzip2Code = `use std::compress::bzip2

# Each case is the length of what follows.
impl f(s: bytes) -> bytes:
    mut out: bytes = []
    mut at = 0
    while at + 3 <= len(s):
        invariant 0 <= at <= len(s)
        decreases len(s) - at
        n = s[at] * 65536 + s[at + 1] * 256 + s[at + 2]
        start = at + 3
        if n < 0 or n > len(s) - start:
            break
        whole = bzip2.decompress(s[start:start + n], 2000000)
        match move whole:
            case Ok(data):
                out.append("ok ")
                out.append(data)
            case Err(_):
                out.append("bad")
        out.append("\n--\n")
        at = start + n
    return out
`

func TestBzip2(t *testing.T) {
	t.Parallel()
	tool, err := exec.LookPath("bzip2")
	if err != nil {
		t.Skip("there is no bzip2 to make files with")
	}
	r := rand.New(rand.NewSource(5))
	noise, words := make([]byte, 150000), make([]byte, 0, 400000)
	r.Read(noise)
	for len(words) < cap(words)-10 {
		words = append(words, []string{"the ", "a ", "row ", "of ", "bits\n", "aaaaaaaa"}[r.Intn(6)]...)
	}
	var packed [][]byte
	for _, data := range [][]byte{nil, []byte("a"), []byte("aaaa"), noise, words, make([]byte, 1000000), bytes.Repeat([]byte("ab"), 99990)} {
		for _, level := range []string{"-1", "-9"} {
			c := exec.Command(tool, "-c", level)
			c.Stdin = bytes.NewReader(data)
			out, err := c.Output()
			if err != nil {
				t.Fatal(err)
			}
			packed = append(packed, out)
		}
	}
	packed = append(packed, append(bytes.Clone(packed[3]), packed[8]...)) // two streams
	for range 60 {
		whole := bytes.Clone(packed[r.Intn(4)])
		if r.Intn(2) == 0 {
			whole = whole[:r.Intn(len(whole))]
		} else {
			whole[r.Intn(len(whole))] ^= 1 << r.Intn(8)
		}
		packed = append(packed, whole)
	}
	var in, want bytes.Buffer
	for _, p := range packed {
		in.Write([]byte{byte(len(p) >> 16), byte(len(p) >> 8), byte(len(p))})
		in.Write(p)
		if data, err := io.ReadAll(bzip2.NewReader(bytes.NewReader(p))); err != nil || len(p) == 0 {
			want.WriteString("bad")
		} else {
			want.WriteString("ok " + string(data))
		}
		want.WriteString("\n--\n")
	}
	alike(t, bzip2Code, in.Bytes(), bytes.TrimSuffix(want.Bytes(), []byte("\n")))
}
