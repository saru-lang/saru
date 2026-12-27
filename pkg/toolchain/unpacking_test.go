package toolchain

import (
	"bytes"
	"compress/gzip"
	"io"
	"math/rand/v2"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// The first byte says how much the reader gives at once, and the second how much
// is asked for. What follows is the file. Every other call of the reader fails, and
// is made again.
const unpacker = `use std::compress::gzip
use std::errors
use std::io

type Drip(data: bytes, at: int, each: int, fails: bool) implements io.Reader:
    fn hasGiven(self, was: Drip, did: List[effects.Effect], got: bytes) -> bool:
        return self.data == was.data and self.each == was.each and did == [] and self.at == was.at + len(got)
            and (got == "" or 0 <= was.at and self.at <= len(self.data) and self.data[was.at:self.at] == got)

    fn isOver(self, did: List[effects.Effect]) -> bool:
        return self.at < 0 or self.at >= len(self.data) or self.each <= 0

    fn read(mut self, mut into: bytes, most: int) -> Result[int, errors.Problem]:
        if self.fails:
            self.fails = false
            return Err(errors.TimedOut)
        self.fails = true
        mut n = len(self.data) - self.at
        if self.at < 0 or n <= 0 or self.each <= 0:
            return Ok(0)
        if n > most:
            n = most
        if n > self.each:
            n = self.each
        into.append(self.data[self.at:self.at + n])
        self.at = self.at + n
        return Ok(n)

    proof gaveNone(self):
        pass

    proof gaveMore(self, was: Drip, now: Drip, a: List[effects.Effect], x: bytes, b: List[effects.Effect], y: bytes):
        pass

    proof overAfter(self, a: List[effects.Effect], b: List[effects.Effect]):
        pass

impl f(s: bytes) -> bytes:
    if len(s) < 2:
        return []
    each = s[0] * s[0] + 1
    most = s[1] * s[1] + 1
    mut r = gzip.Reader[Drip].new(Drip(s[2:].clone(), 0, each, true))
    mut out: bytes = []
    while true:
        match r.read(mut out, most):
            case Ok(n):
                if n == 0:
                    out.append(" whole")
                    return out
            case Err(why):
                if not why is TimedOut:
                    out.append(" cut" if why is Truncated else " garbled")
                    return out
`

func TestFilesOfGzipInPieces(t *testing.T) {
	t.Parallel()
	exe := program(t, unpacker, bytesToBytes, "f")
	r := rand.New(rand.NewPCG(9, 10))
	text := func(n int) []byte {
		var b bytes.Buffer
		for b.Len() < n {
			switch r.IntN(12) {
			case 0:
				for range r.IntN(400) {
					b.WriteByte(byte(r.Uint32()))
				}
			case 1:
				b.WriteString(strings.Repeat("ab", r.IntN(300)))
			default:
				b.WriteString([]string{"there ", "is ", "nothing ", "between ", "them\n"}[r.IntN(5)])
			}
		}
		return b.Bytes()
	}
	here := t.TempDir()
	for i := range 60 {
		var file bytes.Buffer
		for range r.IntN(3) + 1 {
			w, _ := gzip.NewWriterLevel(&file, []int{0, 1, 6, 9, gzip.HuffmanOnly}[r.IntN(5)])
			if r.IntN(2) == 0 {
				w.Name, w.Comment, w.Extra = "a name", "and more", []byte{1, 2, 3}
			}
			part := text([]int{0, 10, 3000, 200000}[r.IntN(4)])
			for len(part) > 0 {
				n := min(len(part), 1+r.IntN(90000))
				w.Write(part[:n])
				if part = part[n:]; r.IntN(3) == 0 {
					w.Flush()
				}
			}
			w.Close()
		}
		data := file.Bytes()
		if i%3 == 1 {
			data = data[:r.IntN(len(data))]
		} else if i%3 == 2 {
			data[r.IntN(len(data))] ^= 1 << r.IntN(8)
		}
		var want []byte
		in, err := gzip.NewReader(bytes.NewReader(data))
		if err == nil {
			want, err = io.ReadAll(in)
		}
		each, most := byte(r.IntN(256)), byte(r.IntN(256))
		if len(data) < 5000 && i%2 == 0 {
			each = 0
		}
		name := filepath.Join(here, "in")
		if err := os.WriteFile(name, append([]byte{each, most}, data...), 0o600); err != nil {
			t.Fatal(err)
		}
		out, bad := output(t, exe, name)
		if bad != nil {
			t.Fatal(bad)
		}
		got, ended := out, ""
		if at := strings.LastIndexByte(out, ' '); at >= 0 {
			got, ended = out[:at], strings.TrimSpace(out[at:])
		}
		switch {
		case err == nil && (ended != "whole" || got != string(want)):
			t.Errorf("%d: %d of %d bytes came: %s", i, len(got), len(want), ended)
		case err != nil && ended == "whole":
			t.Errorf("%d: Go says %v", i, err)
		case i%3 == 1 && len(data) > 0 && ended != "cut" && err != nil:
			t.Errorf("%d: a file that is cut is %s", i, ended)
		}
	}
}
