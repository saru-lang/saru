package toolchain

import (
	"bytes"
	"encoding/json/jsontext"
	"errors"
	"io"
	"math/rand/v2"
	"os"
	"path/filepath"
	"regexp"
	"testing"
)

// Reads texts that a zero ends, token by token or in whole values where it can,
// and writes each again. What breaks the rules ends with an exclamation mark.
const jsonTokens = `
use std::encoding::json
use std::encoding::json::jsontext
use std::errors
use std::io

# Gives few bytes at a time, as a slow connection does.
type Drops(data: bytes, at: int, most: int) implements io.Reader:
    fn hasGiven(self, was: Drops, did: List[effects.Effect], got: bytes) -> bool:
        return self.with(at = was.at) == was and did == [] and self.at == was.at + len(got)
            and (got == "" or 0 <= was.at and self.at <= len(self.data) and self.data[was.at:self.at] == got)

    fn isOver(self, did: List[effects.Effect]) -> bool:
        return self.at < 0 or self.at >= len(self.data) or self.most <= 0

impl Drops:
    data: bytes
    at: int
    most: int

    impl read(mut self, mut into: bytes, most: int) -> Result[int, errors.Problem]:
        if self.at < 0 or self.at >= len(self.data) or self.most <= 0:
            return Ok(0)
        left = len(self.data) - self.at
        room = most if most < self.most else self.most
        n = room if room < left else left
        into.append(self.data[self.at:self.at + n])
        self.at += n
        return Ok(n)

    proof gaveNone(self):
        pass

    proof gaveMore(self, was: Drops, now: Drops, a: List[effects.Effect], x: bytes, b: List[effects.Effect], y: bytes):
        pass

    proof overAfter(self, a: List[effects.Effect], b: List[effects.Effect]):
        pass

fn copy(s: bytes, most: int, whole: bool) -> bytes:
    ensure true
    mut from = jsontext.Decoder.new(Drops(s.clone(), 0, most), 1000)
    mut to = jsontext.Encoder.new(io.Buffer.new())
    mut good = true
    mut going = true
    mut left = 100000
    while going and left > 0:
        decreases left
        left -= 1
        if whole:
            match take from.readValue():
                case Ok(v):
                    match take v:
                        case Some(x):
                            r = to.writeValue(x)
                            good = good and r is Ok
                        case None:
                            going = false
                case Err(_):
                    good = false
                    going = false
        else:
            match take from.read():
                case Ok(t):
                    match take t:
                        case Some(x):
                            r = to.write(x)
                            good = good and r is Ok
                        case None:
                            going = false
                case Err(_):
                    good = false
                    going = false
    if not good:
        return "!\n".clone()
    _ = to.flush()
    mut out: bytes = []
    _ = to.to.read(mut out, 100000)
    return out

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    mut start = 0
    for i in range(len(s)):
        invariant 0 <= start <= i
        if s[i] == 0:
            out.append(copy(s[start:i], 1, false))
            out.append(copy(s[start:i], 7, false))
            out.append(copy(s[start:i], 100000, true))
            start = i + 1
    return out
`

// glued finds words and numbers that nothing separates. Go takes 01 for a 0 and
// a 1, and here that is an error.
var glued = regexp.MustCompile(`(null|true)[-\w]|\d(-|null|true)|(^|[^.\w])0\d|\.\d+\.`)

// retold does the same with Go's library.
func retold(s []byte) []byte {
	if glued.Match(s) {
		return []byte("!\n")
	}
	var out bytes.Buffer
	some := jsontext.Options(jsontext.AllowDuplicateNames(true))
	from, to := jsontext.NewDecoder(bytes.NewReader(s), some), jsontext.NewEncoder(&out, some)
	for {
		t, err := from.ReadToken()
		if errors.Is(err, io.EOF) && from.StackDepth() == 0 && !errors.Is(err, io.ErrUnexpectedEOF) {
			return out.Bytes()
		}
		if err != nil || to.WriteToken(t) != nil {
			return []byte("!\n")
		}
	}
}

func TestJSONTokens(t *testing.T) {
	t.Parallel()
	texts := []string{
		"", " ", "null", "true false\n1", `[]`, `{}`, `[[],{}]`, ` { "a" : [ 1 , -2.5e+3 , "x\n\u00e9\ud83d\ude00" ] , "b" : { } } `,
		"[1,]", "[,1]", "[1 2]", `{"a" 1}`, `{"a":1,}`, `{a:1}`, `{1:2}`, `{"a"}`, `{"a":}`, "[1", "[", `{"a":1`, `"abc`, `"a\`, `"a\"`, "]", "}", "[}", "{]",
		"nul", "nulll", "01", "1.", "-", "+1", "1e", ":", ",", "1,2", `"a""b"`, `1"a"`, "\"a\tb\"", `"\q"`, `"\u12"`, "[1]]", `{"a":1}}`,
	}
	words := []string{"[", "]", "{", "}", ",", ":", `"a"`, `"b\\"`, "1", "-0.5", "null", "true", " ", "\n"}
	random := rand.New(rand.NewPCG(1, 2))
	for range 3000 {
		s := ""
		for range random.IntN(9) {
			s += words[random.IntN(len(words))]
		}
		texts = append(texts, s)
	}
	var in, want []byte
	for _, s := range texts {
		in = append(append(in, s...), 0)
		for range 3 {
			want = append(want, retold([]byte(s))...)
		}
	}
	file := filepath.Join(t.TempDir(), "in")
	if err := os.WriteFile(file, in, 0o644); err != nil {
		t.Fatal(err)
	}
	out, err := output(t, program(t, jsonTokens, "fn f(s: bytes) -> bytes:\n    ensure true\n", "f"), file)
	if err != nil {
		t.Fatal(err)
	}
	got, k := []byte(out), 0
	for _, s := range texts {
		one := retold([]byte(s))
		for way := range 3 {
			if !bytes.HasPrefix(got[k:], one) {
				t.Fatalf("%q in way %d: got %.60q, not %q", s, way, got[k:], one)
			}
			k += len(one)
		}
	}
}
