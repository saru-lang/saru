package toolchain

import (
	"fmt"
	"math/rand/v2"
	"strings"
	"testing"
	"text/scanner"
)

const scans = `use std::text::scanner
use std::strconv

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    ts = scanner.tokens(s, true)
    for i in range(len(ts)):
        t = ts[i]
        match t.kind:
            case scanner.Name:
                out.append("name")
            case scanner.Integer:
                out.append("whole")
            case scanner.Float:
                out.append("real")
            case scanner.Char:
                out.append("letter")
            case scanner.String:
                out.append("quoted")
            case scanner.RawString:
                out.append("raw")
            case scanner.Comment:
                out.append("comment")
            case scanner.Sign:
                out.append("sign")
            case scanner.End:
                out.append("end")
        out.append(" ")
        out.append(strconv.intText(t.start))
        out.append(" ")
        out.append(strconv.intText(t.end))
        out.append(" ")
        if 0 <= t.start <= len(s):
            p = scanner.position(s, t.start)
            out.append(strconv.intText(p.line))
            out.append(":")
            out.append(strconv.intText(p.column))
        out.append("\n" if t.isValid else " wrong\n")
    return out
`

// A text falls into the tokens that Go sees.
func TestScanner(t *testing.T) {
	t.Parallel()
	r := rand.New(rand.NewPCG(15, 16))
	words := []string{"a", "_b9", "été", "中文", "x1", " ", "\n", "\t", "  ", "0", "7", "42", "1_000", "1__0", "08", "0o17", "0b101", "0b12", "0x1F", "0x", "0x_1",
		"1.5", ".5", "5.", "1e9", "1e", "1e+7", "1E-", "0x1p4", "0x1.8p-2", "0x1.8", "08.5", "1_", "\"q\"", "\"a\\\"b\"", "\"\\\\\"", "'c'", "'\\''", "`r\nw`",
		"// line\n", "/* block */", "/**/", "+", "==", "(", ")", "{", ".", "..", "。", "€", "/", "*", ";"}
	var b strings.Builder
	for range 6000 {
		b.WriteString(words[r.IntN(len(words))])
		if r.IntN(3) == 0 {
			b.WriteByte(' ')
		}
	}
	ends := []string{"\"open", "\"open\\\"", "`open", "/* open", "// last", "'x", "12.", "ab"}
	for _, text := range append(ends, b.String(), "") {
		var s scanner.Scanner
		s.Init(strings.NewReader(text))
		s.Mode = scanner.GoTokens &^ scanner.SkipComments
		wrong := false
		s.Error = func(*scanner.Scanner, string) { wrong = true }
		var want strings.Builder
		for {
			wrong = false
			c := s.Scan()
			if c == scanner.EOF {
				break
			}
			kind, ok := map[rune]string{scanner.Ident: "name", scanner.Int: "whole", scanner.Float: "real", scanner.Char: "letter",
				scanner.String: "quoted", scanner.RawString: "raw", scanner.Comment: "comment"}[c]
			if !ok {
				kind = "sign"
			}
			p := s.Position
			fmt.Fprintf(&want, "%s %d %d %d:%d", kind, p.Offset, p.Offset+len(s.TokenText()), p.Line, p.Column)
			if wrong {
				want.WriteString(" wrong")
			}
			want.WriteByte('\n')
		}
		alike(t, scans, []byte(text), []byte(strings.TrimSuffix(want.String(), "\n")))
	}
}
