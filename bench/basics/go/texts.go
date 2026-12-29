package main

import (
	"fmt"
	"math"
	"strconv"
	"strings"
	"unicode/utf8"
)

func lines(s string) uint64 {
	var sizes []uint64
	for line := range strings.Lines(s) {
		sizes = append(sizes, uint64(len(strings.TrimSuffix(line, "\n"))))
	}
	sum := uint64(len(sizes))
	for _, n := range sizes {
		sum = fold(sum, n)
	}
	return sum
}

func makeText(n int) string {
	out := make([]byte, n)
	x, left := uint64(12345), uint64(0)
	for i := range out {
		if x = following(x); left == 0 {
			out[i], left = '\n', 20+x>>58
		} else {
			out[i] = 'a' + byte(x>>60)
			left--
		}
	}
	return string(out)
}

func written(xs []uint64) uint64 {
	var sum uint64
	for _, x := range xs {
		s := strconv.FormatUint(x, 10)
		sum = fold(sum, uint64(len(s)))
		sum = fold(sum, uint64(s[0])+uint64(s[len(s)-1]))
	}
	return sum
}

func read(texts []string) uint64 {
	var sum uint64
	for _, s := range texts {
		x, err := strconv.ParseUint(s, 10, 64)
		if err != nil {
			panic(err)
		}
		sum += x
	}
	return sum
}

func makeDecimals(n int) []string {
	powers := []uint64{1}
	for i := range 19 {
		powers = append(powers, powers[i]*10)
	}
	out := make([]string, n)
	for i := range out {
		size := mix(uint64(i)^0x9e3779b97f4a7c15) % 19
		least := powers[size]
		out[i] = strconv.FormatUint(least+mix(uint64(i))%(powers[size+1]-least), 10)
	}
	return out
}

func pushText(n int) uint64 {
	var s []byte
	var sum uint64
	for i := range n {
		s = append(s, "abcdefgh"...)
		if len(s) == 4096 {
			sum += uint64(s[i&4095])
			s = s[:0]
		}
	}
	return sum ^ uint64(len(s))
}

func join(n int) uint64 {
	parts, gaps := make([]string, 8), make([]string, 64)
	for i := range parts {
		parts[i] = fmt.Sprintf("part%d", i)
	}
	for i := range gaps {
		gaps[i] = fmt.Sprintf(",%d", i)
	}
	sum := uint64(offset)
	for i := range n {
		s := strings.Join(parts, gaps[i&63])
		sum = fold(sum, uint64(len(s)^i))
		for _, c := range []byte(s) {
			sum = fold(sum, uint64(c))
		}
	}
	return sum
}

var needles = []string{
	"struct", "enum", "trait", "service", "layer", "impl", "const", "namespace",
	"match", "while", "return", "break", "continue", "fails", "needs", "provide",
}

func find(s string) uint64 {
	few, fewSum := places(s, needles[:8])
	many, manySum := places(s, needles)
	return fold(fold(fold(fold(offset, few), fewSum), many), manySum)
}

func places(s string, needles []string) (count, sum uint64) {
	for id, needle := range needles {
		for at := 0; ; at += len(needle) {
			i := strings.Index(s[at:], needle)
			if i < 0 {
				break
			}
			at += i
			count++
			sum += mix(uint64(at)<<8 | uint64(id))
		}
	}
	return count, sum
}

func makeSource(n int) string {
	var b strings.Builder
	x, column := uint64(0xfeedfacecafebeef), 0
	for b.Len() < n {
		x = following(x)
		r := x >> 32
		switch kind := r % 128; {
		case kind < 16:
			b.WriteString(needles[kind])
		case kind < 40:
			b.WriteString("alpha_")
			b.WriteByte('0' + byte(r&7))
		case kind < 64:
			b.WriteString("value_x")
			b.WriteByte('a' + byte(r>>3&7))
		case kind < 88:
			b.WriteString("node_id")
		case kind < 104:
			b.WriteString("compute_hash")
		case kind < 116:
			b.WriteString("u64")
		default:
			b.WriteString("0x1a2b")
		}
		if column++; column == 10 {
			b.WriteByte('\n')
			column = 0
		} else {
			b.WriteByte(' ')
		}
	}
	return b.String()[:n]
}

func valid(s []byte, invalid []string) uint64 {
	size := 0
	if utf8.Valid(s) {
		size = len(s)
	}
	var found uint64
	for i, s := range invalid {
		if !utf8.ValidString(s) {
			found |= 1 << i
		}
	}
	return fold(fold(offset, uint64(size)), found)
}

func makeUTF8(n int) []byte {
	out := make([]byte, 0, n)
	x := uint64(0x3141592653589793)
	for len(out)+16 <= n {
		x = following(x)
		r := x >> 32
		for k := range uint64(12) {
			out = append(out, 'a'+byte((r+k*5)%26))
		}
		switch low := byte(r & 31); r % 3 {
		case 0:
			out = append(out, 0xc3, 0xa0+low, 0xc3, 0xa0+byte(r>>5&31))
		case 1:
			out = append(out, 0xe4, 0xb8, 0x80+low, ' ')
		default:
			out = append(out, 0xf0, 0x9f, 0x98, 0x80+low)
		}
	}
	for len(out) < n {
		out = append(out, ' ')
	}
	return out
}

var invalid = []string{
	"ok_prefix_\x80", "ok_prefix_\xc0\xaf", "ok_prefix_\xe0\x80\xaf", "ok_prefix_\xed\xa0\x80",
	"ok_prefix_\xf4\x90\x80\x80", "ok_prefix_\xc3", "ok_prefix_\xf0\x9f\x98", "ok_prefix_\xff",
}

func floats(xs []float64) uint64 {
	var s []byte
	sum := uint64(offset)
	for _, x := range xs {
		s = strconv.AppendFloat(s[:0], x, 'g', -1, 64)
		y, err := strconv.ParseFloat(string(s), 64)
		if err != nil {
			panic(err)
		}
		sum = fold(sum, math.Float64bits(y))
	}
	return sum
}

func makeFloats(n int) []float64 {
	scales := []float64{10, 100, 1000, 10000}
	out := make([]float64, n)
	for i := range out {
		h := mix(uint64(i) + 0x9e3779b97f4a7c15)
		sign, parts := h>>63<<63, h&(1<<52-1)
		switch i & 3 {
		case 0:
			out[i] = math.Copysign(float64(h%1_000_001), float64(int64(h)))
		case 1:
			out[i] = math.Copysign(float64(h%100_000_000)/scales[h>>28&3], float64(int64(h)))
		case 2:
			out[i] = math.Float64frombits(sign | (980+h>>52%41)<<52 | parts)
		default:
			out[i] = math.Float64frombits(sign | (1040+h>>52%51)<<52 | parts)
		}
	}
	return out
}
