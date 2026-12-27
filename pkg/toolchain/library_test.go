package toolchain

import (
	"bytes"
	"compress/gzip"
	"compress/zlib"
	_ "embed"
	"fmt"
	"hash/adler32"
	"hash/crc32"
	"hash/crc64"
	"hash/fnv"
	"io"
	"math"
	"math/big"
	"math/rand"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"testing"
	"time"
	"unicode"
	"unicode/utf8"
)

// What follows compares modules with those of Go where their promises leave
// something open, such as a table that others publish.

// Each thousand of characters gives one number, and each hundred texts.
const characters = `use std::unicode

fn bit(yes: bool) -> u64:
    ensure result <= 1
    return 1 if yes else 0

fn mixed(sum: u64, more: u64) -> u64:
    ensure true
    return (sum * 1099511628211 + more) % 0x10000000000000000

fn textMixed(sum: u64, s: bytes) -> u64:
    ensure true
    mut out = mixed(sum, len(s))
    for i in range(len(s)):
        out = mixed(out, s[i])
    return out

fn kinds(c: char) -> u64:
    ensure true
    mut k = bit(unicode.isLetter(c)) + 2 * bit(unicode.isDigit(c)) + 4 * bit(unicode.isNumber(c))
    k += 8 * bit(unicode.isSpace(c)) + 16 * bit(unicode.isLower(c)) + 32 * bit(unicode.isUpper(c))
    k += 64 * bit(unicode.isTitle(c)) + 128 * bit(unicode.isMark(c)) + 256 * bit(unicode.isPunct(c))
    k += 512 * bit(unicode.isSymbol(c)) + 1024 * bit(unicode.isControl(c)) + 2048 * bit(unicode.isPrint(c))
    return k

impl results() -> List[int]:
    mut out: List[int] = []
    for block in range(1115):
        mut h: u64 = 0
        mut text: string = ""
        mut same = 0
        for n in range(block * 1000 - 1000, block * 1000):
            match char.of(n):
                case None: h = mixed(h, 0)
                case Some(c):
                    h = mixed(h, kinds(c))
                    lower = unicode.toLower(c)
                    upper = unicode.toUpper(c)
                    h = mixed(mixed(mixed(h, lower.code), upper.code), unicode.toTitle(c).code)
                    text.push(c)
                    one = c.text()
                    low = lower.text()
                    high = upper.text()
                    if unicode.isSameFolded(one, low) and unicode.isSameFolded(high, one):
                        same += 1
        small = unicode.lowerText(text)
        large = unicode.upperText(text)
        h = textMixed(textMixed(h, small), large)
        out.push(h >> 1)
        out.push(same)
        out.push(1 if unicode.isSameFolded(small, large) else 0)
    return out
`

func TestCharactersAreThoseOfGo(t *testing.T) {
	t.Parallel()
	got := numbered(t, characters)
	mix := func(h, more uint64) uint64 { return h*1099511628211 + more }
	var want []string
	for block := range rune(1115) {
		h, same := uint64(0), 0
		var text strings.Builder
		for c := block*1000 - 1000; c < block*1000; c++ {
			k := uint64(0)
			for i, is := range []func(rune) bool{unicode.IsLetter, unicode.IsDigit, unicode.IsNumber, unicode.IsSpace, unicode.IsLower,
				unicode.IsUpper, unicode.IsTitle, unicode.IsMark, unicode.IsPunct, unicode.IsSymbol, unicode.IsControl, unicode.IsPrint} {
				if is(c) {
					k |= 1 << i
				}
			}
			h = mix(h, k)
			if utf8.ValidRune(c) {
				lower, upper := unicode.ToLower(c), unicode.ToUpper(c)
				h = mix(mix(mix(h, uint64(lower)), uint64(upper)), uint64(unicode.ToTitle(c)))
				text.WriteRune(c)
				if strings.EqualFold(string(c), string(lower)) && strings.EqualFold(string(upper), string(c)) {
					same++
				}
			}
		}
		small, large := strings.ToLower(text.String()), strings.ToUpper(text.String())
		for _, s := range []string{small, large} {
			h = mix(h, uint64(len(s)))
			for i := range len(s) {
				h = mix(h, uint64(s[i]))
			}
		}
		folded := "0"
		if strings.EqualFold(small, large) {
			folded = "1"
		}
		want = append(want, strconv.FormatUint(h>>1, 10), strconv.Itoa(same), folded)
	}
	if len(got) != len(want) {
		t.Fatalf("%d numbers, not %d", len(got), len(want))
	}
	for i := range want {
		if got[i] != want[i] {
			t.Errorf("number %d of the characters from %d is %s, not %s", i%3, (i/3-1)*1000, got[i], want[i])
		}
	}
}

// What Go reads from bytes in quotes are the bytes that were put there, whether they
// are text or not, and every character of a text stays as it is.
func TestQuotedBytesAreReadByGo(t *testing.T) {
	t.Parallel()
	const code = `use std::strconv

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    mut at = 0
    while at < len(s):
        invariant 0 <= at
        decreases len(s) - at
        part = s[at:at + 16]
        line = strconv.quote(part)
        out.append(line)
        out.append("\n" if strconv.unquote(line) == Some(part.clone()) else " is read as something else\n")
        at += 16
    return out
`
	r := rand.New(rand.NewSource(3))
	pool := []string{"a", "\"", "\\", "\n", "\x00", "\x7f", "\u0080", "é", "漢", "\ufffd", "😀", "\U0010ffff", "\xff", "\xc3", "\xe6\xbc", "\xed\xa0\x80", "\xf0\x9f\x98", "\xc0\x80"}
	var in []byte
	for len(in) < 16*4000 {
		in = append(in, pool[r.Intn(len(pool))]...)
	}
	in = in[:16*4000]
	file := filepath.Join(t.TempDir(), "in")
	if err := os.WriteFile(file, in, 0o644); err != nil {
		t.Fatal(err)
	}
	out, err := output(t, program(t, code, "fn f(s: bytes) -> bytes:\n    ensure true\n", "f"), file)
	if err != nil {
		t.Fatal(err)
	}
	lines := strings.Split(strings.TrimSuffix(out, "\n"), "\n")
	if len(lines) != 4000 {
		t.Fatalf("%d lines, not 4000", len(lines))
	}
	for i, line := range lines {
		part := string(in[16*i : 16*i+16])
		if got, err := strconv.Unquote(line); err != nil || got != part || !utf8.ValidString(line) {
			t.Fatalf("%q is written as %s", part, line)
		}
		for _, c := range part {
			if c > 0x7f && c != utf8.RuneError && !strings.ContainsRune(line, c) {
				t.Fatalf("%q is written as %s, without %c", part, line, c)
			}
		}
	}
}

// Each line of the input gives the number of places and a text, and each line
// of the output what Go writes for it with three functions.
const floatTexts = `use std::strconv

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    mut start = 0
    while start < len(s):
        invariant 0 <= start <= len(s)
        decreases len(s) - start
        mut end = start
        while end < len(s) and s[end] != '\n':
            invariant start <= end <= len(s)
            decreases len(s) - end
            end += 1
        if end - start > 2:
            places = (s[start] % 16) * 16 + s[start + 1] % 16
            match strconv.parseFloat(s[start + 2:end]):
                case Ok(x):
                    strconv.appendFloat(mut out, x)
                    out.push(' ')
                    fixed = strconv.formatFixed(x, places)
                    out.append(fixed)
                    out.push(' ')
                    exponent = strconv.formatExponent(x, places)
                    out.append(exponent)
                case Err(_):
                    out.push('!')
        out.push('\n')
        start = end + 1 if end < len(s) else end
    return out
`

func TestFloatsAreThoseOfGo(t *testing.T) {
	t.Parallel()
	r := rand.New(rand.NewSource(1))
	texts := []string{"0", "-0", "5e-324", "2e-324", "3e-324", "1.7976931348623157e308", "1.7976931348623159e308", "1e400", "1e-400",
		"2.2250738585072014e-308", "2.2250738585072011e-308", "9007199254740993", "9007199254740993.00000000000000000000000001",
		"1e21", "999999999999999900000", "0.000001", "0.00000099999", ".5", "5.", "0.5", "1.5", "2.5", "1e23", "8.5e22", "x", "1e", "--1", "Inf", "-Inf", "NaN"}
	for range 20000 {
		x := math.Float64frombits(r.Uint64())
		if math.IsNaN(x) || math.IsInf(x, 0) {
			continue
		}
		texts = append(texts, strconv.FormatFloat(x, 'e', r.Intn(20), 64), strconv.FormatFloat(x, 'g', -1, 64),
			strconv.FormatInt(r.Int63n(1e6), 10)+"."+strconv.Itoa(r.Intn(1000)))
	}
	for range 300 { // halfway between two floats, and a little more or less
		x := math.Float64frombits(uint64(r.Int63n(0x7fe0000000000000)))
		half, exact := new(big.Float).SetPrec(2000), new(big.Float).SetPrec(2000)
		half.Add(exact.SetFloat64(x), new(big.Float).SetFloat64(math.Nextafter(x, math.Inf(1)))).Quo(half, big.NewFloat(2))
		s := half.Text('e', 800)
		texts = append(texts, s, s[:strings.Index(s, "e")]+"1"+s[strings.Index(s, "e"):])
	}
	var in strings.Builder
	var want []string
	for i, s := range texts {
		places := i % 40
		in.WriteString(string([]byte{byte('0' + places/16), byte('@' + places%16)}) + s + "\n")
		x, err := strconv.ParseFloat(s, 64)
		if err != nil {
			want = append(want, "!")
			continue
		}
		word := func(s string) string { return strings.TrimPrefix(s, "+") }
		short := strconv.FormatFloat(x, 'f', -1, 64)
		if size := math.Abs(x); size != 0 && !math.IsInf(x, 0) && (size < 1e-6 || size >= 1e21) {
			short = strconv.FormatFloat(x, 'e', -1, 64)
		}
		want = append(want, word(short)+" "+word(strconv.FormatFloat(x, 'f', places, 64))+" "+word(strconv.FormatFloat(x, 'e', places, 64)))
	}
	file := filepath.Join(t.TempDir(), "in")
	if err := os.WriteFile(file, []byte(in.String()), 0o644); err != nil {
		t.Fatal(err)
	}
	exe := program(t, floatTexts, "fn f(s: bytes) -> bytes:\n    ensure true\n", "f")
	out, err := output(t, exe, file)
	if err != nil {
		t.Fatal(err)
	}
	got, bad := strings.Split(out, "\n"), 0
	for i := range want {
		if i >= len(got) || got[i] != want[i] {
			if bad++; bad > 5 {
				break
			}
			t.Errorf("%.60q gives %.200q, not %.200q", texts[i], got[min(i, len(got)-1)], want[i])
		}
	}
}

// functions names those of math, with how many units in the last place they may
// be away from the exact value. Those that have no error are compared with Go.
// The others of Go are less exact, so testdata/math.txt says what is right.
var functions = []struct {
	name string
	near uint64
	one  func(x float64) float64
	two  func(x, y float64) float64
}{
	{"trunc", 0, math.Trunc, nil}, {"round", 0, math.Round, nil}, {"roundToEven", 0, math.RoundToEven, nil},
	{"mod", 0, nil, math.Mod}, {"remainder", 0, nil, math.Remainder}, {"nextAfter", 0, nil, math.Nextafter},
	{name: "exp", near: 2}, {name: "exp2", near: 2}, {name: "expm1", near: 2}, {name: "log", near: 2},
	{name: "log2", near: 2}, {name: "log10", near: 2}, {name: "log1p", near: 2}, {name: "cbrt", near: 2},
	{name: "sin", near: 2}, {name: "cos", near: 2}, {name: "tan", near: 2}, {name: "asin", near: 2},
	{name: "acos", near: 2}, {name: "atan", near: 2}, {name: "sinh", near: 2}, {name: "cosh", near: 2},
	{name: "tanh", near: 2}, {name: "asinh", near: 2}, {name: "acosh", near: 2}, {name: "atanh", near: 2},
	{name: "gamma", near: 6}, {name: "logGamma", near: 3}, {name: "erf", near: 2}, {name: "erfc", near: 4},
	{name: "pow", near: 2}, {name: "hypot", near: 2}, {name: "atan2", near: 2},
}

//go:embed testdata/math.txt
var exact string

// Two numbers stand on each line of the input. Each gives a line with the bits
// of all results.
func TestMathIsThatOfGo(t *testing.T) {
	t.Parallel()
	var code strings.Builder
	code.WriteString(`use std::math
use std::strconv

fn number(s: bytes) -> f64:
    match strconv.parseFloat(s):
        case Ok(x):
            return x
        case Err(_):
            return 0.0

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    mut start = 0
    mut x = 0.0e+00
    mut second = false
    for end in range(len(s)):
        invariant 0 <= start <= end
        if s[end] == '\n':
            now = number(s[start:end])
            start = end + 1
            if second:
                each(mut out, x, now)
            second = not second
            x = now
    return out

fn put(mut out: bytes, x: f64):
    bits = f64.bits(x)
    for i in range(16):
        digit = (bits >> 60 - 4 * i) % 16
        out.push('0' + digit if digit < 10 else 'a' + digit - 10)
    out.push(' ')

fn each(mut out: bytes, x: f64, y: f64):
`)
	for _, f := range functions {
		if f.two == nil && !strings.Contains(" pow hypot atan2 ", " "+f.name+" ") {
			code.WriteString("    put(mut out, math." + f.name + "(x))\n")
		} else {
			code.WriteString("    put(mut out, math." + f.name + "(x, y))\n")
		}
	}
	code.WriteString("    out.push('\\n')\n")

	r := rand.New(rand.NewSource(1))
	edges := []float64{0, math.Copysign(0, -1), 0.5, 1, -1, 1.5, 2.5, -2.5, 3, 1e-300, 1e300, 5e-324, math.MaxFloat64, math.Pi / 2, math.Inf(1), math.Inf(-1), math.NaN()}
	var xs [][2]float64
	for _, x := range edges {
		for _, y := range edges {
			xs = append(xs, [2]float64{x, y})
		}
	}
	for range 5000 {
		xs = append(xs, [2]float64{r.NormFloat64(), r.NormFloat64()}, [2]float64{r.NormFloat64() * 50, r.NormFloat64() * 10},
			[2]float64{math.Float64frombits(r.Uint64()), math.Float64frombits(r.Uint64())}, [2]float64{r.Float64(), r.Float64() * 1e6})
	}
	tried := len(xs)
	type value struct {
		name string
		want float64
	}
	var values []value
	for line := range strings.Lines(exact) {
		var v value
		var x [2]float64
		if _, err := fmt.Sscan(line, &v.name, &x[0], &x[1], &v.want); err != nil {
			t.Fatal(err)
		}
		values, xs = append(values, v), append(xs, x)
	}
	var in strings.Builder
	for _, x := range xs {
		for _, x := range x {
			in.WriteString(strings.TrimPrefix(strconv.FormatFloat(x, 'g', -1, 64), "+") + "\n")
		}
	}
	file := filepath.Join(t.TempDir(), "in")
	if err := os.WriteFile(file, []byte(in.String()), 0o644); err != nil {
		t.Fatal(err)
	}
	exe := program(t, code.String(), "fn f(s: bytes) -> bytes:\n    ensure true\n", "f")
	out, err := output(t, exe, file)
	if err != nil {
		t.Fatal(err)
	}
	lines, bad := strings.Split(out, "\n"), 0
	if len(lines) != len(xs)+1 {
		t.Fatalf("%d lines, not %d", len(lines), len(xs)+1)
	}
	for i, x := range xs {
		for k, word := range strings.Fields(lines[i]) {
			f := functions[k]
			var want float64
			switch {
			case i >= tried && values[i-tried].name == f.name:
				want = values[i-tried].want
			case i >= tried:
				continue
			case f.one != nil:
				want = f.one(x[0])
			case f.two != nil:
				want = f.two(x[0], x[1])
			default:
				continue
			}
			bits, err := strconv.ParseUint(word, 16, 64)
			if err != nil {
				t.Fatal(err)
			}
			got, need := bits, math.Float64bits(want)
			if off := max(got, need) - min(got, need); off > f.near && !(math.IsNaN(want) && math.IsNaN(math.Float64frombits(got))) {
				if bad++; bad > 20 {
					t.FailNow()
				}
				t.Errorf("%s(%v, %v) is %v, not %v", f.name, x[0], x[1], math.Float64frombits(got), want)
			}
		}
	}
}

const sums = `use std::hash::adler32
use std::hash::crc32
use std::hash::crc64
use std::hash::fnv
use std::strconv

fn put(mut out: bytes, n: int):
    strconv.appendInt(mut out, n)
    out.push(' ')

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    mut size = 0
    while size <= len(s):
        invariant 0 <= size
        decreases len(s) + 1 - size
        part = s[:size]
        put(mut out, crc32.sum(part))
        put(mut out, crc32.update(0, crc32.castagnoli, part))
        put(mut out, crc32.update(0, 0xeb31d82e, part))
        put(mut out, adler32.sum(part))
        put(mut out, fnv.sum32(part))
        iso = crc64.update(0, crc64.iso, part)
        put(mut out, iso >> 32)
        put(mut out, iso % 0x100000000)
        ecma = crc64.update(0, crc64.ecma, part)
        put(mut out, ecma >> 32)
        put(mut out, ecma % 0x100000000)
        long = fnv.sum64(part)
        put(mut out, long >> 32)
        put(mut out, long % 0x100000000)
        out.push('\n')
        size += 1 + size // 8
    return out
`

func TestSumsAreThoseOfGo(t *testing.T) {
	t.Parallel()
	data := make([]byte, 100000)
	rand.New(rand.NewSource(1)).Read(data)
	copy(data[20000:40000], bytes.Repeat([]byte{0xff}, 20000)) // the largest sums
	file := filepath.Join(t.TempDir(), "in")
	if err := os.WriteFile(file, data, 0o644); err != nil {
		t.Fatal(err)
	}
	out, err := output(t, program(t, sums, "fn f(s: bytes) -> bytes:\n    ensure true\n", "f"), file)
	if err != nil {
		t.Fatal(err)
	}
	lines, n := strings.Split(out, "\n"), 0
	for size := 0; size <= len(data); size += 1 + size/8 {
		part := data[:size]
		iso, ecma := crc64.Checksum(part, crc64.MakeTable(crc64.ISO)), crc64.Checksum(part, crc64.MakeTable(crc64.ECMA))
		small, large := fnv.New32a(), fnv.New64a()
		small.Write(part)
		large.Write(part)
		want := fmt.Sprintln(crc32.ChecksumIEEE(part), crc32.Checksum(part, crc32.MakeTable(crc32.Castagnoli)), crc32.Checksum(part, crc32.MakeTable(crc32.Koopman)),
			adler32.Checksum(part), small.Sum32(), iso>>32, iso&0xffffffff, ecma>>32, ecma&0xffffffff, large.Sum64()>>32, large.Sum64()&0xffffffff)
		if n >= len(lines) || strings.TrimSpace(lines[n]) != strings.TrimSpace(want) {
			t.Fatalf("%d bytes give %s, not %s", size, lines[min(n, len(lines)-1)], want)
		}
		n++
	}
}

// The first byte of the input says what to do with the rest.
const archives = `use std::compress::gzip
use std::compress::zlib
use std::io
use std::time

impl f(s: bytes) -> bytes:
    if len(s) == 0:
        return "".clone()
    rest = s[1:]
    if s[0] == 'g':
        return gzip.compress(rest)
    if s[0] == 'n':
        return gzip.compressNamed(gzip.Header("a name", "a comment", time.fromUnix(1000000000, time.second)), rest)
    if s[0] == 'p':
        return inPieces(rest)
    if s[0] == 'z':
        return zlib.compress(rest)
    if s[0] == 'G':
        match take gzip.decompress(rest, 1000000):
            case Ok(data):
                return data
            case Err(_):
                return "failed".clone()
    match take zlib.decompress(rest, 1000000):
        case Ok(whole):
            mut out = whole
            return out.data.replace([])
        case Err(_):
            return "failed".clone()

# All of s in pieces of any length, and then the first of it again as a member of its
# own.
fn inPieces(s: bytes) -> bytes:
    ensure true
    mut p = gzip.Writer[io.Buffer].new(io.Buffer.new())
    mut at = 0
    mut n = 1
    while at < len(s):
        invariant 0 <= at <= len(s) and 0 < n < 10000000
        decreases len(s) - at
        end = at + n if n < len(s) - at else len(s)
        _ = p.write(s[at:end])
        at = end
        n = n * 7 % 1500007 + 1
    _ = p.close()
    if len(s) > 5:
        _ = p.write(s[:5])
        _ = p.close()
    mut out: bytes = []
    size = p.inner().len()
    if size > 0:
        _ = p.inner().readAt(mut out, size, 0)
    return out
`

func TestArchivesAreThoseOfGo(t *testing.T) {
	t.Parallel()
	exe, dir := program(t, archives, "fn f(s: bytes) -> bytes:\n    ensure true\n", "f"), t.TempDir()
	run := func(what byte, data []byte) []byte {
		t.Helper()
		file := filepath.Join(dir, "in")
		if err := os.WriteFile(file, append([]byte{what}, data...), 0o644); err != nil {
			t.Fatal(err)
		}
		out, err := output(t, exe, file)
		if err != nil {
			t.Fatal(err)
		}
		return []byte(strings.TrimSuffix(out, "\n"))
	}
	packed := func(name string, data []byte) []byte {
		var b bytes.Buffer
		w := gzip.NewWriter(&b)
		w.Name = name
		w.Write(data)
		w.Close()
		return b.Bytes()
	}
	r := rand.New(rand.NewSource(1))
	noise := make([]byte, 70000)
	r.Read(noise)
	words := strings.Fields("a compiler proves that what is written comes back as it was before")
	var text []byte
	for len(text) < 300000 {
		text = append(append(text, words[r.Intn(len(words))]...), ' ')
	}
	for _, data := range [][]byte{{}, {7}, []byte("hello hello hello hello"), noise, text, bytes.Repeat([]byte{0}, 200000)} {
		for _, what := range []byte("gn") {
			g, err := gzip.NewReader(bytes.NewReader(run(what, data)))
			if err != nil {
				t.Fatal(err)
			}
			if got, err := io.ReadAll(g); err != nil || !bytes.Equal(got, data) || what == 'n' && (g.Name != "a name" || g.Comment != "a comment" || g.ModTime.Unix() != 1000000000) {
				t.Errorf("Go reads something else from %d bytes, %v", len(data), err)
			}
		}
		z, err := zlib.NewReader(bytes.NewReader(run('z', data)))
		if err != nil {
			t.Fatal(err)
		}
		if got, err := io.ReadAll(z); err != nil || !bytes.Equal(got, data) {
			t.Errorf("Go reads something else from zlib of %d bytes, %v", len(data), err)
		}
		var b bytes.Buffer
		w := zlib.NewWriter(&b)
		w.Write(data)
		w.Close()
		if got := run('Z', b.Bytes()); !bytes.Equal(got, bytes.TrimSuffix(data, []byte("\n"))) {
			t.Errorf("zlib of %d bytes gives %d", len(data), len(got))
		}
		if got := run('G', append(packed("x", data), packed("", data)...)); !bytes.Equal(got, slices.Concat(data, data)) {
			t.Errorf("two members of %d bytes give %d", len(data), len(got))
		}
	}
	long := slices.Concat(text, noise, bytes.Repeat(text, 12), noise, bytes.Repeat([]byte{0}, 3000000))
	for _, data := range [][]byte{{}, {7}, text, long[:1<<20], long[:1<<20+1], long} {
		want := data
		if len(data) > 5 {
			want = slices.Concat(data, data[:5])
		}
		g, err := gzip.NewReader(bytes.NewReader(run('p', data)))
		if err != nil {
			t.Fatal(err)
		}
		if got, err := io.ReadAll(g); err != nil || !bytes.Equal(got, want) {
			t.Errorf("Go reads something else from pieces of %d bytes, %v", len(data), err)
		}
	}
	whole := packed("name", []byte("hello hello hello hello"))
	for i := range whole {
		if got := run('G', whole[:i]); string(got) != "failed" {
			t.Errorf("%d bytes of %d give %q", i, len(whole), got)
		}
	}
}

var layouts = []string{"2006-01-02 15:04:05.000 -07:00", "Mon Jan _2 03:04:05PM 2006 -0700", "Monday, 2 January 2006, 3:4:5 pm", "02.01.06 15h04 Z07:00", "2006-002 15h04 Z07:00", "20060102150405.000", "Jan 1 it is", "é2006漢Jan 😀2 à 15h"}

// The same layouts as the library writes them.
var signs = []string{"%Y-%m-%d %H:%M:%S.%3f %:z", "%a %b %e %I:%M:%S%p %Y %z", "%A, %-d %B %Y, %-I:%-M:%-S %P", "%d.%m.%y %Hh%M %:Z", "%Y-%j %Hh%M %:Z", "%Y%m%d%H%M%S.%3f", "%b %-m it is", "é%Y漢%b 😀%-d à %Hh"}
var zones = []string{"Europe/Berlin", "America/New_York", "Asia/Kolkata", "Australia/Lord_Howe", "UTC", "Asia/Shanghai"}
var lengths = []string{"1h15m30.918s", "90m", "-1.5h", "0", "0s", "", "1", "1.5", ".5s", "1.s", "1h-2m", "3ms4h", "+5s", "1d", "s", "-", "1.0009s", "007m"}

// Each line of the output is about one time and one layout, then come the
// clocks of a zone and lengths of time.
func TestTimesAreThoseOfGo(t *testing.T) {
	t.Parallel()
	code := `use std::strconv
use std::time

fn put(mut out: bytes, n: int):
    strconv.appendInt(mut out, n)
    out.push(' ')

impl f(s: bytes) -> bytes:
    layouts: List[string] = [LAYOUTS]
    zones: List[bytes] = [ZONES]
    lengths: List[bytes] = [LENGTHS]
    mut out: bytes = []
    for i in range(6000):
        ms = i % 1000
        t = (i * 7919 * 1000003) % 7000000000 * 1000 + ms - 3000000000000
        m = time.fromUnix(t, time.millisecond).toMoment(time.zero if i % 5 == 0 else (i * 13 % 2800 - 1400) * time.minute)
        layout = layouts[i % len(layouts)].clone()
        if not time.isLayout(layout):
            return "no layout"
        text = m.format(layout)
        out.append(text)
        out.append(" = ")
        match time.parse(text, layout):
            case Some(back):
                put(mut out, back.toTime().toUnix(time.millisecond))
            case None:
                out.append("none ")
        length = (ms * (i - 3000) * time.millisecond).text()
        out.append(length)
        out.push('\n')
    for k in range(len(zones)):
        match time.zone(zones[k]):
            case Err(_):
                out.append("no zone")
            case Ok(z):
                for i in range(400):
                    c = z.changeAt(time.fromUnix(i * 5000000, time.second) + time.millisecond)
                    put(mut out, c.offset // time.minute)
        out.push('\n')
    for k in range(len(lengths)):
        match time.parseDuration(lengths[k]):
            case Some(d):
                put(mut out, d.nanos)
            case None:
                out.append("none")
        out.push('\n')
    return out
`
	list := func(of []string) string { return `"` + strings.Join(of, `", "`) + `"` }
	code = strings.NewReplacer("LAYOUTS", list(signs), "ZONES", list(zones), "LENGTHS", list(lengths)).Replace(code)
	empty := filepath.Join(t.TempDir(), "in")
	if err := os.WriteFile(empty, nil, 0o644); err != nil {
		t.Fatal(err)
	}
	out, err := output(t, program(t, code, "fn f(s: bytes) -> bytes:\n    ensure true\n", "f"), empty)
	if err != nil {
		t.Fatal(err)
	}
	var want []string
	for i := range 6000 {
		ms := int64(i)*7919*1000003%7000000000*1000 + int64(i%1000) - 3000000000000
		offset := 0
		if i%5 != 0 {
			offset = i*13%2800 - 1400
		}
		layout := layouts[i%len(layouts)]
		text := time.UnixMilli(ms).In(time.FixedZone("", offset*60)).Format(layout)
		back, err := time.Parse(layout, text)
		if err != nil {
			t.Fatal(err)
		}
		if !strings.Contains(layout, "06") { // Go starts at the year 0
			back = back.AddDate(1970, 0, 0)
		}
		q := int64(i%1000) * int64(i-3000)
		want = append(want, fmt.Sprintf("%s = %d %s", text, back.UnixMilli(), time.Duration(q)*time.Millisecond))
	}
	for _, name := range zones {
		z, err := time.LoadLocation(name)
		if err != nil {
			t.Fatal(err)
		}
		line := ""
		for i := range 400 {
			_, offset := time.UnixMilli(int64(i)*5000000000 + 1).In(z).Zone()
			line += fmt.Sprint(offset/60, " ")
		}
		want = append(want, line)
	}
	for _, s := range lengths {
		if d, err := time.ParseDuration(s); err != nil {
			want = append(want, "none")
		} else {
			want = append(want, fmt.Sprint(d.Nanoseconds(), " "))
		}
	}
	bad := 0
	for i, line := range strings.Split(strings.TrimSuffix(out, "\n"), "\n") {
		if i >= len(want) || line != want[i] {
			if bad++; bad < 12 {
				t.Errorf("line %d is %.300q, not %.300q", i, line, want[min(i, len(want)-1)])
			}
		}
	}
}
