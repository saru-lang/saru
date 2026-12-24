package toolchain

import (
	"math"
	"math/big"
	"math/rand"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"testing"
	"unicode"
	"unicode/utf8"
)

// What follows compares modules with those of Go where their promises leave
// something open, such as a table that others publish.

// Each thousand of characters gives one number, and each hundred texts.
const characters = `use std.unicode
use std.unicode.utf8

fn bit(yes: bool) -> u64:
    ensure result <= 1
    return 1 if yes else 0

fn mixed(sum: u64, more: u64) -> u64:
    ensure true
    return (sum * 1099511628211 + more) % 0x10000000000000000

fn textMixed(sum: u64, s: Bytes) -> u64:
    ensure true
    mut out = mixed(sum, len(s))
    for i in range(len(s)):
        out = mixed(out, s[i])
    return out

fn kinds(c: int) -> u64:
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
        mut text: Bytes = []
        mut same = 0
        for c in range(block * 1000 - 1000, block * 1000):
            h = mixed(h, kinds(c))
            if utf8.isChar(c):
                lower = unicode.toLower(c)
                upper = unicode.toUpper(c)
                h = mixed(mixed(mixed(h, lower), upper), unicode.toTitle(c))
                one = utf8.encoded(c)
                text.append(one)
                low = utf8.encoded(lower)
                high = utf8.encoded(upper)
                if unicode.isSameFolded(one, low) and unicode.isSameFolded(high, one):
                    same += 1
        text.push(0xff)
        small = unicode.lowerText(text)
        large = unicode.upperText(text)
        h = textMixed(textMixed(h, small), large)
        out.push(h >> 1)
        out.push(same)
        out.push(1 if unicode.isSameFolded(small, large) else 0)
    return out
`

func TestCharactersAreThoseOfGo(t *testing.T) {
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
		text.WriteByte(0xff)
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

// Each line of the input gives the number of places and a text, and each line
// of the output what Go writes for it with three functions.
const floatTexts = `use std.strconv

impl f(s: Bytes) -> Bytes:
    mut out: Bytes = []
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
                case Err(why):
                    out.push('!')
        out.push('\n')
        start = end + 1 if end < len(s) else end
    return out
`

func TestFloatsAreThoseOfGo(t *testing.T) {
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
	exe := program(t, floatTexts, "fn f(s: Bytes) -> Bytes:\n    ensure true\n", "f")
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
