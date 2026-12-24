package toolchain

import (
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"testing"
	"unicode"
	"unicode/utf8"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/std"
)

// What follows compares modules with those of Go where their promises leave
// something open, such as a table that others publish.

// numbered runs a function that has no parameters and gives a list of numbers.
func numbered(t *testing.T, code string) []string {
	t.Helper()
	target := tested(t)
	files := map[string]string{"a.sa": code, "spec.sa": "fn results() -> out: List[int]:\n    ensure len(out) >= 0\n"}
	prog, d := frontend.Load(&frontend.Package{Files: files, Std: true}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	program, err := executable(prog, prog.Fn("results"), true, target)
	if err != nil {
		t.Fatal(err)
	}
	exe := filepath.Join(t.TempDir(), "all")
	if err := os.WriteFile(exe, program, 0o755); err != nil {
		t.Fatal(err)
	}
	out, err := output(t, exe)
	if err != nil {
		t.Fatal(err)
	}
	return strings.Fields(out)
}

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
