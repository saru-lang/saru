package toolchain

import (
	"os"
	"strings"
	"testing"
)

// The answers of isKey for three words meet in three places that look alike: 1
// from one way and 0 from the other. What is known of one says nothing of the
// others.
const meetings = `use std::strings

impl isKey(words: List[Word], at: int, key: bytes) -> bool:
    if at < 0 or at >= len(words):
        return false
    match words[at]:
        case Bare(text):
            return strings.toUpper(text) == key
        case _:
            return false

impl f(n: int) -> int:
    last = "asc" if n == 0 else "desc" if n == 1 else "x"
    words = [Bare("key".clone()), Bare("key".clone()), Bare(last.clone())]
    if isKey(words, 0, "KEY") and isKey(words, 1, "KEY"):
        down = isKey(words, 2, "DESC")
        if down or isKey(words, 2, "ASC"):
            return 1
        return 0
    return 2
`

const meetingsSpec = `use std::strings

type Word = Bare(text: bytes) | Other

fn isKey(words: List[Word], at: int, key: bytes) -> bool:
    return 0 <= at < len(words) and words[at] is Bare and strings.toUpper(words[at].text) == key

fn f(n: int) -> int:
    ensure true
`

func TestChoicesThatLookAlike(t *testing.T) {
	t.Parallel()
	exe := program(t, meetings, meetingsSpec, "f")
	for n, want := range map[string]string{"0": "1", "1": "1", "2": "0"} {
		if got, err := output(t, exe, n); err != nil || strings.TrimSpace(got) != want {
			t.Errorf("f(%s) gives %s, %v, not %s", n, got, err, want)
		}
	}
}

// A call compares for itself, so that a choice behind it has to ask again. This
// program needs so many registers and loops that two choices by one condition
// get to both sides of a call.
func TestChoicesAroundACall(t *testing.T) {
	t.Parallel()
	code, err := os.ReadFile("testdata/around_a_call.sa")
	if err != nil {
		t.Fatal(err)
	}
	ran, _, wrong, err := differs(t.TempDir(), string(code), tested(t), nil, [][]int64{{999, -134, 1}})
	if ran != 1 || wrong != "" || err != nil {
		t.Error(ran, wrong, err)
	}
}

// Comparisons of the same two words, once with a sign and once without. The one
// on the right can be below zero, whether it is a number that has to be in a
// range or a difference that wraps around.
const signless = `impl f(n: int) -> int:
    if n > 9:
        return 1
    if n < 0 or n > 9:
        return 2
    return 3

impl g(a: int, b: int) -> int:
    d = a - b
    x: u64 = a
    y: u64 = b
    if d > 5:
        return 1
    if (x - y) % 0x10000000000000000 > 5:
        return 2
    return 3
`

const signlessSpec = `fn f(n: int) -> out: int:
    ensure n > 9 implies out == 1
    ensure n < 0 implies out == 2

fn g(a: int, b: int) -> out: int:
    require 0 <= a < 1000 and 0 <= b < 1000
    ensure a > b + 5 implies out == 1
    ensure a < b implies out == 2
`

func TestChoicesWithAndWithoutASign(t *testing.T) {
	for fn, cases := range map[string]map[string]string{
		"f": {"12": "1", "-594": "2", "-1": "2", "0": "3", "9": "3"},
		"g": {"9 2": "1", "3 900": "2", "0 1": "2", "3 1": "3"},
	} {
		exe := program(t, signless, signlessSpec, fn)
		for in, want := range cases {
			if got, err := output(t, exe, strings.Fields(in)...); err != nil || strings.TrimSpace(got) != want {
				t.Errorf("%s(%s) gives %s, %v, not %s", fn, in, got, err, want)
			}
		}
	}
}
