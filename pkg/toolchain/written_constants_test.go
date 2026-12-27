package toolchain

import (
	"fmt"
	"math"
	"math/rand"
	"strconv"
	"strings"
	"testing"
)

// numbersToWrite has the ends of the range, the places where a number gets another
// digit, and some of every length.
func numbersToWrite(r *rand.Rand) []int64 {
	out := []int64{0, math.MaxInt64, math.MaxInt64 - 1, math.MinInt64, math.MinInt64 + 1, math.MinInt64 + 2}
	for p := int64(10); ; p *= 10 {
		out = append(out, p, p-1, -p, 1-p)
		if p == 1e18 {
			break
		}
	}
	for range 100 {
		out = append(out, int64(r.Uint64())>>r.Intn(64))
	}
	return out
}

// What a number is in a text is worked out for a constant by the interpreter, which
// gives what the machine code gives.
func TestInterpreterWritesNumbers(t *testing.T) {
	t.Parallel()
	const code = `use std::encoding::json
use std::strconv

impl f(xs: List[int]) -> List[int]:
    mut out: List[int] = []
    mut raw: bytes = []
    for x in xs:
        put(mut out, f"{x} n{x}")
        put(mut out, strconv.formatInt(x, 10))
        put(mut out, strconv.formatInt(x, 16))
        raw.push(x % 256)
        match string.from(raw.clone()):
            case Some(s):
                put(mut out, s)
                for c in s:
                    out.push(c.code)
            case None: out.push(-1)
        if len(raw) == 4:
            raw.clear()
    put(mut out, json.encode(xs))
    return out

fn put(mut out: List[int], s: bytes):
    for c in s:
        out.push(c)
`
	r := rand.New(rand.NewSource(1))
	var inputs [][]int64
	for all := numbersToWrite(r); len(all) > 0; all = all[min(8, len(all)):] {
		inputs = append(inputs, all[:min(8, len(all))])
	}
	for _, s := range []string{"é漢😀", "\xf0\x9f\x98", "\xc0\x80", "\xed\xa0\x80", "\xf4\x90\x80\x80", "\x7f\x80"} {
		var xs []int64
		for i := range len(s) {
			xs = append(xs, int64(s[i]))
		}
		inputs = append(inputs, xs)
	}
	ran, at, wrong, err := differs(t.TempDir(), code, tested(t), nil, inputs)
	if err != nil || wrong != "" {
		t.Fatalf("%v: %s, %v", at, wrong, err)
	}
	if ran != len(inputs) {
		t.Errorf("the interpreter runs %d of %d inputs", ran, len(inputs))
	}
}

// [spec: constants/that-write-numbers]
func TestConstantsThatWriteNumbers(t *testing.T) {
	t.Parallel()
	numbers := numbersToWrite(rand.New(rand.NewSource(2)))
	var in, out strings.Builder
	in.WriteString(`use std::encoding::json

const port = f"port {65535}"
const alone = json.encode(65535)
`)
	out.WriteString("port 65535 65535\n")
	var list, texts, want []string
	for _, n := range numbers {
		x := strconv.FormatInt(n, 10)
		want = append(want, x)
		if n == math.MinInt64 {
			x = "-9223372036854775807 - 1"
		}
		list, texts = append(list, x), append(texts, fmt.Sprintf(`f"{%s}"`, x))
	}
	// The prover gives up on a promise that writes out ten texts with values.
	for i, k := range []int{0, 3, 40, 90, len(numbers) - 3} {
		fmt.Fprintf(&in, "const list%d = json.encode([%s])\nconst texts%d = [%s]\n", i, strings.Join(list[k:k+3], ", "), i, strings.Join(texts[k:k+3], ", "))
		fmt.Fprintf(&out, "[%s]\n%s,\n", strings.Join(want[k:k+3], ","), strings.Join(want[k:k+3], ","))
	}
	in.WriteString("\nimpl run(n: int) -> bytes:\n    mut out: bytes = []\n    out.append(f\"{port} {alone}\\n\")\n")
	for i := range 5 {
		fmt.Fprintf(&in, "    out.append(f\"{list%d}\\n\")\n    for s in texts%d:\n        out.append(f\"{s},\")\n    out.append(\"\\n\")\n", i, i)
	}
	in.WriteString("    return out\n")
	runsAlike(t, "fn run(n: int) -> bytes:\n    ensure true\n", in.String(), out.String())
}
