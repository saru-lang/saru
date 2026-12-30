package toolchain

import (
	"fmt"
	"strings"
	"testing"
)

// A type with more cases than a byte can number keeps the case of each value, wherever that is
// stored, and with it what the value owns.
func TestManyCases(t *testing.T) {
	t.Parallel()
	const cases = 300
	kind := func(i int) int { return i % 5 }
	var typ, made, told strings.Builder
	for i := range cases {
		if i > 0 {
			typ.WriteString(" | ")
		}
		switch kind(i) {
		case 1:
			fmt.Fprintf(&typ, "C%d(n: int)", i)
			fmt.Fprintf(&made, "        case %d: return C%d(k * 2)\n", i, i)
			fmt.Fprintf(&told, "        case C%d(n): return %d + n\n", i, i)
		case 2:
			fmt.Fprintf(&typ, "C%d(text: bytes, small: u8)", i)
			fmt.Fprintf(&made, "        case %d: return C%d(f\"{k}\", k & 255)\n", i, i)
			fmt.Fprintf(&told, "        case C%d(text, small): return %d + len(text) * 1000 + small\n", i, i)
		default:
			fmt.Fprintf(&typ, "C%d", i)
			fmt.Fprintf(&made, "        case %d: return C%d\n", i, i)
			fmt.Fprintf(&told, "        case C%d: return %d\n", i, i)
		}
	}
	code := "type Many = " + typ.String() + ` implements Clone

type Two(first: Many, on: bool, second: Many) implements Clone

fn made(k: int) -> Many:
    match k:
` + made.String() + `        case _: return C0

fn told(x: Many) -> int:
    match x:
` + told.String() + `
impl f(xs: List[int]) -> List[int]:
    mut kept: List[Many] = []
    mut twos: List[Two] = []
    mut seen: Map[Many, int] = Map.new()
    mut out: List[int] = []
    for x in xs:
        kept.push(made(x))
        twos.push(Two(made(x), x > 200, made(x + 1)))
        seen.put(made(x), x)
    for i, x in kept:
        out.push(told(x))
        out.push(told(kept[len(kept) - 1 - i].clone()))
        out.push(1 if x is C257 else 0)
        out.push(1 if x == made(299 if x is C299 else 3) else 0)
        out.push(seen.getOr(x, -1))
    for two in twos:
        out.push(told(two.first) * 7 + told(two.second) + (1 if two.on else 0))
    if len(kept) > 2:
        kept.swap(0, 1)
        kept[2] = made(258)
        x = kept.pop()
        out.push(told(x) + told(kept[0]) + told(kept[1]))
    return out
`
	inputs := [][]int64{{0, 1, 2, 255, 256, 257, 258, 299}, {299, 256}, {2, 252, 257, 3, 262, 297, 296}, {}}
	for _, without := range [][]string{nil, {"thread", "selects", "vectorize"}} {
		ran, at, wrong, err := differs(t.TempDir(), code, tested(t), without, inputs)
		if err != nil {
			t.Fatal(err)
		}
		if wrong != "" || ran < len(inputs) {
			t.Errorf("without %v, f(%v), after %d runs: %s", without, at, ran, wrong)
		}
	}
}
