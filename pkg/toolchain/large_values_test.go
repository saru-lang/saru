package toolchain

import (
	"fmt"
	"strings"
	"testing"
)

func joined(n int, sep string, each func(i int) string) string {
	parts := make([]string, n)
	for i := range parts {
		parts[i] = each(i)
	}
	return strings.Join(parts, sep)
}

// The instructions of a processor reach only so far from where a value or a frame begins.
func TestLargeValuesAndFrames(t *testing.T) {
	t.Parallel()
	const held = 2150
	for name, code := range map[string]string{
		// The numbers of a Block take 5120 bytes, and what is smaller lies behind them.
		"small fields behind many others": "type Cell(" + joined(32, ", ", func(i int) string { return fmt.Sprintf("c%d: int", i) }) + ") implements Clone\n\n" +
			"type Block(" + joined(20, ", ", func(i int) string { return fmt.Sprintf("b%d: Cell", i) }) + `, half: u32, few: u16, small: u8, on: bool, text: bytes, last: f64) implements Clone

fn cell(k: int) -> Cell:
    return Cell(` + joined(32, ", ", func(i int) string { return fmt.Sprintf("k + %d", i) }) + `)

fn block(k: int) -> Block:
    return Block(` + joined(20, ", ", func(i int) string { return fmt.Sprintf("cell(k * %d)", i) }) + `, k * 70000, k * 300, k, k == 3, f"{k}", f64(k) / 2.0)

fn told(b: Block) -> int:
    return b.b0.c1 + b.b19.c31 * 3 + b.half + b.few + b.small + (1 if b.on else 0) + len(b.text) + f64.trunc(b.last * 2.0)

impl f(xs: List[int]) -> List[int]:
    mut out: List[int] = []
    mut kept: List[Block] = []
    for x in xs:
        kept.push(block(x))
    for i in range(len(kept)):
        kept[i].on = not kept[i].on
        kept[i].small = 9 if kept[i].small == 5 else kept[i].small
        kept[i].few = kept[i].few + i
        kept[i].half = kept[i].half + 1
        kept[i].last = kept[i].last + 1.0
        kept[i].b19.c31 = i
        out.push(told(kept[i]))
        out.push(told(kept[i].clone()))
    if len(kept) > 1:
        kept.swap(0, 1)
        out.push(told(kept[0]))
    return out
`,
		// So many are needed at once that a frame has more than 4096 places.
		"a frame of 34 KB": "impl f(xs: List[int]) -> List[int]:\n    if len(xs) < 2:\n        return []\n    a = xs[0]\n    b = xs[1]\n" +
			joined(held, "\n", func(i int) string { return fmt.Sprintf("    v%d = (a * %d ^ b * %d) & 0xffff", i, i+3, i%99+1) }) + "\n" +
			joined(held, "\n", func(i int) string { return fmt.Sprintf("    w%d = f64(a + %d) * f64(b) / 3.0", i, i*7) }) + "\n    mut h = 0\n    mut g = 0.0\n" +
			joined(held, "\n", func(i int) string {
				return fmt.Sprintf("    h = (h * 31 + v%d) %% 1000003\n    g = g / 2.0 + w%d", i*37%held, i*91%held)
			}) + "\n    return [h, f64.trunc(g * 1000.0)]\n",
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			ran, at, wrong, err := differs(t.TempDir(), code, tested(t), nil, [][]int64{{3, 5, 6}, {1, 2}, {}})
			if err != nil {
				t.Fatal(err)
			}
			if wrong != "" || ran < 3 {
				t.Errorf("f(%v), after %d runs: %s", at, ran, wrong)
			}
		})
	}
}
