package toolchain

import (
	"math"
	"strconv"
	"strings"
	"testing"
)

const spreads = `use std::random::seeded

fn place(mut counts: List[int], x: f64):
    mut at = 0
    while at < 9 and x > -2.0 + 0.5 * f64(at):
        invariant 0 <= at <= 9
        decreases 9 - at
        at += 1
    if at < len(counts) and counts[at] < 1000000000:
        counts[at] += 1

impl f(n: int) -> List[int]:
    mut r = seeded.Generator.new(7, 11)
    mut a = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    mut b = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    mut c = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    words = seeded.Zipf.new(1.5, 2.0, 9)
    for _ in range(n):
        x = r.normal()
        place(mut a, x)
        y = r.exponential()
        place(mut b, y)
        k = words.next(mut r)
        if k < len(c) and c[k] < 1000000000:
            c[k] += 1
    a.append(b)
    a.append(c)
    return a
`

// The numbers fall where the formulas of the three spreads say.
func TestSpreads(t *testing.T) {
	t.Parallel()
	const n = 1_000_000
	exe := program(t, spreads, "fn f(n: int) -> List[int]:\n    ensure true\n", "f")
	out, err := output(t, exe, strconv.Itoa(n))
	if err != nil {
		t.Fatal(out, err)
	}
	var want []float64
	shares := func(below func(x float64) float64) {
		last := 0.0
		for i := range 9 {
			now := below(-2 + 0.5*float64(i))
			want, last = append(want, now-last), now
		}
		want = append(want, 1-last)
	}
	shares(func(x float64) float64 { return math.Erfc(-x/math.Sqrt2) / 2 })
	shares(func(x float64) float64 { return 1 - math.Exp(-max(x, 0)) })
	all := 0.0
	for k := range 10 {
		all += math.Pow(2+float64(k), -1.5)
	}
	for k := range 10 {
		want = append(want, math.Pow(2+float64(k), -1.5)/all)
	}
	got := strings.FieldsFunc(out, func(r rune) bool { return r < '0' || r > '9' })
	if len(got) != len(want) {
		t.Fatal(out)
	}
	for i, share := range want {
		k, _ := strconv.Atoi(got[i])
		if off := math.Abs(float64(k) - n*share); off > 5*math.Sqrt(n*share*(1-share)) {
			t.Errorf("place %d: %d, not about %.0f", i, k, n*share)
		}
	}
}
