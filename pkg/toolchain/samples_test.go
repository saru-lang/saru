package toolchain

import (
	"strings"
	"testing"
)

// Where a program is found does not depend on what it does next. macOS tells a timer of a
// program only when it next calls the system, and so blamed that call for the work ahead of
// it. Of what several threads do, each has its part, and one that waits has none.
func TestSamplesAreWhereTheTimeGoes(t *testing.T) {
	hosted(t)
	const work = `fn NAME(rounds: int) -> int:
    require 0 <= rounds <= 1000000000
    ensure 0 <= result < 1000003
    mut sum = 1
    for i in range(rounds):
        invariant 0 <= sum < 1000003
        sum = (sum * 31 + i) % 1000003
    return sum

`
	heavy, light := strings.Replace(work, "NAME", "heavy", 1), strings.Replace(work, "NAME", "light", 1)
	for _, c := range []struct {
		name, code   string
		most         string // of the functions
		least, limit float64
	}{
		{"ahead of calls", "use std::random\n\n" + heavy + `impl run(n: int) -> int:
    mut sum = 0
    for _ in range(20000):
        invariant 0 <= sum <= 2000000
        sum = (sum + heavy(1500) + len(random.generateBytes(8))) % 1000003
    return sum
`, "heavy", 0.6, 1},
		{"beside a thread with less to do", heavy + light + `impl run(n: int) -> int:
    far = spawn heavy(40000000)
    near = light(10000000)
    return max(far.wait(), near)
`, "heavy", 0.65, 0.92},
		{"between pauses", "use std::time\n\n" + heavy + `impl run(n: int) -> int:
    mut sum = 0
    for _ in range(10):
        invariant 0 <= sum <= 2000000
        _ = time.sleep(10 * time.millisecond)
        sum = (sum + heavy(3000000)) % 1000003
    return sum
`, "heavy", 0.9, 1},
	} {
		t.Run(c.name, func(t *testing.T) {
			r, p, err := Perf(write(t, map[string]string{"spec.sa": "fn run(n: int) -> int:\n    ensure true\n", "a.sa": c.code}), "run", []string{"1"}, nil)
			if err != nil || p == nil {
				t.Fatal(err, r)
			}
			if h := p.Functions[0]; h.Function != c.most || h.Share < c.least || h.Share > c.limit || p.Samples < 100 {
				t.Errorf("%d samples, and most in %s: %.2f", p.Samples, h.Function, h.Share)
			}
		})
	}
}
