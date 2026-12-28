package toolchain

import (
	"path/filepath"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/std"
)

// A loop reads an element of a list once if all that it writes lies behind that one. Where it
// may write to the element, each round has to read it again. So all of these loops give what
// they give without the pass that moves reads, and only the first ones read less often.
func TestElementsAheadOfWhatALoopWrites(t *testing.T) {
	t.Parallel()
	loops := []struct {
		name, code string
		reads      int // in the loop, for each round
	}{
		{"parts", `    mut at = lo + 1
    for i in range(lo + 1, hi):
        less = xs[i] < xs[lo]
        xs.swap(i, at)
        if less:
            at += 1
`, 2},
		{"onlyThoseBehind", `    for i in range(lo + 1, hi):
        xs[i] = (xs[i] * 3 + xs[lo]) % 200
`, 1},
		{"twoLoops", `    for i in range(lo + 1, hi):
        for j in range(i, hi):
            xs[j] = (xs[j] + xs[lo] * 7) % 200
`, 2}, // the inner loop begins at a counter, of which nothing is known there
		{"fromThePlaceItself", `    for i in range(lo, hi):
        xs[i] = (xs[i] + xs[lo] + 1) % 200
`, 2},
		{"fromBelow", `    mut at = lo - 1
    for i in range(lo + 1, hi):
        xs[at] = (xs[at] + xs[lo] + i) % 200
        at += 1
`, 2},
		{"downwards", `    mut at = hi - 1
    while at >= lo:
        decreases at
        xs[at] = (xs[at] + xs[lo] + 1) % 200
        at -= 1
    at = hi - 1
    while at >= lo:
        decreases at
        xs[at] = (xs[at] + xs[lo] + 1) % 200
        at -= 1
`, 4},
		{"upAndDown", `    mut at = lo + 1
    for i in range(lo + 1, hi):
        xs[at] = (xs[at] + xs[lo] + i) % 200
        if at < i:
            at += 1
        else:
            at -= 1
`, 2},
		{"behindACounterThatMoves", `    mut next = lo + 1
    for k in range(lo, hi - 1):
        for j in range(3):
            xs[next] = (xs[next] + xs[k] + j + 1) % 200
        next = k + 1
`, -1},
		{"filledAgain", `    mut at = lo + 1
    for k in range(lo + 1, hi):
        xs[at] = (xs[at] + xs[lo] + k) % 200
        for j in range(lo, at):
            xs[j] = k
        at += 1
`, -1},
		{"whatEndsTheList", `    for i in range(lo + 1, hi):
        xs[i] = (xs[i] + xs[lo]) % 200
        last = xs.pop()
        xs.push((last + 1) % 200)
`, -1},
	}
	code := "impl results() -> List[int]:\n    mut out: List[int] = []\n    for lo in range(1, 6):\n        for hi in range(lo + 1, 14):\n"
	spec := "fn results() -> out: List[int]:\n    ensure len(out) >= 0\n"
	for _, l := range loops {
		code += "            mut " + l.name + "Of = [(k * 37 + 11) % 100 for k in range(14)]\n            " + l.name + "(mut " + l.name + "Of, lo, hi)\n            out.append(" + l.name + "Of)\n"
		code += "            for x in " + l.name + "Alone(\"abzcyd exwfv g\", lo, hi):\n                out.push(x)\n"
	}
	code += "    return out\n"
	for _, l := range loops {
		code += "\nfn " + l.name + "(mut xs: List[int], lo: int, hi: int):\n" + l.code
		code += "\nimpl " + l.name + "Alone(s: bytes, lo: int, hi: int) -> bytes:\n    mut xs = s.clone()\n" + l.code + "    return xs\n"
		spec += "\nfn " + l.name + "Alone(s: bytes, lo: int, hi: int) -> bytes:\n    return s\n"
	}
	files := map[string]string{"a.sa": code, "spec.sa": spec}
	prog, d := frontend.Load(&frontend.Package{Files: files, Std: true, Shown: true}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	target := tested(t)
	run := func(without ...string) string {
		program, err := executable(prog, prog.Fn("results"), native.Options{CheckMemory: true, Target: target, Without: without})
		if err != nil {
			t.Fatal(err)
		}
		exe := filepath.Join(t.TempDir(), "all")
		if err := writeProgram(exe, program); err != nil {
			t.Fatal(err)
		}
		out, err := output(t, exe)
		if err != nil {
			t.Fatal(err)
		}
		return out
	}
	if with, without := run(), run("hoist", "vectorize", "unroll"); with != without || len(with) < 1000 {
		t.Errorf("the reads that moved change the answer:\n%s\n%s", with, without)
	}
	for _, l := range loops {
		if l.reads < 0 {
			continue
		}
		bounds := limits(target)
		bounds.Without = []string{"vectorize", "unroll"}
		list, err := native.Listing(prog, prog.Fn(l.name+"Alone"), bounds)
		if err != nil {
			t.Fatal(err)
		}
		if n := readsInLoops(list); n != l.reads {
			t.Errorf("%s reads %d times in a round, not %d:\n%s", l.name, n, l.reads, list)
		}
	}
}

// readsInLoops counts the loads in the innermost loops of a listing.
func readsInLoops(list string) int {
	most, n := "1", 0
	if strings.Contains(list, "(depth 2)") {
		most = "2"
	}
	within := false
	for line := range strings.Lines(list) {
		if strings.Contains(line, "(depth ") {
			within = strings.Contains(line, "(depth "+most+")")
		} else if within && strings.Contains(line, "= load ") {
			n++
		}
	}
	return n
}
