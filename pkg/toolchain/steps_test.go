package toolchain

import (
	"maps"
	"slices"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/core"
)

const (
	joinedSpec = "use std::errors\nuse std::io\n\nfn joined(parts: List[bytes], n: int) -> bytes:\n    decreases n\n    return \"\" if n <= 0 or n > len(parts) else joined(parts, n - 1) + parts[n - 1]\n\n"
	writesSpec = joinedSpec + "fn writeAll[W: io.Writer](mut out: W, parts: List[bytes]) -> Result[Void, errors.Problem]:\n    ensure result is Err or out.hasTaken(old(out), effects, joined(parts, len(parts)))\n"
	writesHead = "impl writeAll[W: io.Writer](mut out: W, parts: List[bytes]) -> Result[Void, errors.Problem]:\n"
	writesNone = "    proof:\n        out.tookNone()\n"
	writesFor  = "    for i, part in parts:\n"
	writesKeep = "        invariant out.hasTaken(old(out), effects, joined(parts, i))\n"
	writesWas  = "        proof:\n            before = out\n            did = effects\n"
	writesOne  = "        try out.write(part)\n"
	writesMore = "        proof:\n            out.tookMore(old(out), before, did, joined(parts, i), effects[len(did):], part)\n"
	writesEnd  = "    return Ok\n"
	meterSpec  = `pub interface Meter:
    ghost fn hasRun(self, was: Self, far: int) -> bool

    law ranNone(self):
        ensure self.hasRun(self, 0)

    law ranOn(self, start: Self, middle: Self, m: int, n: int):
        require middle.hasRun(start, m)
        require self.hasRun(middle, n)
        ensure self.hasRun(start, m + n)

    fn run(mut self, far: int):
        require 0 <= far
        ensure self.hasRun(old(self), far)

fn lap[M: Meter](mut meter: M, times: int, far: int):
    require 0 <= times <= 1000 and 0 <= far <= 1000
    ensure meter.hasRun(old(meter), times * far)
`
	meterCode = `impl lap[M: Meter](mut meter: M, times: int, far: int):
    mut done = 0
    while done < times:
        invariant 0 <= done <= times
        invariant meter.hasRun(old(meter), done * far)
        decreases times - done
        meter.run(far)
        done += 1
`
	readsSpec = `use std::errors
use std::io

fn drain[R: io.Reader](mut from: R, mut into: bytes) -> Result[Void, errors.Problem]:
    require len(into) < 1_000_000
    ensure into[:len(old(into))] == old(into)
    ensure result is Err or from.hasGiven(old(from), effects, into[len(old(into)):])
`
	readsCode = `impl drain[R: io.Reader](mut from: R, mut into: bytes) -> Result[Void, errors.Problem]:
    for _ in range(100):
        invariant len(old(into)) <= len(into) and into[:len(old(into))] == old(into)
        invariant from.hasGiven(old(from), effects, into[len(old(into)):])
        n = try from.read(mut into, 4096)
        if n == 0:
            return Ok
    return Ok
`
	bothSpec = "use std::errors\nuse std::io\n\nfn all3[W: io.Writer](mut out: W, a: bytes, b: bytes, c: bytes) -> Result[Void, errors.Problem]:\n    ensure result is Err or out.hasTaken(old(out), effects, a + b + c)\n"
	bothCode = "impl all3[W: io.Writer](mut out: W, a: bytes, b: bytes, c: bytes) -> Result[Void, errors.Problem]:\n    try out.write(a)\n    try out.write(b)\n    try out.write(c)\n    return Ok\n"
)

// What an interface promises takes calls of its laws. Check proposes these with the names that
// keep what was before, as one edit, and with it the package passes.
//
// [spec: proving/steps-that-help]
func TestStepsThatCheckProposes(t *testing.T) {
	t.Parallel()
	for name, c := range map[string]struct {
		spec, code string
		want       string // the package with the edit, or "" where that is not told
	}{
		"a loop that writes": {writesSpec, writesHead + writesFor + writesKeep + writesOne + writesEnd,
			writesHead + writesNone + writesFor + writesKeep + writesWas + writesOne + writesMore + writesEnd},
		"without its beginning": {writesSpec, writesHead + writesFor + writesKeep + writesWas + writesOne + writesMore + writesEnd,
			writesHead + writesNone + writesFor + writesKeep + writesWas + writesOne + writesMore + writesEnd},
		"without the steps in it": {writesSpec, writesHead + writesNone + writesFor + writesKeep + writesOne + writesEnd,
			writesHead + writesNone + writesFor + writesKeep + writesWas + writesOne + writesMore + writesEnd},
		"without the call": {writesSpec, writesHead + writesNone + writesFor + writesKeep + writesWas + writesOne + writesEnd,
			writesHead + writesNone + writesFor + writesKeep + writesWas + writesOne + writesMore + writesEnd},
		"without its invariant too": {writesSpec, writesHead + writesFor + writesOne + writesEnd,
			writesHead + writesNone + writesFor + writesKeep + writesWas + writesOne + writesMore + writesEnd},
		"where it writes at times": {strings.Replace(writesSpec, "+ parts[n - 1]\n", "+ (parts[n - 1] if len(parts[n - 1]) > 3 else \"\")\n", 1),
			writesHead + writesFor + writesKeep + "        if len(part) > 3:\n            try out.write(part)\n" + writesEnd, ""},
		"twice in a round": {strings.Replace(writesSpec, "+ parts[n - 1]\n", "+ parts[n - 1] + \";\"\n", 1),
			writesHead + writesFor + writesKeep + writesOne + "        try out.write(\";\")\n" + writesEnd, ""},
		"no loop":         {bothSpec, bothCode, ""},
		"a reader":        {readsSpec, readsCode, ""},
		"another library": {meterSpec, meterCode, ""},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			files := map[string]string{"spec.sa": c.spec, "a.sa": c.code}
			r := check(t, files)
			if r.OK || !r.Enough {
				t.Fatalf("passes %v, enough %v: %v", r.OK, r.Enough, r.Diagnostics)
			}
			var all []core.Edit
			for _, d := range r.Diagnostics {
				all = append(all, d.Edits...)
			}
			for _, e := range all {
				if e.Together != all[0].Together || (e.Together == 0) != (len(all) == 1) {
					t.Errorf("these are not one edit: %+v", all)
				}
			}
			now := inOrder(files, all)
			if c.want != "" && now["a.sa"] != c.want {
				t.Errorf("got\n%s", now["a.sa"])
			}
			if r := check(t, now); !r.OK {
				t.Errorf("with the edit: %v\n%s", r.Diagnostics, now["a.sa"])
			}
		})
	}
}

// inOrder makes edits as whoever reads them does, each ahead of its line and behind those that
// were named before it.
func inOrder(files map[string]string, edits []core.Edit) map[string]string {
	out := maps.Clone(files)
	for file, text := range files {
		var lines []string
		for i, line := range strings.Split(text, "\n") {
			for _, e := range edits {
				if e.File == file && e.Line == i+1 {
					lines = append(lines, e.Text)
				}
			}
			lines = append(lines, line)
		}
		out[file] = strings.Join(lines, "\n")
	}
	return out
}

// Where the claim is wrong, or no law shows it, no step is proposed, not even one that shows a
// part of it.
func TestNoStepsForWhatIsWrong(t *testing.T) {
	t.Parallel()
	loop := func(invariant, write string) string {
		return writesHead + writesFor + "        invariant " + invariant + "\n" + write + writesEnd
	}
	for name, files := range map[string]map[string]string{
		"an invariant that says more":  {"spec.sa": writesSpec, "a.sa": loop("out.hasTaken(old(out), effects, joined(parts, i) + \"x\")", writesOne)},
		"one that is a round ahead":    {"spec.sa": writesSpec, "a.sa": loop("out.hasTaken(old(out), effects, joined(parts, i + 1))", writesOne)},
		"one that is of other effects": {"spec.sa": writesSpec, "a.sa": loop("out.hasTaken(old(out), [], joined(parts, i))", writesOne)},
		"a loop that writes twice":     {"spec.sa": writesSpec, "a.sa": loop("out.hasTaken(old(out), effects, joined(parts, i))", writesOne+writesOne)},
		"a law that is not there":      {"spec.sa": meterSpec[:strings.Index(meterSpec, "    law ranOn")] + meterSpec[strings.Index(meterSpec, "    fn run"):], "a.sa": meterCode},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			r := check(t, files)
			if r.OK || r.Enough {
				t.Errorf("enough %v: %v", r.Enough, r.Diagnostics)
			}
			for _, d := range r.Diagnostics {
				if len(d.Edits) > 0 {
					t.Errorf("%v: %+v", d, d.Edits)
				}
			}
		})
	}
}

// A type cannot show its own law with a function that rests on it, though check proposes the
// call of the law: it stands in the source, so the circle is seen.
func TestStepsCloseNoCircle(t *testing.T) {
	t.Parallel()
	const spec = `type Odd(far: int) implements Meter:
    pub fn hasRun(self, was: Odd, far: int) -> bool:
        return far != 2

`
	const code = `impl Odd:
    proof ranNone(self):
        pass

    proof ranOn(self, start: Odd, middle: Odd, m: int, n: int):
        twice(self, start, middle, m, n)

    impl run(mut self, far: int):
        pass

lemma twice[M: Meter](now: M, start: M, middle: M, m: int, n: int):
    require middle.hasRun(start, m) and now.hasRun(middle, n)
    ensure now.hasRun(start, m + n)
    now.ranOn(start, middle, m, n)

`
	r := check(t, map[string]string{"spec.sa": spec + meterSpec, "a.sa": code + meterCode})
	if r.OK || r.Enough || !slices.ContainsFunc(r.Diagnostics, func(d *core.Diagnostic) bool { return d.Code == "termination" }) {
		t.Errorf("no circle: %v", r.Diagnostics)
	}
}
