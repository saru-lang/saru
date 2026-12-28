package toolchain

import (
	"fmt"
	"path/filepath"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/ir"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/std"
)

// Only a module of the library can have a drop, so this one stands among them.
const logs = `impl Log:
    fn drop(mut self):
        for i in range(len(self.xs)):
            self.xs[i] = 7

pub impl open(n: int) -> Log:
    return Log([n, n + 1])
`

const logsSpec = `pub type Log(xs: List[int])

fn open(n: int) -> Log:
    ensure result.xs == [n, n + 1]
`

// withLogs loads a program that can use std::logs.
func withLogs(t *testing.T, code, spec string) *core.Program {
	t.Helper()
	prog, d := frontend.Load(&frontend.Package{Files: map[string]string{"a.sa": code, "spec.sa": spec}, Shown: true}, func(name string) map[string]string {
		if name == "std/logs" {
			return map[string]string{"logs.sa": logs, "spec.sa": logsSpec}
		}
		return std.Module(name)
	})
	if d != nil {
		t.Fatal(d)
	}
	return prog
}

// runsWith makes and runs a program of which something is not said, and gives what it prints.
func runsWith(t *testing.T, prog *core.Program, trial ir.Trial, args ...string) string {
	t.Helper()
	made, err := executable(prog, prog.Fn("f"), native.Options{CheckMemory: true, Target: tested(t), Trial: trial})
	if err != nil {
		t.Fatal(err)
	}
	exe := filepath.Join(t.TempDir(), "f")
	if err := writeProgram(exe, made); err != nil {
		t.Fatal(err)
	}
	out, err := output(t, exe, args...)
	if err != nil {
		t.Fatal(err)
	}
	return strings.TrimSpace(out)
}

// stops gives what the compiler says of a function that changes more than was said of it.
func stops(t *testing.T, prog *core.Program, trial ir.Trial) (why any) {
	defer func() { why = recover() }()
	_, _ = executable(prog, prog.Fn("f"), native.Options{CheckMemory: true, Target: tested(t), Trial: trial})
	return nil
}

// Who calls a function hears of what the drops of the values change that it gives up, in whichever
// way it does. The compiler stops here if one of these ways was forgotten.
func TestDropsAreSaidInCalls(t *testing.T) {
	t.Parallel()
	for name, body := range map[string]string{
		"at the end":         "log = make(d)\n        out = len(log.xs)",
		"a parameter":        "out = eat(make(d))",
		"another value":      "mut log = make(d)\n        log = make(d + 1)\n        out = len(log.xs)",
		"replaced":           "mut log = make(d)\n        was = log.replace(make(d + 1))\n        out = len(was.xs)",
		"the end of a list":  "mut many = [make(d), make(d)]\n        many.truncate(1)\n        out = len(many)",
		"all of a list":      "mut many = [make(d), make(d)]\n        many.clear()\n        out = len(many)",
		"taken from a list":  "mut many = [make(d), make(d)]\n        last = many.pop()\n        out = len(last.xs)",
		"a loop over a list": "many = [make(d), make(d)]\n        mut n = 0\n        for log in move many:\n            if len(log.xs) == 9:\n                break\n            n += 1\n        out = n",
		"a record":           "has = Has(make(d), 1)\n        out = has.n",
		"an Option":          "mut some = Some(make(d))\n        if d == 9:\n            some = None\n        out = 1 if some is Some else 0",
		"a Shared":           "one = Shared.new(make(d))\n        two = one.clone()\n        out = len(two.value.xs)",
		"a Map":              "mut map: Map[int, logs.Log] = Map.new()\n        map.put(1, make(d))\n        out = len(map.keys())",
		"a coroutine":        "_ = spawn make(d)\n        out = 2",
		"what one gave":      "job = spawn make(d)\n        log = job.wait()\n        out = len(log.xs)",
		"how one ended":      "job = spawn make(d)\n        out = 1 if job.result() is Ok else 0",
		"a lent end":         "sends, receives = Channel[logs.Log].new(2)\n        _ = sends.send(make(d))\n        out = lends(receives, 3)",
		"what nobody takes":  "sends, receives = Channel[logs.Log].new(2)\n        receives.close()\n        out = 1 if sends.send(make(d)) is Ok else 0",
		"a channel":          "sends, receives = Channel[logs.Log].new(2)\n        _ = sends.send(make(d))\n        sends.close()\n        receives.close()\n        out = 3",
		"an Atomic":          "place = Atomic.new(make(d))\n        place.set(make(d + 1))\n        out = 4",
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			prog := withLogs(t, `use std::logs

type Has(log: logs.Log, n: int)

fn make(n: int) -> logs.Log:
    return logs.open(n)

fn eat(move log: logs.Log) -> int:
    return len(log.xs)

fn idles(receives: Receiver[logs.Log], n: int) -> int:
    return n

fn lends(receives: Receiver[logs.Log], d: int) -> int:
    decreases d
    if d > 0:
        return lends(receives, d - 1)
    job = spawn idles(receives, 4)
    return job.wait()

fn gives(d: int) -> int:
    decreases d
    mut out = 0
    if d > 0:
        out = gives(d - 1)
    else:
        `+body+`
    return out

fn around(d: int) -> int:
    decreases d
    return around(d - 1) if d > 0 else gives(3)

impl f(xs: List[int]) -> List[int]:
    mut out = [1, 2]
    n = out[0] + around(len(xs))
    out[1] = n
    out.push(out[0] + around(0))
    return out
`, randomSpec)
			out := strings.Fields(runsWith(t, prog, ir.Trial{}, "5"))
			if len(out) != 3 || out[0] != "1" || out[1] != out[2] {
				t.Error(out)
			}
		})
	}
}

// Whatever somebody forgets to say of a function comes to light when its code is made. The callers
// of the function, and theirs, hear of it when the program is made again.
func TestWhatNobodySaidIsFound(t *testing.T) {
	t.Parallel()
	const spec = "type Room(xs: List[int]) implements Clone\nfn f(n: int) -> int:\n    ensure true\n"
	const code = `fn change(mut rooms: view List[Shared[Room]], depth: int):
    decreases depth
    if depth > 0:
        change(mut rooms, depth - 1)
    else:
        rooms[0] = Shared.new(Room([5]))
fn around(mut rooms: view List[Shared[Room]], depth: int):
    decreases depth
    if depth > 0:
        around(mut rooms, depth - 1)
    else:
        change(mut rooms, 3)
impl f(n: int) -> int:
    mut rooms = [Shared.new(Room([1]))]
    before = rooms[0].value.xs[0]
    around(mut rooms, n)
    return before * 10 + rooms[0].value.xs[0]
`
	for _, forgets := range []string{"", "change", "around"} {
		if got := runsWith(t, loaded(t, code, spec), ir.Trial{Forgets: forgets, Repairs: true}, "4"); got != "15" {
			t.Errorf("without a word of %q: %s", forgets, got)
		}
	}
	if why := stops(t, loaded(t, code, spec), ir.Trial{Forgets: "change"}); !strings.HasPrefix(fmt.Sprint(why), "change changes elements") {
		t.Errorf("a missing word is not seen: %v", why)
	}
}
