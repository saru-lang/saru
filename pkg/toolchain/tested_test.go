package toolchain

import (
	"fmt"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"
)

// A program that does as its first argument says.
const obedient = `
use std::log
use std::net
use std::os
use std::time

fn main(args: List[bytes]) -> int:
    what = args[0] if len(args) > 0 else ""
    if what == "copy":
        mut text: bytes = ""
        _ = os.stdin().read(mut text, 1000)
        _ = os.stdout().write(text)
    if what == "variable":
        found = os.environmentVariable("GIVEN")
        _ = os.stdout().write(found.value if found is Some else "nothing")
        if os.environmentVariable("SARU_TEST") is Some:
            return 9
    if what == "hang":
        _ = os.stdout().write("so far")
        _ = time.sleep(time.hour)
    if what == "deep":
        return deep(1000000000) % 2
    if what == "listen" and len(args) > 1:
        _ = os.stderr().write(f"at {args[1]}\n")
        match move net.listen(args[1]):
            case Ok(listener):
                while true:
                    match move listener.accept():
                        case Ok(connection):
                            _ = connection.write("hello")
                        case Err(_):
                            return 1
            case Err(_):
                return 1
    if what == "fail":
        _ = os.stderr().write("no\n")
        return 3
    return 0

fn deep(n: int) -> int:
    require n <= 1000000000
    ensure 0 <= result <= max(n, 0)
    decreases n
    if n <= 0:
        return 0
    return 1 + deep(n - 1)
`

const testsOfObedient = `
use std::fs
use std::log
use std::net
use std::os
use std::test
use std::time

fn passes():
    copied = test.run(["copy"], embed("data/a.txt"))
    test.equal(copied.output, "one\ntwo\n")
    test.equal(copied.status, 0)
    given = test.run(["variable"], environment = ["GIVEN=this"])
    test.equal(given, test.Ended("this", "", 0))
    test.check(fs.write("mine", "") is Ok)

fn hasItsOwnDirectory():
    runs()
    test.check(fs.read("mine") is Err)

fn runs():
    test.equal(test.run([]).status, 0)

fn differs():
    copied = test.run(["copy"], "one\ntwo\nthree\nfour\n")
    test.equal(copied.output, "one\ntwo\n3\nfour\n")
    same(copied.status, 1, "the status")

fn same(came: int, wanted: int, of: bytes):
    test.equal(came, wanted, of)

fn ends():
    done = test.run(["fail"])
    log.print("on the way")
    test.check(done.status == 0, "it fails")
    test.equal(1, 2)

fn lacksSomething():
    _ = test.run([])
    found = os.environmentVariable("NOBODY_HAS_THIS")
    if found is None:
        test.skip("a value")
    test.equal(found.value, "")

fn hangs():
    _ = test.run(["hang"], limit = time.second)

fn runsOutOfStack():
    test.equal(test.run(["deep"]).status, 0)

fn serves():
    beside = spawn waitsBeside()
    beside.wait()
    mut one = test.serve(["listen", test.address])
    other = test.serve(["listen", f"127.0.0.1:{test.port}"])
    test.check(one.address != other.address)
    test.equal(greeting(one.address), "hello")
    test.equal(greeting(other.address), "hello")
    ended = one.stop()
    test.equal(ended.status, 143)
    test.equal(ended.errors, f"at {one.address}\n")

fn servesNothing():
    _ = test.serve(["fail", test.address])

fn hasNoAddress():
    _ = test.serve(["listen"])

fn waitsForEver():
    server = test.serve(["listen", test.address])
    test.check(fs.write("../../address", server.address) is Ok)
    _ = time.sleep(time.hour)

fn waitsBeside():
    _ = test.run([])

fn greeting(address: bytes) -> bytes:
    mut text: bytes = ""
    connected = net.connect(address)
    if connected is Ok:
        _ = connected.value.read(mut text, 5)
    return text
`

func TestTests(t *testing.T) {
	t.Parallel()
	dir := write(t, map[string]string{"main.sa": obedient, "tests/all.sa": testsOfObedient, "tests/data/a.txt": "one\ntwo\n"})
	var heard []string
	begun := time.Now()
	r, err := Test(dir, TestOptions{Limit: 8 * time.Second, Found: func(o *Outcome) { heard = append(heard, o.Name) }})
	if err != nil {
		t.Fatal(err)
	}
	if r.Refused != nil {
		t.Fatal(r.Refused.Diagnostics)
	}
	t.Log(time.Since(begun))
	order := []string{"passes", "hasItsOwnDirectory", "differs", "ends", "lacksSomething", "hangs", "runsOutOfStack", "serves", "servesNothing", "hasNoAddress", "waitsForEver"}
	if !slices.Equal(heard, order) {
		t.Errorf("the tests came as %v", heard)
	}
	if r.OK || r.Passed != 3 || r.Failed != 7 || r.Skipped != 1 {
		t.Errorf("%d passed, %d failed, %d skipped", r.Passed, r.Failed, r.Skipped)
	}
	said := map[string]string{}
	for _, o := range r.Tests {
		var b strings.Builder
		b.WriteString(o.Outcome + "\n")
		for _, f := range o.Failures {
			b.WriteString(f.String() + "\n")
		}
		b.WriteString(o.Lacks + "|" + strings.Join(o.Programs, "|") + "|" + o.Wrote)
		said[o.Name] = b.String()
	}
	for name, wants := range map[string][]string{
		"passes":             {"passed"},
		"hasItsOwnDirectory": {"passed"},
		"serves":             {"passed"},
		"lacksSomething":     {"skipped", "a value|"},
		"differs": {
			"failed\n" + placeOf(`two\n3`) + ": line 3 differs, with - for what was wanted and + for what came\n      one\n      two\n    - 3\n    + three\n",
			placeOf("test.equal(came, wanted") + ": the status: wanted 1, and came 0\n",
		},
		"ends":           {placeOf(`"it fails"`) + ": it fails\n", "on the way"},
		"hangs":          {placeOf(`["hang"]`) + ": the program was not done after 1s\nit wrote:\n    so far"},
		"runsOutOfStack": {"wanted 0, and came 5\nthe program ended with 5, as it does when the stack runs out"},
		"servesNothing":  {"the program ended with 3 and accepted no connection\nand as errors:\n    no"},
		"hasNoAddress":   {"neither args nor environment has test.address or test.port"},
		"waitsForEver":   {"the test was not done after 8s", "at 127.0.0.1:"},
	} {
		for _, want := range wants {
			if !strings.Contains(said[name], want) {
				t.Errorf("%s says\n%s\nand not\n%s", name, said[name], want)
			}
		}
	}
	if strings.Contains(said["ends"], "wanted 2") {
		t.Error("a test goes on behind a check that does not hold")
	}
}

// placeOf gives the file and the line of the first line with a text among the tests.
func placeOf(text string) string {
	before, _, _ := strings.Cut(testsOfObedient, text)
	return fmt.Sprintf("tests/all.sa:%d", strings.Count(before, "\n")+1)
}

func TestTestsOfALibrary(t *testing.T) {
	t.Parallel()
	dir := write(t, map[string]string{
		"spec.sa":                   "fn twice(n: int) -> int:\n    require -100 <= n <= 100\n    return n * 2\n",
		"sums.sa":                   "pub impl twice(n: int) -> int\n",
		"examples/double/main.sa":   "use std::log\nuse sums\n\nfn main(args: List[bytes]):\n    log.print(f\"{sums.twice(len(args) % 100)}\")\n",
		"examples/double/saru.toml": "[package]\nname = \"double\"\n\n[dependencies]\nsums = \"../..\"\n",
		"saru.toml":                 "[package]\nname = \"sums\"\n",
		"tests/double.sa": `use std::test

const double: bytes = "examples/double"

fn doublesTheCount():
    done = test.run(["a", "b"], program = double)
    test.check(done.errors.contains(" 4\n") or done.output.contains("4\n"), done.errors)
`,
	})
	r, err := Test(dir, TestOptions{})
	if err != nil {
		t.Fatal(err)
	}
	if r.Refused != nil {
		t.Fatal(r.Refused.Diagnostics)
	}
	if !r.OK || r.Passed != 1 {
		t.Error(r.Tests[0].Failures)
	}
}

// What stands in tests/ is refused if it is no look from outside at what the package has.
func TestWhatIsNoTest(t *testing.T) {
	t.Parallel()
	program := map[string]string{"main.sa": "fn main(args: List[bytes]):\n    pass\n", "sums/spec.sa": "fn two() -> int:\n    return 2\n"}
	library := map[string]string{"spec.sa": "fn two() -> int:\n    return 2\n", "examples/one/spec.sa": "fn one() -> int:\n    return 1\n"}
	for name, c := range map[string]struct {
		of          map[string]string
		file, text  string
		want, place string
	}{
		"a module of the package":   {program, "a.sa", "use sums\nuse std::test\n\nfn adds():\n    test.equal(sums.two(), 2)\n", "so it uses std:: alone; what sums does is promised in its spec.sa", "tests/a.sa:1"},
		"nothing started":           {program, "a.sa", "use std::test\n\nfn adds():\n    test.equal(1 + 1, 2)\n", "adds starts no program with test.run or test.serve; what a function gives is a law, so write it in spec.sa", "tests/a.sa:3"},
		"another program alone":     {program, "a.sa", "use std::os::process\nuse std::test\n\nfn adds():\n    test.check(process.command(\"true\").run() is Ok)\n", "adds starts no program", "tests/a.sa:4"},
		"a helper of an unused one": {program, "a.sa", "use std::test\n\nfn adds():\n    _ = test.run([])\n\nfn other():\n    _ = test.run([])\n\nfn one(n: int):\n    if n > 0:\n        other()\n", "no test uses other, and it is none itself", "tests/a.sa:6"},
		"a helper without a test":   {program, "a.sa", "use std::test\n\nfn adds():\n    _ = test.run([])\n\nfn unused(n: int):\n    test.equal(n, 1)\n", "no test uses unused", "tests/a.sa:6"},
		"no test":                   {program, "a.sa", "use std::test\n\nfn adds(n: int):\n    test.equal(test.run([]).status, n)\n", "there is no test in tests/", "tests/"},
		"a spec":                    {program, "spec.sa", "fn two() -> int:\n    return 2\n", "nobody uses what stands in tests/, so it has no spec.sa", "tests/spec.sa:1"},
		"an example of a program":   {program, "a.sa", "use std::test\n\nfn adds():\n    _ = test.run([], program = \"examples/one\")\n", "the tests of a program start that program", "tests/a.sa:4"},
		"a program that is given":   {program, "a.sa", "use std::test\n\nfn adds():\n    start(\"x\")\n\nfn start(name: bytes):\n    _ = test.run([], program = name)\n", "program is written out here or is a const", "tests/a.sa:7"},
		"the library itself":        {library, "a.sa", "use std::test\n\nfn adds():\n    _ = test.run([])\n", "the package is a library, so the test starts one of its examples", "tests/a.sa:4"},
		"no example":                {library, "a.sa", "use std::test\n\nfn adds():\n    _ = test.run([], program = \"tests/one\")\n", "start what is in its examples/, and tests/one is not there", "tests/a.sa:4"},
		"no program":                {library, "a.sa", "use std::test\n\nfn adds():\n    _ = test.run([], program = \"examples/one\")\n", "examples/one has no main.sa", "tests/a.sa:4"},
		"an index":                  {program, "a.sa", "use std::test\n\nfn adds():\n    done = test.run([])\n    lines = done.output.split(\"\\n\")\n    test.equal(lines[1], \"\")\n", "cannot prove", "tests/a.sa:6"},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			files := maps.Clone(c.of)
			files["tests/"+c.file] = c.text
			r, err := Test(write(t, files), TestOptions{})
			if err != nil {
				t.Fatal(err)
			}
			if r.OK || r.Refused == nil {
				t.Fatal("this is not refused")
			}
			if d := r.Refused.Diagnostics[0]; !strings.Contains(d.Message, c.want) || !strings.HasPrefix(d.Pos.String(), c.place) {
				t.Errorf("it says %v", d)
			} else if name == "an index" && (!r.Refused.Enough || len(d.Edits) != 1 || d.Edits[0].File != "tests/a.sa" || !strings.Contains(d.Edits[0].Text, "test.check(1 < len(lines))")) {
				t.Errorf("it proposes %+v", d.Edits)
			}
		})
	}
	t.Run("a test elsewhere", func(t *testing.T) {
		t.Parallel()
		r := check(t, map[string]string{"main.sa": "use std::test\n\nfn main(args: List[bytes]):\n    _ = test.run([])\n"})
		if r.OK || !strings.Contains(r.Diagnostics[0].Message, "std::test is for the files in tests/, which saru test runs") {
			t.Error(r.Diagnostics)
		}
	})
	t.Run("a check says only what keeps them from being read", func(t *testing.T) {
		t.Parallel()
		of := func(text string) *Result {
			return check(t, map[string]string{"main.sa": program["main.sa"], "tests/a.sa": text})
		}
		for text, want := range map[string]string{
			"this is wrong": "syntax",
			"use std::test\n\nfn adds():\n    done = test.run([])\n    test.equal(done.status, \"0\")\n": "type",
		} {
			if r := of(text); r.OK || len(r.Diagnostics) != 1 || r.Diagnostics[0].Code != want || r.Diagnostics[0].Pos.File != "tests/a.sa" {
				t.Errorf("not refused with one mistake of %s: %v", want, r.Diagnostics)
			}
		}
		// What is not proved there, and a test that starts nothing, are for saru test to say.
		for _, text := range []string{
			"use std::test\n\nfn adds():\n    done = test.run([])\n    lines = done.output.split(\"\\n\")\n    test.equal(lines[1], \"\")\n",
			"use std::test\n\nfn adds():\n    test.equal(1 + 1, 2)\n",
		} {
			if r := of(text); !r.OK {
				t.Errorf("a check says %v", r.Diagnostics)
			}
		}
	})
}

func TestDifferencesAreShown(t *testing.T) {
	t.Parallel()
	long := strings.Repeat("a", 300)
	for _, c := range []struct {
		f    Failure
		want string
	}{
		{Failure{Place: "a.sa:1", Wanted: "3", Came: "4"}, "a.sa:1: wanted 3, and came 4"},
		{Failure{Place: "a.sa:1", Of: "x", Wanted: `"a\n"`, Came: `"a"`}, `a.sa:1: x: wanted "a\n", and came "a"`},
		{Failure{Wanted: `"` + long + `b"`, Came: `"` + long + `c"`}, `wanted …` + long[:97] + `ab", and came …` + long[:97] + `ac"`},
		{Failure{Wanted: `"a\nb\n"`, Came: `"a\nb"`}, "line 2 differs, with - for what was wanted and + for what came\n      a\n    - b\n    + b  (without an end of the line)"},
		{Failure{Wanted: `"a\nb\nc\n"`, Came: `"a\nc\n"`}, "line 2 differs, with - for what was wanted and + for what came\n      a\n    - b"},
		{Failure{Wanted: `"a\n"`, Came: `"a\n\xff\n"`}, "line 2 differs, with - for what was wanted and + for what came\n      a\n    + \"\\xff\""},
		{Failure{Wanted: `""`, Came: `"` + strings.Repeat(`x\n`, 13) + `"`}, "line 1 differs, with - for what was wanted and + for what came\n" + strings.Repeat("    + x\n", 10) + "    + (3 more lines)"},
	} {
		if got := c.f.String(); got != c.want {
			t.Errorf("shown as\n%s\nand not\n%s", got, c.want)
		}
	}
}

// A program that is given is started in place of one that is built, and is not started before.
func TestGivenProgramIsTested(t *testing.T) {
	t.Parallel()
	started := filepath.Join(t.TempDir(), "started")
	files := t.TempDir()
	file := func(name, text string, mode os.FileMode) string {
		t.Helper()
		at := filepath.Join(files, name)
		if err := os.WriteFile(at, []byte(text), mode); err != nil {
			t.Fatal(err)
		}
		return at
	}
	given := file("given", "#!/bin/sh\necho \"$1\"\necho once >> '"+started+"'\n", 0o755)
	program := write(t, map[string]string{
		"main.sa":      "fn main(args: List[bytes]) -> int:\n    return args[0][0]\n", // which is not proved
		"tests/all.sa": "use std::test\n\nfn repeats():\n    test.equal(test.run([\"this\"]), test.Ended(\"this\\n\", \"\", 0))\n",
	})
	r, err := Test(program, TestOptions{Program: given})
	if err != nil {
		t.Fatal(err)
	}
	if r.Refused != nil || !r.OK || r.Passed != 1 || r.Program != given {
		t.Errorf("%+v", r)
	}
	if text, err := os.ReadFile(started); string(text) != "once\n" {
		t.Errorf("the program was started so often: %q, %v", text, err)
	}
	library := write(t, map[string]string{
		"spec.sa":      "fn one() -> int:\n    return 1\n",
		"a.sa":         "pub impl one() -> int\n",
		"tests/all.sa": "use std::test\n\nfn runs():\n    test.equal(test.run([]).status, 0)\n",
	})
	for _, c := range []struct{ dir, program, says string }{
		{library, given, "is a library"},
		{program, filepath.Join(files, "nothing"), "there is no program"},
		{program, files, "is a directory"},
		{program, file("text", "#!/bin/sh\n", 0o644), "cannot be started"},
		{program, file("noise", "\x01\x02\x03\x04 no program", 0o755), "cannot be started"},
	} {
		if r, err := Test(c.dir, TestOptions{Program: c.program}); err == nil || !strings.Contains(err.Error(), c.says) {
			t.Errorf("%s: wanted %q, and came %v, %+v", c.program, c.says, err, r)
		} else {
			t.Log(err)
		}
	}
}
