package toolchain

import (
	"cmp"
	"fmt"
	"maps"
	"os"
	"path"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"testing"
)

// The tests are in three groups, so that a pull request runs those that can fail by it:
//
//   - language: what the checker, the prover and the compiler do. A test that nobody
//     has put into another group is here
//   - library: whether modules of std do what those of Go do, and serve, ask and keep
//     as the system expects. What they promise is proved elsewhere
//   - examples: whether the examples and the programs of the benchmark are proved, and
//     print what they say
//   - slow: programs that are written by chance
//   - mutants: TestMutants, which has jobs of its own
//
// TESTS names the groups to run, and all run without it. With runs among them, only those
// tests run that start a program on this machine: what the checker says does not depend on
// the system, so one system is enough for the others. PART=0/4 takes a fourth of them, as even
// as TOOK can make it, which has the seconds that tests took last: a line such as "12.5 TestBig"
// for each. All parts need the same one, or a test is in none of them. CHANGED has the paths of changed files, and then a test of the library runs only
// if its file is one of them or names a changed module, and those of the group examples try
// only what has a changed file. A test that is split runs in every
// part, with a share of what it tries.
var ofLibrary = strings.Fields(`acquainted big bzip2 certificates cmplx curves data database dial disk dns
	exec expvar files fractions gaps gateways gif goes gpu hashes hpke html http2 https https_server image
	jpeg jsontext keychain layouts letters library listen locks log lzw mldsa notations older_tls pages palette pieces png post promised_elsewhere
	regexp renewed routes rsa_keys scanner scraps search server service signals sockets sound
	streams string_library suffixarray syslog system tar templates terminals times unpacking users uuid web websocket window
	written xml zip`)

var groupOfTest = map[string]string{
	"TestDeclarations":             "language",
	"TestEverydayTimes":            "language",
	"TestExamplesAreProved":        "examples",
	"TestExamplesPassTheirTests":   "examples",
	"TestExamplesRunAsTheySay":     "examples",
	"TestFetch":                    "library",
	"TestMutants":                  "mutants",
	"TestProductsOfLoopsStaySmall": "language",
	"TestRandomAnswers":            "slow",
	"TestRandomClaims":             "slow",
	"TestRandomPrograms":           "slow",
	"TestRandomStrings":            "slow",
	"TestRandomTables":             "slow",
	"TestStdByName":                "library",
	"TestTableOfWhatCallsHold":     "slow",
	"TestTimesAndLengthsAreApart":  "language",
}

var split = []string{"TestRandomPrograms", "TestRandomAnswers"}

// Tests that run the same program are in the same part, so that only one part makes it.
var sameProgram = [][]string{
	{"TestAcquainted", "TestCertificatesAreReplaced", "TestHTTP2ForGo", "TestHTTPSServer"},
}

var testFunc = regexp.MustCompile(`(?m)^func (Test\w+)\(t \*testing\.T\)`)

// chosen gives the tests that TESTS, PART, CHANGED and TOOK ask for, and false without them.
func chosen(tests, part, changed, took string) ([]string, bool, error) {
	if tests == "" && part == "" {
		return nil, false, nil
	}
	of, parts, err := partOf(part)
	if err != nil {
		return nil, false, err
	}
	files, err := filepath.Glob("*_test.go")
	if err != nil || len(files) == 0 {
		return nil, false, fmt.Errorf("found no tests: %v", err)
	}
	groups, paths := strings.Split(tests, ","), strings.Fields(changed)
	texts := map[string]string{}
	for _, file := range files {
		text, err := os.ReadFile(file)
		if err != nil {
			return nil, false, err
		}
		texts[file] = string(text)
	}
	var run map[string]bool
	if slices.Contains(groups, "runs") {
		run = thatRun(texts)
	}
	var out []string
	for _, file := range files {
		text := texts[file]
		for _, m := range testFunc.FindAllStringSubmatch(text, -1) {
			group := groupOf(file, m[1])
			if tests != "" && !slices.Contains(groups, group) || group == "library" && len(paths) > 0 && !concerns(file, text, paths) || run != nil && !run[m[1]] {
				continue
			}
			if group == "examples" && len(paths) > 0 && !slices.ContainsFunc(paths, ofExamples) {
				continue
			}
			out = append(out, m[1])
		}
	}
	in, err := evenly(out, parts, took)
	if err != nil {
		return nil, false, err
	}
	return slices.DeleteFunc(out, func(test string) bool { return !slices.Contains(split, test) && in[test] != of }), true, nil
}

// evenly gives each test one of some parts, the longest first and each to the part that has the
// least to do so far. Of a test that took has not, it is taken that it is short.
func evenly(tests []string, parts int, took string) (map[string]int, error) {
	seconds := map[string]float64{}
	for line := range strings.Lines(took) {
		var s float64
		var test string
		if _, err := fmt.Sscanf(line, "%f %s", &s, &test); err != nil {
			return nil, fmt.Errorf("TOOK has the line %q: %v", line, err)
		}
		seconds[test] = s
	}
	type together struct {
		tests []string
		takes float64
	}
	var all []*together
	of := map[int]*together{}
	for _, test := range tests {
		if slices.Contains(split, test) {
			continue
		}
		program := slices.IndexFunc(sameProgram, func(tests []string) bool { return slices.Contains(tests, test) })
		t := of[program]
		if program < 0 || t == nil {
			t = &together{}
			all, of[program] = append(all, t), t
		}
		t.tests, t.takes = append(t.tests, test), t.takes+max(seconds[test], 0.1)
	}
	slices.SortStableFunc(all, func(a, b *together) int { return cmp.Compare(b.takes, a.takes) })
	in, busy := map[string]int{}, make([]float64, parts)
	for _, t := range all {
		least := slices.Index(busy, slices.Min(busy))
		busy[least] += t.takes
		for _, test := range t.tests {
			in[test] = least
		}
	}
	return in, nil
}

var anyFunc = regexp.MustCompile(`(?ms)^func (?:\([^)]*\) )?(\w+)[\[(].*?^}`)

var called = regexp.MustCompile(`(?:^|[^.\w]|\bexec\.)(\w+)\(`)

// thatRun gives the functions that start a program or call one which asks what this machine
// can run, be it through others.
func thatRun(texts map[string]string) map[string]bool {
	calls := map[string][]string{}
	for _, text := range texts {
		for _, m := range anyFunc.FindAllStringSubmatch(text, -1) {
			_, body, _ := strings.Cut(m[0], "{\n")
			for _, c := range called.FindAllStringSubmatch(body, -1) {
				calls[m[1]] = append(calls[m[1]], c[1])
			}
		}
	}
	out := map[string]bool{"hosted": true, "tested": true, "Test": true, "targets": true, "Command": true, "CommandContext": true, "TestDiskIsThatOfTheSystem": true}
	for more := true; more; {
		more = false
		for f, to := range calls {
			if !out[f] && slices.ContainsFunc(to, func(n string) bool { return out[n] }) {
				out[f], more = true, true
			}
		}
	}
	return out
}

// partOf reads what PART says, which is all if it says nothing.
func partOf(part string) (of, parts int, err error) {
	if part == "" {
		return 0, 1, nil
	}
	if _, err := fmt.Sscanf(part, "%d/%d", &of, &parts); err != nil || of < 0 || of >= parts {
		return 0, 0, fmt.Errorf("PART is %q: %v", part, err)
	}
	return of, parts, nil
}

func groupOf(file, test string) string {
	if g := groupOfTest[test]; g != "" {
		return g
	}
	if slices.Contains(ofLibrary, strings.TrimSuffix(file, "_test.go")) {
		return "library"
	}
	return "language"
}

// concerns says whether a file of tests is among the changed ones or uses a module that is.
func concerns(file, text string, changed []string) bool {
	return slices.ContainsFunc(changed, func(p string) bool {
		if p == "pkg/toolchain/"+file {
			return true
		}
		// These lists speak of every module.
		if strings.HasPrefix(p, "std/") && regexp.MustCompile(`\b(go|renamed)\.txt\b`).MatchString(text) {
			return true
		}
		dir := path.Dir(p)
		if parts := strings.Split(p, "/"); parts[0] == "examples" && len(parts) > 2 {
			return regexp.MustCompile(`\bexamples/` + regexp.QuoteMeta(parts[1]) + `\b`).MatchString(text)
		}
		if !strings.HasPrefix(dir, "std/") {
			return false
		}
		module := regexp.QuoteMeta(strings.ReplaceAll(dir, "/", "::"))
		return regexp.MustCompile(module + `\b`).MatchString(text)
	})
}

// ofExamples says whether a changed file can matter to the group examples.
func ofExamples(p string) bool {
	return p == examplesTest || strings.HasPrefix(p, "examples/") || strings.HasPrefix(p, "bench/")
}

const examplesTest = "pkg/toolchain/examples_test.go"

// changedOf gives those of some directories that CHANGED has a file of, and all without it
// or when the test itself has changed.
func changedOf(dirs []string, changed string) []string {
	paths := strings.Fields(changed)
	if len(paths) == 0 || slices.Contains(paths, examplesTest) {
		return dirs
	}
	return slices.DeleteFunc(slices.Clone(dirs), func(dir string) bool {
		return !slices.ContainsFunc(paths, func(p string) bool {
			return strings.HasPrefix(p, strings.TrimPrefix(dir, "../../")+"/")
		})
	})
}

func TestGroups(t *testing.T) {
	t.Parallel()
	for _, f := range ofLibrary {
		if _, err := os.Stat(f + "_test.go"); err != nil {
			t.Errorf("the group library has no file %s_test.go", f)
		}
	}
	names := func(tests, part, changed string) []string {
		got, ok, err := chosen(tests, part, changed, "")
		if err != nil || !ok {
			t.Fatal(ok, err)
		}
		return got
	}
	all := names("language,library,examples,slow,mutants", "", "")
	if slices.Contains(names("language,library,examples,slow", "", ""), "TestMutants") {
		t.Error("TestMutants takes minutes and runs beside the other tests")
	}
	for name := range groupOfTest {
		if !slices.Contains(all, name) {
			t.Errorf("there is no test %s", name)
		}
	}
	joined := slices.Concat(names("language", "0/3", ""), names("language", "1/3", ""), names("language", "2/3", ""), names("library", "", ""), names("examples", "", ""), names("slow", "", ""), names("mutants", "", ""))
	slices.Sort(all)
	slices.Sort(joined)
	if !slices.Equal(all, joined) {
		t.Errorf("the parts of the groups have %d tests, and there are %d", len(joined), len(all))
	}
	for _, tests := range sameProgram {
		for _, part := range []string{"0/3", "1/3", "2/3"} {
			here := slices.DeleteFunc(names("language,library,slow", part, ""), func(name string) bool { return !slices.Contains(tests, name) })
			if len(here) != 0 && len(here) != len(tests) {
				t.Errorf("part %s has only %v of the tests that share a program", part, here)
			}
		}
	}
	for _, name := range split {
		for _, part := range []string{"0/3", "1/3", "2/3"} {
			if !slices.Contains(names(groupOfTest[name], part, ""), name) {
				t.Errorf("%s is split, and part %s does without its share", name, part)
			}
		}
	}
	for _, c := range []struct{ changed, runs, not string }{
		{"std/net/http/websocket/spec.sa", "TestWebSocket", "TestBzip2"},
		{"pkg/toolchain/bzip2_test.go\nREADME.md", "TestBzip2", "TestWebSocket"},
		{"README.md", "", "TestBzip2"},
		{"std/cli/spec.sa", "TestLibraryCoversThatOfGo", "TestBzip2"},
		{"examples/notes/assets/style.css", "TestNotes", "TestPoll"},
		{"examples/notes/assets/style.css", "TestExamplesAreProved", "TestBzip2"},
		{"bench/programs/json/saru/spec.sa", "TestExamplesAreProved", "TestNotes"},
		{"bench/library/saru/image.sa", "TestExamplesAreProved", "TestNotes"},
		{"std/net/http/websocket/spec.sa", "TestWebSocket", "TestExamplesAreProved"},
	} {
		got := names("library,examples", "", c.changed)
		if c.runs != "" && !slices.Contains(got, c.runs) || slices.Contains(got, c.not) {
			t.Errorf("a change of %q runs %v", c.changed, got)
		}
	}
	dirs := []string{"../../examples/json", "../../bench/programs/json/saru", "../../examples/words"}
	runs := names("language,library,examples,runs", "", "")
	for test, want := range map[string]bool{"TestExamplesRunAsTheySay": true, "TestTests": true, "TestChatter": true, "TestServiceSpeaksHTTP": true, "TestKeychains": true, "TestDiskIsThatOfTheSystem": true, "TestEffects": false, "TestExamplesAreProved": false, "TestRandomPrograms": false} {
		if slices.Contains(all, test) && slices.Contains(runs, test) != want {
			t.Errorf("runs has %s: %t", test, !want)
		} else if !slices.Contains(all, test) {
			t.Errorf("there is no %s", test)
		}
	}
	for _, c := range []struct {
		changed string
		want    []string
	}{
		{"", dirs},
		{examplesTest, dirs},
		{"examples/words/main.sa\nstd/fs/spec.sa", dirs[2:]},
		{"bench/programs/json/saru/json.sa", dirs[1:2]},
		{"bench/programs/json/go/main.go\nexamples/README.md", nil},
	} {
		if got := changedOf(dirs, c.changed); !slices.Equal(got, c.want) {
			t.Errorf("a change of %q tries %v", c.changed, got)
		}
	}
	const took = "9 TestBig\n5.5 TestFiles\n4 TestZip\n"
	some := []string{"TestFiles", "TestBzip2", "TestZip", "TestBig"}
	if in, err := evenly(some, 2, took); err != nil || !maps.Equal(in, map[string]int{"TestBig": 0, "TestFiles": 1, "TestZip": 1, "TestBzip2": 0}) {
		t.Errorf("the parts are %v: %v", in, err)
	}
	if _, err := evenly(some, 2, "TestBig 9"); err == nil {
		t.Error("TOOK has a line without a number, and nobody says so")
	}
	if _, _, err := chosen("", "4/4", "", ""); err == nil {
		t.Error("there is no part 4 of 4")
	}
}
