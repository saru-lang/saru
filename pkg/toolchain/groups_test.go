package toolchain

import (
	"fmt"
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
//   - slow: programs that are written by chance
//   - mutants: TestMutants, which has jobs of its own
//
// TESTS names the groups to run, and all run without it. PART=0/4 takes every fourth of
// them. CHANGED has the paths of changed files, and then a test of the library runs only
// if its file is one of them or names a changed module. A test that is split runs in every
// part, with a share of what it tries.
var ofLibrary = strings.Fields(`acquainted big bzip2 certificates cmplx curves data database dial disk dns
	exec expvar files fractions gaps gateways gif goes gpu hashes hpke html http2 https https_server image
	jpeg jsontext keychain layouts letters library listen locks log lzw mldsa notations pages palette pieces png post
	regexp renewed routes rsa_keys scanner scraps search server service signals sockets sound
	streams string_library suffixarray syslog system tar templates times unpacking users uuid web websocket window
	written xml zip`)

var groupOfTest = map[string]string{
	"TestDeclarations":             "language",
	"TestEverydayTimes":            "language",
	"TestFetch":                    "library",
	"TestMutants":                  "mutants",
	"TestProductsOfLoopsStaySmall": "language",
	"TestRandomPrograms":           "slow",
	"TestRandomStrings":            "slow",
	"TestRandomTables":             "slow",
	"TestStdByName":                "library",
	"TestTableOfWhatCallsHold":     "slow",
	"TestTimesAndLengthsAreApart":  "language",
}

var split = []string{"TestRandomPrograms"}

// Tests that run the same program are in the same part, so that only one part makes it.
var sameProgram = [][]string{
	{"TestAcquainted", "TestCertificatesAreReplaced", "TestHTTP2ForGo", "TestHTTPSServer"},
}

var testFunc = regexp.MustCompile(`(?m)^func (Test\w+)\(t \*testing\.T\)`)

// chosen gives the tests that TESTS, PART and CHANGED ask for, and false without them.
func chosen(tests, part, changed string) ([]string, bool, error) {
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
	var out []string
	for _, file := range files {
		text, err := os.ReadFile(file)
		if err != nil {
			return nil, false, err
		}
		for _, m := range testFunc.FindAllStringSubmatch(string(text), -1) {
			group := groupOf(file, m[1])
			if tests != "" && !slices.Contains(groups, group) || group == "library" && len(paths) > 0 && !concerns(file, string(text), paths) {
				continue
			}
			out = append(out, m[1])
		}
	}
	i := 0
	partOfProgram := map[int]int{}
	return slices.DeleteFunc(out, func(test string) bool {
		if slices.Contains(split, test) {
			return false
		}
		program := slices.IndexFunc(sameProgram, func(tests []string) bool { return slices.Contains(tests, test) })
		if in, ok := partOfProgram[program]; ok {
			return in != of
		}
		in := i % parts
		if i++; program >= 0 {
			partOfProgram[program] = in
		}
		return in != of
	}), true, nil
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
		dir := path.Dir(p)
		if strings.HasPrefix(dir, "examples/") {
			return strings.Contains(text, dir)
		}
		if !strings.HasPrefix(dir, "std/") {
			return false
		}
		module := regexp.QuoteMeta(strings.ReplaceAll(dir, "/", "::"))
		return regexp.MustCompile(module + `\b`).MatchString(text)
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
		got, ok, err := chosen(tests, part, changed)
		if err != nil || !ok {
			t.Fatal(ok, err)
		}
		return got
	}
	all := names("language,library,slow,mutants", "", "")
	if slices.Contains(names("language,library,slow", "", ""), "TestMutants") {
		t.Error("TestMutants takes minutes and runs beside the other tests")
	}
	for name := range groupOfTest {
		if !slices.Contains(all, name) {
			t.Errorf("there is no test %s", name)
		}
	}
	joined := slices.Concat(names("language", "0/3", ""), names("language", "1/3", ""), names("language", "2/3", ""), names("library", "", ""), names("slow", "", ""), names("mutants", "", ""))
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
	} {
		got := names("library", "", c.changed)
		if c.runs != "" && !slices.Contains(got, c.runs) || slices.Contains(got, c.not) {
			t.Errorf("a change of %q runs %v", c.changed, got)
		}
	}
	if _, _, err := chosen("", "4/4", ""); err == nil {
		t.Error("there is no part 4 of 4")
	}
}
