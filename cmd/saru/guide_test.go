package main

import (
	"fmt"
	"io"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"testing"

	"github.com/saru-lang/saru/guide"
	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/toolchain"
	"github.com/saru-lang/saru/pkg/verify"
)

var (
	inCode    = regexp.MustCompile("(?s)```sh\n(.*?)```|`([^`\n]+)`")
	aFlagMade = regexp.MustCompile(`flags\.(?:String|Bool)(?:Var)?\((?:\w+, )?"([\w-]+)"`)
)

// flagsOf gives the flags that each command takes, by asking the command itself.
func flagsOf(t *testing.T) map[string][]string {
	t.Helper()
	source, err := os.ReadFile("main.go")
	if err != nil {
		t.Fatal(err)
	}
	// A directory that is none, so that a command which got as far as that does nothing.
	t.Chdir(t.TempDir())
	out, errs := os.Stdout, os.Stderr
	defer func() { os.Stdout, os.Stderr = out, errs }()
	if os.Stdout, err = os.OpenFile(os.DevNull, os.O_WRONLY, 0); err != nil {
		t.Fatal(err)
	}
	os.Stderr = os.Stdout
	of := map[string][]string{}
	for _, m := range regexp.MustCompile(`(?m)^  ((?:pkg )?[a-z]+)`).FindAllStringSubmatch(usage, -1) {
		of[m[1]] = nil
	}
	for name := range of {
		if name == "version" {
			continue
		}
		for _, m := range aFlagMade.FindAllStringSubmatch(string(source), -1) {
			dash := "--"
			if len(m[1]) == 1 {
				dash = "-"
			}
			err := run(append(strings.Fields(name), dash+m[1], filepath.Join("none", "at", "all"), "-h"))
			if err == nil || !strings.Contains(err.Error(), "not defined: -"+m[1]) {
				if flag := dash + m[1]; !slices.Contains(of[name], flag) {
					of[name] = append(of[name], flag)
				}
			}
		}
	}
	return of
}

// The guide has every command and every flag, and none that saru does not know. So does
// the text that saru prints of itself.
func TestCommandsInTheGuide(t *testing.T) {
	of := flagsOf(t)
	if len(of["check"]) < 3 || !slices.Contains(of["build"], "-o") || slices.Contains(of["fmt"], "--json") {
		t.Fatalf("the flags are not read right: %v", of)
	}
	some := strings.Fields("--max-size --quiet --help") // of programs in the examples
	for _, flags := range of {
		some = append(some, flags...)
	}
	var all strings.Builder
	for _, page := range guide.Pages() {
		text, _ := guide.Page(page)
		all.WriteString(text)
		for i, line := range strings.Split(text, "\n") {
			for _, m := range inCode.FindAllStringSubmatch(line, -1) {
				words := strings.Fields(m[2])
				if len(words) > 0 && page != "grammar" && regexp.MustCompile(`^--[a-z]`).MatchString(words[0]) {
					if flag, _, _ := strings.Cut(words[0], "="); !slices.Contains(some, flag) {
						t.Errorf("guide/%s.md:%d: no command has a flag %s", page, i+1, flag)
					}
				}
				if len(words) > 0 && words[0] == "saru" {
					words = words[1:]
				} else if len(words) < 2 || of[words[0]] == nil {
					continue
				}
				if len(words) == 0 {
					continue
				}
				name := words[0]
				if name == "pkg" && len(words) > 1 {
					name = "pkg " + words[1]
				}
				flags, known := of[name]
				if !known {
					t.Errorf("guide/%s.md:%d: saru has no command %s", page, i+1, name)
				}
				for _, w := range words[1:] {
					if strings.HasPrefix(w, "-") && !slices.Contains(flags, w) {
						t.Errorf("guide/%s.md:%d: saru %s has no flag %s", page, i+1, name, w)
					}
				}
				if name == "doc" && len(words) > 2 && words[1] == guide.First {
					if _, ok := guide.Page(words[2]); !ok && words[2] != "PAGE" {
						t.Errorf("guide/%s.md:%d: the guide has no page %s", page, i+1, words[2])
					}
				}
			}
		}
	}
	for name, flags := range of {
		if !strings.Contains(all.String(), "`saru "+name) {
			t.Errorf("the guide does not have the command %s", name)
		}
		for _, f := range flags {
			if !regexp.MustCompile("[` ]" + f + "[` ]").MatchString(all.String()) {
				t.Errorf("the guide does not have the flag %s of %s", f, name)
			}
			if !regexp.MustCompile(`[\[ ]` + f + `[\] ]`).MatchString(usage) {
				t.Errorf("the usage does not have the flag %s of %s", f, name)
			}
		}
	}
}

func TestDocOfGuideAndLibrary(t *testing.T) {
	t.Parallel()
	var out strings.Builder
	first, _ := guide.Page(guide.First)
	for _, page := range guide.Pages() {
		if page != guide.First && !strings.Contains(first, "\n| `"+page+"` | ") {
			t.Errorf("the first page does not say when to read %s", page)
		}
		out.Reset()
		if err := showGuide(&out, []string{page}, false); err != nil || !strings.HasPrefix(out.String(), "# ") || strings.Contains(out.String(), "<!--") {
			t.Errorf("the page %s: %v\n%.80s", page, err, out.String())
		}
		// A block within a list is as far to the right as the text of its entry.
		if at := regexp.MustCompile("(?m)^ {4,}```").FindString(out.String()); at != "" {
			t.Errorf("a note in %s leaves its blanks behind", page)
		}
	}
	if err := showGuide(io.Discard, []string{"nothing"}, false); err == nil || !strings.Contains(err.Error(), "coroutines") {
		t.Errorf("a page that is none: %v", err)
	}
	if err := showGuide(io.Discard, nil, true); err == nil {
		t.Error("the guide is no JSON")
	}
	out.Reset()
	if err := showLibrary(&out); err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{"\nstring ", "\nstd::net::http ", "\nstd::builtin::operators "} {
		if strings.Count(out.String(), want) != 1 {
			t.Errorf("saru doc std has %q not once", want)
		}
	}
	if strings.Contains(out.String(), "::internal::") {
		t.Error("saru doc std lists what programs cannot use")
	}
	for _, l := range library() {
		if l.Purpose == "" {
			t.Errorf("%s has no purpose", l.Name)
		}
	}
}

func TestDocNamesThePageOfAType(t *testing.T) {
	t.Parallel()
	for _, word := range []string{"Option", "Result", "Void", "Shared", "Atomic", "Channel", "Sender", "Receiver", "Coroutine"} {
		r, err := toolchain.Doc(word, "")
		if err != nil {
			t.Fatal(err)
		}
		if page, ok := guide.Page(r.Guide); !ok || !strings.Contains(strings.ToLower(page), strings.ToLower(word)) {
			t.Errorf("the page %q says nothing of %s", r.Guide, word)
		}
	}
	if r, err := toolchain.Doc("List", ""); err != nil || r.Guide != "" {
		t.Errorf("%v, %v", r, err)
	}
}

// A method is listed as one calls it, and what is called by the name of the type with that name.
func TestDocListsWhatCallsLookLike(t *testing.T) {
	t.Parallel()
	r, err := toolchain.Doc("Map", "")
	if err != nil {
		t.Fatal(err)
	}
	var text strings.Builder
	for _, e := range r.Exports {
		text.WriteString(e.Text + "\n")
	}
	for _, want := range []string{"(map: Map[K, V]).has[", "Map.findFirst[", "Map.new()"} {
		if !strings.Contains(text.String(), want) {
			t.Errorf("saru doc Map does not have %q", want)
		}
	}
	if strings.Contains(text.String(), "Map.has[") {
		t.Error("saru doc Map lists has as Map.has")
	}
}

// Check names the functions whose steps are not written, the costliest first and ten at most.
func TestSearchedNamesFunctions(t *testing.T) {
	t.Parallel()
	var claims []verify.Claim
	for i := range 12 {
		claims = append(claims, verify.Claim{Function: fmt.Sprintf("f%d", i), Pos: core.Pos{File: "a.sa", Line: i + 1}, Steps: i})
	}
	claims = append(claims, verify.Claim{Function: "f3", Pos: core.Pos{File: "a.sa", Line: 40}, Steps: 100}, verify.Claim{Function: "sum(a[i]) 4", Steps: 1000})
	var out strings.Builder
	searched(&out, claims)
	lines := strings.Split(strings.TrimSpace(out.String()), "\n")
	if len(lines) != 12 || lines[1] != "  f3: a.sa lines 4, 40" || lines[2] != "  f11: a.sa line 12" || !strings.HasPrefix(lines[11], "  and 2 more") {
		t.Errorf("got:\n%s", out.String())
	}
}
