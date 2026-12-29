package toolchain

import (
	"fmt"
	"maps"
	"regexp"
	"slices"
	"strings"
	"testing"

	"github.com/saru-lang/saru/guide"
	"github.com/saru-lang/saru/pkg/packages"
	"github.com/saru-lang/saru/pkg/verify"
)

// The guide shows programs as an agent would write them, and each of them is checked. What
// stands behind the word python is the file that a block belongs to:
//
//	```python spec.sa    begins a package
//	```python shop.sa    is another file of it, or takes the place of the one of that name
//	```text              is what check says of the package so far, which is refused
//
// A package ends with its section. What a block lacks stands in a note ahead of it, which
// saru doc guide leaves out:
//
//	<!-- shop.sa         more of a file: a line that says ... is where the block goes, and
//	TEXT -->             without such a line it is another file, or stands above the block
//	<!-- alone -->       the block begins a package
//	<!-- not checked: WHY -->
type shownPackage struct {
	at    string // the page and the line
	files map[string]string
	said  []string // what check says of it; it is proved without this
}

var (
	fenceOf = regexp.MustCompile("^( *)```(.*)$")
	noteOf  = regexp.MustCompile(`(?s)^<!-- *(\S+?)(?::| |\n)(.*?)\n? *-->$`)
)

// shownIn takes a page apart. It gives what is wrong with its form as well.
func shownIn(page, text string) (all []*shownPackage, wrong []string) {
	lines := strings.Split(text, "\n")
	var now *shownPackage
	var notes [][2]string
	for i := 0; i < len(lines); i++ {
		at := fmt.Sprintf("guide/%s.md:%d", page, i+1)
		complain := func(format string, args ...any) {
			wrong = append(wrong, at+": "+fmt.Sprintf(format, args...))
		}
		line := strings.TrimSpace(lines[i])
		if strings.HasPrefix(line, "<!--") {
			indent, _, _ := strings.Cut(lines[i], "<")
			note := line
			for !strings.HasSuffix(note, "-->") && i+1 < len(lines) {
				i++
				note += "\n" + strings.TrimPrefix(lines[i], indent)
			}
			m := noteOf.FindStringSubmatch(note)
			if m == nil {
				complain("a note of another form")
				continue
			}
			notes = append(notes, [2]string{m[1], m[2]})
			continue
		}
		m := fenceOf.FindStringSubmatch(lines[i])
		if m == nil {
			if strings.HasPrefix(line, "#") {
				now = nil
			}
			if line != "" && len(notes) > 0 {
				complain("the note above belongs to no block")
				notes = nil
			}
			continue
		}
		var block strings.Builder
		for i++; i < len(lines) && strings.TrimSpace(lines[i]) != "```"; i++ {
			block.WriteString(strings.TrimPrefix(lines[i], m[1]) + "\n")
		}
		given := notes
		notes = nil
		kind, file, _ := strings.Cut(m[2], " ")
		switch {
		case len(given) > 0 && given[0][0] == "not":
			if why, ok := strings.CutPrefix(strings.TrimSpace(given[0][1]), "checked:"); !ok || len(strings.TrimSpace(why)) < 10 {
				complain("a block that is not checked needs a reason")
			}
		case kind == "text":
			if now == nil {
				complain("there is no package that check could say this of")
				continue
			}
			now.said = strings.Split(strings.TrimSpace(block.String()), "\n")
		case kind != "python":
			// The commands and saru.toml have tests of their own.
			if kind != "sh" && kind != "toml" && (kind != "" || page != "grammar") {
				complain("a block of %q is neither checked nor says why", kind)
			}
		case file == "":
			complain("a program that does not name its file")
		default:
			before := map[string]string{}
			if now != nil && file != "spec.sa" && (len(given) == 0 || given[0][0] != "alone") {
				before = now.files
			}
			now = &shownPackage{at: at, files: maps.Clone(before)}
			if _, again := before[file]; !again && len(before) > 0 {
				// The package has one more file, so what it was without it does not count.
				if last := all[len(all)-1]; len(last.said) == 0 {
					all = all[:len(all)-1]
				}
			}
			delete(now.files, file)
			body, above := block.String(), ""
			for _, n := range given {
				switch {
				case n[0] == "alone":
				case n[0] != file:
					now.files[n[0]] = n[1] + "\n"
				default:
					if around, ok := within(n[1], body); ok {
						body = around
					} else {
						above += n[1] + "\n"
					}
				}
			}
			now.files[file] = above + body
			all = append(all, now)
		}
	}
	return all, wrong
}

// within puts a block in the place of a line that says "..." and nothing else.
func within(around, block string) (string, bool) {
	m := regexp.MustCompile(`(?m)^( *)\.\.\.$`).FindStringSubmatchIndex(around)
	if m == nil {
		return "", false
	}
	indent := around[m[2]:m[3]]
	var in strings.Builder
	for line := range strings.Lines(strings.TrimSuffix(block, "\n")) {
		if strings.TrimSpace(line) != "" {
			in.WriteString(indent)
		}
		in.WriteString(line)
	}
	return around[:m[0]] + in.String() + around[m[1]:] + "\n", true
}

func TestGuideExamples(t *testing.T) {
	t.Parallel()
	for _, page := range guide.Pages() {
		text, _ := guide.Source(page)
		all, wrong := shownIn(page, text)
		for _, w := range wrong {
			t.Error(w)
		}
		for _, p := range all {
			t.Run(p.at[len("guide/"):], func(t *testing.T) {
				t.Parallel()
				r := check(t, p.files)
				if r.OK && slices.ContainsFunc(slices.Collect(maps.Keys(p.files)), func(n string) bool { return strings.HasPrefix(n, "tests/") }) {
					r = checkedTests(t, p.files)
				}
				var said strings.Builder
				for _, d := range r.Diagnostics {
					fmt.Fprintf(&said, "%v\n  goal: %s\n  note: %s\n  counterexample: %s\n  too weak: %s\n  lacks a require: %s\n", d, d.Goal, d.Note, d.Counterexample, d.Weak, d.Lacks)
				}
				if r.Enough {
					said.WriteString("with these lines it passes:\n")
				}
				for _, d := range r.Diagnostics {
					for _, e := range d.Edits {
						fmt.Fprintf(&said, "  %s %s:%d\n%s\n", map[bool]string{true: "in place of", false: "ahead of"}[e.Instead], e.File, e.Line, e.Text)
					}
				}
				for _, u := range r.Unsaid {
					fmt.Fprintf(&said, "unsaid: %s promises nothing about %s\n", u.Function, strings.Join(u.About, " and "))
				}
				for _, h := range r.Style {
					fmt.Fprintln(&said, h)
				}
				if len(p.said) == 0 {
					if len(r.Diagnostics)+len(r.Style) > 0 {
						t.Errorf("%s shows a program that is refused:\n%s\n%s", p.at, &said, listing(p.files))
					}
					return
				}
				for _, line := range p.said {
					if !strings.Contains(said.String(), strings.TrimSpace(line)) {
						t.Errorf("%s: the page says %q, and check says\n%s", p.at, line, &said)
					}
				}
			})
		}
	}
}

// checkedTests checks the tests of a package and runs none.
func checkedTests(t *testing.T, files map[string]string) *Result {
	t.Helper()
	dir := write(t, files)
	root, err := packages.Tests(dir)
	if err != nil {
		t.Fatal(err)
	}
	r, err := checkTests(dir, root, hasMain(dir))
	if err != nil {
		t.Fatal(err)
	}
	return r
}

func listing(files map[string]string) string {
	var out strings.Builder
	for name, text := range files {
		fmt.Fprintf(&out, "--- %s\n%s", name, text)
	}
	return out.String()
}

// The guide promises that these steps need no search.
func TestStepsOfTheGuideAlwaysPass(t *testing.T) {
	t.Parallel()
	text, _ := guide.Source("proofs")
	all, _ := shownIn("proofs", text)
	found := 0
	for _, p := range all {
		if p.files["steps.sa"] == "" {
			continue
		}
		found++
		r := check(t, p.files)
		for _, c := range r.Searched {
			if verify.IsWritten(c.Function) { // the others show what the compiler says of a sum or a list
				t.Errorf("%s: searched for %v", p.at, c)
			}
		}
		if !r.OK {
			t.Errorf("%s: %v", p.at, r.Diagnostics)
		}
	}
	if found < 2 {
		t.Errorf("the steps stand in %d packages", found)
	}
}
