package main

import (
	"regexp"
	"slices"
	"strings"
	"testing"

	"github.com/saru-lang/saru/guide"
	"github.com/saru-lang/saru/std"
)

var (
	fences   = regexp.MustCompile("(?ms)^ *```.*?^ *```$")
	notes    = regexp.MustCompile(`(?s)<!--.*?-->`)
	inline   = regexp.MustCompile("`([^`\n]+)`")
	usePath  = regexp.MustCompile(`\bstd(?:::\w+)+`)
	member   = regexp.MustCompile(`(?:^|[^\w.:"])([A-Za-z]\w*)\.([A-Za-z]\w*)`)
	called   = regexp.MustCompile(`\.([a-z]\w*)\(`)
	declared = regexp.MustCompile(`\b(?:fn|impl|proof|law|lemma) (\w+)`)
	embedded = regexp.MustCompile(`"[^"]*"`)
)

// What values of the types that only the compiler knows can do.
var ofLanguage = strings.Fields(`append clear clone close now pop push receive replace reserve result send set swap truncate wait with`)

// proseOf gives a page with every character that is no prose as a blank, so that the lines
// keep their numbers.
func proseOf(text string) string {
	blank := func(s string) string {
		return strings.Map(func(r rune) rune {
			if r == '\n' {
				return r
			}
			return ' '
		}, s)
	}
	return fences.ReplaceAllStringFunc(notes.ReplaceAllStringFunc(text, blank), blank)
}

// Each name of the library in the text of the guide is there. Its programs are checked by
// pkg/toolchain. The guide calls no variable of an example as a module is called, so what
// stands before the dot tells which is meant.
func TestNamesInTheGuide(t *testing.T) {
	t.Parallel()
	has := map[string]map[string]bool{} // by the word that stands before the dot
	methods := map[string]bool{}
	for _, name := range ofLanguage {
		methods[name] = true
	}
	add := func(of, name string) {
		if has[of] == nil {
			has[of] = map[string]bool{}
		}
		has[of][name] = true
	}
	for _, m := range library(t) {
		word := m.Name[strings.LastIndex(m.Name, "::")+1:]
		if m.Type != "" {
			word = m.Type
		} else if word = strings.TrimPrefix(word, ":"); has[word] == nil {
			has[word] = map[string]bool{}
		}
		each(m.Items, func(i *Item) {
			add(word, i.Name)
			if i.Of != "" {
				add(i.Of, i.Name)
			}
			if i.Kind == aMethod || i.Kind == aFunction {
				methods[i.Name] = true
			}
		})
	}
	for _, name := range strings.Fields("abs bits ceil floor fma isNan ofBits sqrt trunc") {
		add("f64", name) // these are instructions of the processor
	}
	modules := std.Modules()
	for _, page := range guide.Pages() {
		text, _ := guide.Source(page)
		own := map[string]bool{}
		for _, m := range declared.FindAllStringSubmatch(text, -1) {
			own[m[1]] = true
		}
		for i, line := range strings.Split(proseOf(text), "\n") {
			complain := func(name string) { t.Errorf("guide/%s.md:%d: there is no %s", page, i+1, name) }
			for _, m := range inline.FindAllStringSubmatch(line, -1) {
				code := m[1]
				for _, name := range usePath.FindAllString(code, -1) {
					if !slices.Contains(modules, name) || !std.Public(name) {
						complain(name)
					}
				}
				code = embedded.ReplaceAllString(code, `""`)
				for _, n := range member.FindAllStringSubmatch(code, -1) {
					of := has[n[1]]
					if of != nil && !of[n[2]] {
						complain(n[1] + "." + n[2])
					}
					if of != nil {
						code = strings.Replace(code, n[1]+"."+n[2], "", 1)
					}
				}
				for _, n := range called.FindAllStringSubmatch(code, -1) {
					if !methods[n[1]] && !own[n[1]] {
						complain("method " + n[1])
					}
				}
			}
		}
	}
}
