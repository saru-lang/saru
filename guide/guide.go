// Package guide holds what an agent reads before it writes Saru. The pages come with the
// toolchain, so they are always those of the version at hand.
package guide

import (
	"embed"
	"regexp"
	"strings"
)

// First is the page to begin with.
const First = "guide"

//go:embed *.md
var files embed.FS

// notes tell the tests what an example lacks. They are not for the reader.
var notes = regexp.MustCompile(`(?ms)^ *<!--.*?-->\n`)

// Page gives a page as a reader sees it, or false if there is none of this name.
func Page(name string) (string, bool) {
	text, ok := Source(name)
	return notes.ReplaceAllString(text, ""), ok
}

// Source gives a page as it is written, with the notes for the tests.
func Source(name string) (string, bool) {
	b, err := files.ReadFile(name + ".md")
	return string(b), err == nil
}

// Pages lists the names of all pages, the first one first.
func Pages() []string {
	entries, _ := files.ReadDir(".") // what is embedded can be read
	out := []string{First}
	for _, e := range entries {
		if name := strings.TrimSuffix(e.Name(), ".md"); name != First {
			out = append(out, name)
		}
	}
	return out
}
