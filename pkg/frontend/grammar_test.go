package frontend

import (
	"maps"
	"regexp"
	"slices"
	"strings"
	"testing"

	"github.com/saru-lang/saru/guide"
)

// The page that describes the grammar lists the words that cannot be names.
func TestGrammarListsReservedWords(t *testing.T) {
	page, _ := guide.Page("grammar")
	_, rest, _ := strings.Cut(page, "These words are never names:\n\n```\n")
	list, _, _ := strings.Cut(rest, "```")
	var words []string
	for _, w := range strings.Fields(strings.NewReplacer("as code", "", "as proof", "", "as neither", "").Replace(list)) {
		words = append(words, w)
	}
	slices.Sort(words)
	if want := slices.Sorted(maps.Keys(reserved)); !slices.Equal(words, want) {
		t.Errorf("the page has %v, and the compiler %v", words, want)
	}
}

// Each word of the language is used in the guide, in a program or in the text, besides the
// page of the grammar, which only lists it.
func TestGuideUsesReservedWords(t *testing.T) {
	later := strings.Fields("i8 i16 i32 f32 float Bytes")
	code := regexp.MustCompile("(?s)```.*?```|`[^`\n]+`")
	var all strings.Builder
	for _, name := range guide.Pages() {
		if page, _ := guide.Page(name); name != "grammar" {
			all.WriteString(strings.Join(code.FindAllString(page, -1), "\n"))
		}
	}
	for _, w := range slices.Sorted(maps.Keys(reserved)) {
		if !slices.Contains(later, w) && !regexp.MustCompile(`\b`+w+`\b`).MatchString(all.String()) {
			t.Errorf("the guide does not show the word %s", w)
		}
	}
}
