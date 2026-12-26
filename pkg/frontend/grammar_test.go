package frontend

import (
	"maps"
	"os"
	"slices"
	"strings"
	"testing"
)

// The page that describes the grammar lists the words that cannot be names.
func TestGrammarListsReservedWords(t *testing.T) {
	page, err := os.ReadFile("../../skills/saru/references/grammar.md")
	if err != nil {
		t.Fatal(err)
	}
	_, rest, _ := strings.Cut(string(page), "These words are never names:\n\n```\n")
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
