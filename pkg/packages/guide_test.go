package packages

import (
	"regexp"
	"testing"

	"github.com/saru-lang/saru/guide"
)

// What the guide shows of a saru.toml is one.
func TestManifestInTheGuide(t *testing.T) {
	t.Parallel()
	page, _ := guide.Page("programs")
	blocks := regexp.MustCompile("(?s)```toml\n(.*?)```").FindAllStringSubmatch(page, -1)
	if len(blocks) == 0 {
		t.Fatal("the guide shows no saru.toml")
	}
	for _, b := range blocks {
		m, err := parse(b[1], "")
		if err != nil {
			t.Fatal(err)
		}
		if len(m.needs) != 2 {
			t.Errorf("the package needs %v", m.needs)
		}
	}
}
