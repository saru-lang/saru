package std_test

import (
	"os"
	"testing"

	"github.com/saru-lang/saru/pkg/toolchain"
)

// The files of the library have the layout and the order that saru fmt gives them, so
// that it moves nothing but what a change is about.
func TestLibraryIsInOrder(t *testing.T) {
	entries, err := os.ReadDir(".")
	if err != nil {
		t.Fatal(err)
	}
	for _, e := range entries {
		if !e.IsDir() {
			continue
		}
		t.Run(e.Name(), func(t *testing.T) {
			t.Parallel()
			r, err := toolchain.Format(e.Name(), true)
			if err != nil {
				t.Fatal(err)
			}
			for _, f := range r.Files {
				t.Errorf("%s is not as saru fmt writes it", f.Name)
			}
		})
	}
}
