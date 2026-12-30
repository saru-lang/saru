package toolchain

import (
	"os"
	"testing"
)

// Each function of this program is there for a pass of the compiler or for two. They do the same
// after every one of them, also with words that the program does not have, and give what the
// interpreter gives.
func TestEveryPassKeepsWhatFunctionsDo(t *testing.T) {
	t.Parallel()
	code, err := os.ReadFile("testdata/passes.sa")
	if err != nil {
		t.Fatal(err)
	}
	inputs := [][]int64{{1, 2, 3, 4, 5, 6, 7, 8, 9}, {97, 98, 101, 44, 48, 57, -3, 300}, {}, {-1, 1 << 62, 105, 44}}
	c, err := compared(string(code), inputs)
	if err != nil {
		t.Fatal(err)
	}
	c.passes = true
	if ran, at, wrong, err := c.differs(t.TempDir(), tested(t), nil); err != nil || wrong != "" || ran < len(inputs)-1 {
		t.Fatalf("%v: %s, %v, %d ran", at, wrong, err, ran)
	}
}
