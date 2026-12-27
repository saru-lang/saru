package toolchain

import (
	"fmt"
	"os"
	"strings"
	"testing"
)

// Each function is small and calls the one below it four times. If all of them
// went in place, the last would have sixty thousand blocks and take minutes to make.
func TestSmallFunctionsDoNotMultiply(t *testing.T) {
	t.Parallel()
	var code strings.Builder
	code.WriteString("fn f0(n: int) -> int:\n    require 0 <= n < 1000\n    ensure 0 <= result < 1000\n    if n % 7 == 3:\n        return n // 2\n    return (n * 5 + 1) % 1000\n\n")
	for i := 1; i <= 7; i++ {
		fmt.Fprintf(&code, "fn f%d(n: int) -> int:\n    require 0 <= n < 1000\n    ensure 0 <= result < 1000\n    return f%d(f%d(f%d(f%d(n))))\n\n", i, i-1, i-1, i-1, i-1)
	}
	code.WriteString("impl run(n: int) -> int:\n    return f7(n % 1000 if n > 0 else 0)\n")
	exe := program(t, code.String(), "fn run(n: int) -> int:\n    ensure true\n", "run")
	at, err := os.Stat(exe)
	if err != nil {
		t.Fatal(err)
	}
	if at.Size() > 2<<20 {
		t.Errorf("the program has %d bytes", at.Size())
	}
	f := 12
	for range 1 << 14 {
		if f%7 == 3 {
			f /= 2
		} else {
			f = (f*5 + 1) % 1000
		}
	}
	got, err := output(t, exe, "12")
	if want := fmt.Sprint(f); err != nil || strings.TrimSpace(got) != want {
		t.Errorf("got %s and %v, want %s", got, err, want)
	}
}
