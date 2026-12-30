package toolchain

import (
	"testing"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/ir"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/std"
)

// The compiler knows how long a list is that nothing was put into, and not that n cannot be both 0
// and 3. What stands behind that never runs, and computes with fewer elements than none.
func TestPartsOfListsThatAreKnownToBeEmpty(t *testing.T) {
	t.Parallel()
	const code = `impl f(xs: List[int]) -> List[int]:
    mut out: List[int] = []
    empty: List[int] = []
    text: bytes = []
    n = len(xs)
    if n >= 3 and n == len(empty):
        rest = empty[3:].clone()
        out.append(rest)
    if n >= 2 and n == len(text):
        out.push(1 if text[2:] == xs2(xs) else 0)
        out.push(1 if text[2:] == text else 0)
    return out
fn xs2(xs: List[int]) -> bytes:
    return [x & 255 for x in xs]
`
	prog, d := frontend.Load(&frontend.Package{Files: map[string]string{"a.sa": code, "spec.sa": randomSpec}, Shown: true}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	for _, target := range Targets {
		for _, without := range [][]string{nil, {"thread"}, ir.Passes} {
			if _, err := executable(prog, prog.Fn("f"), native.Options{Target: target, Without: without}); err != nil {
				t.Errorf("%s without %v: %v", target, without, err)
			}
		}
	}
}
