package toolchain

import (
	"path/filepath"
	"testing"

	"github.com/saru-lang/saru/pkg/native"
)

// What cut leaves is the first part, and what it takes away is given back.
func TestCuts(t *testing.T) {
	t.Parallel()
	dir := write(t, map[string]string{"spec.sa": `fn first(words: List[Bytes], n: int) -> List[Bytes]:
    require 0 <= n <= len(words)
    return words[:n]

fn run(n: int) -> int:
    require 0 <= n <= 4
    return n
`, "run.sa": `impl first(words: List[Bytes], n: int) -> List[Bytes]:
    mut out = words.clone()
    out.cut(n)
    return out

impl run(n: int) -> int:
    words: List[Bytes] = ["one".clone(), "two".clone(), "three".clone(), "four".clone()]
    mut some = first(words, n)
    if n == 4:
        assert some == words
        some.cut(4)
    mut text = "0123456789".clone()
    text.cut(n)
    text.push('x')
    assert text[n] == 'x'
    return len(some) if len(text) == n + 1 else 0
`})
	exe := filepath.Join(t.TempDir(), "run")
	if r, err := Build(dir, "run", exe, native.Options{CheckMemory: true, Target: tested(t)}); err != nil || !r.OK {
		t.Fatal(err, r)
	}
	for _, n := range []string{"0", "1", "4"} {
		if out, err := output(t, exe, n); err != nil || out != n+"\n" {
			t.Errorf("%q, %v", out, err)
		}
	}
}
