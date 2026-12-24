package toolchain

import (
	"strings"
	"testing"
)

// What a type says always holds of the value that it stands for has to be
// proved of the struct that stores it, and code that has such a value may use it.
func TestInvariantOfWhatATypeStandsFor(t *testing.T) {
	const spec = `type Few = List[int]:
    invariant len(self) <= 3

    fn new() -> Few:
        ensure result == []

    fn add(mut self, x: int):
        require len(self) < 3
        ensure self == old(self) + [x]

fn room(f: Few) -> int:
    ensure 0 <= result <= 3
`
	const code = `struct Few:
    items: List[int]

    self = self.items

    impl new() -> Few:
        return Few([])

    impl add(mut self, x: int):
        self.items.push(x)

    fn len(self) -> int:
        ensure result == len(self)
        return len(self.items)

impl room(f: Few) -> int:
    return 3 - f.len()
`
	if r := check(t, map[string]string{"spec.sa": spec, "few.sa": code}); !r.OK {
		t.Fatal(r.Diagnostics)
	}
	loose := strings.Replace(spec, "        require len(self) < 3\n", "", 1)
	if r := check(t, map[string]string{"spec.sa": loose, "few.sa": code}); r.OK {
		t.Fatal("a value that breaks the invariant can be made")
	}
	if r := check(t, map[string]string{"spec.sa": spec, "few.sa": "\n"}); r.OK {
		t.Fatal("nothing stores the values")
	}
}
