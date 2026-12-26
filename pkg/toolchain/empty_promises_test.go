package toolchain

import (
	"strings"
	"testing"
)

const store = `type Store(%s):
    fn save(mut self, x: int):
        ensure self.items == old(self).items + [x]

fn new() -> Store:
    ensure result.items == []
`

const forgetful = `
    represents Store(%s)

    impl save(mut self, x: int):
        proof:
            self.items = self.items + [x]

    fn start() -> Store:
        ensure result == Store([])
        return Store(%s)

impl new() -> Store:
    return Store.start()
`

const inner = `type Inner(ghost items: List[int])

impl Inner:
    used: int
    ghost items: List[int]

    represents Inner(self.items)

    fn start() -> Inner:
        ensure result == Inner([])
        return Inner(0, [])

    fn note(mut self, x: int):
        ensure self.items == old(self).items + [x]
        proof:
            self.items = self.items + [x]

impl Store:
    inner: Inner

    represents Store(self.inner.items)

    impl save(mut self, x: int):
        self.inner.note(x)

    fn start() -> Store:
        ensure result == Store([])
        return Store(Inner.start())

impl new() -> Store:
    return Store.start()
`

// A promise that is proved and says nothing is refused, and one that says so in
// spec.sa where people read it is not.
func TestPromisesThatSayNothing(t *testing.T) {
	t.Parallel()
	spec := func(fields string) string { return strings.Replace(store, "%s", fields, 1) }
	code := func(fields, means, first string) string {
		return "impl Store:\n" + fields + strings.Replace(strings.Replace(forgetful, "%s", means, 1), "%s", first, 1)
	}
	sleeps := "use std::time\n\nimpl answer() -> int:\n    while true:\n        woke = time.sleep(time.second)\n        if woke is Ok and woke is Err:\n            return 0\n"
	for _, c := range []struct{ name, spec, code, refused string }{
		{"a field that no code holds",
			spec("items: List[int]"), code("    used: int\n    ghost items: List[int]\n", "self.items", "0, []"), "ghost-field"},
		{"the same, and the type says so",
			spec("ghost items: List[int]"), code("    used: int\n    ghost items: List[int]\n", "self.items", "0, []"), ""},
		{"a field that no code holds, in a struct with the fields of its type",
			spec("items: List[int]"), "impl Store:\n    ghost items: List[int]\n" + strings.Replace(strings.Replace(forgetful, "    represents Store(%s)\n\n", "", 1), "%s", "[]", 1), "ghost-field"},
		{"a field that a type of the code hides",
			spec("items: List[int]"), inner, "ghost-field"},
		{"a field that a function of the code hides",
			spec("items: List[int]"), "fn same(xs: List[int]) -> List[int]:\n    return xs\n\n" +
				code("    used: int\n    ghost items: List[int]\n", "same(self.items)", "0, []"), "ghost-field"},
		{"a list of values whose type says so",
			"use std::crypto::sha256\n\ntype Pool(hashes: List[sha256.Hash], n: int)\n\nfn new() -> Pool:\n    ensure result == Pool([], 0)\n",
			"use std::crypto::sha256\n\nimpl Pool:\n    kept: List[sha256.Hash]\n    many: int\n\n    represents Pool(self.kept, self.many)\n\n    fn start() -> Pool:\n        ensure result == Pool([], 0)\n        return Pool([], 0)\n\nimpl new() -> Pool:\n    return Pool.start()\n", ""},
		{"a function that sleeps for ever",
			"fn answer() -> int:\n    ensure result == 42 and result == 43\n", sleeps, "never-returns"},
		{"one that calls such a function",
			"fn answer() -> int:\n    ensure result == 42\n",
			"use std::time\n\nimpl answer() -> int:\n    rest()\n    return 0\n\nfn rest():\n    ensure false\n    while true:\n        woke = time.sleep(time.second)\n        if woke is Ok and woke is Err:\n            return\n", "never-returns"},
		{"one that says it",
			"fn answer() -> int:\n    ensure false\n", sleeps, ""},
		{"a require that nothing meets",
			"fn odd(x: int) -> int:\n    require x > 5 and x < 3\n    ensure result == x + 100\n", "impl odd(x: int) -> int:\n    return 0\n", "unmet-require"},
		{"a law about nothing",
			"law odd(x: int):\n    require x > 5 and x < 3\n    ensure x == 100\n", "proof odd(x: int):\n    pass\n", "unmet-require"},
		{"a lemma about what cannot be",
			"fn one() -> int:\n    return 1\n", "lemma odd(x: int):\n    require x > 5 and x < 3\n    ensure false\n    pass\n", ""},
	} {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			r := check(t, map[string]string{"spec.sa": c.spec, "a.sa": c.code})
			var codes []string
			for _, d := range r.Diagnostics {
				codes = append(codes, d.Code)
			}
			if got := strings.Join(codes, " "); got != c.refused {
				t.Errorf("refused for %q, not %q: %v", got, c.refused, r.Diagnostics)
			}
		})
	}
}

// A function that may return, but waits in a loop that nothing shows to end, is
// right and is pointed out.
func TestWaitsArePointedOut(t *testing.T) {
	t.Parallel()
	r := check(t, map[string]string{
		"spec.sa": "fn answer() -> int:\n    ensure result == 42\n\nfn other() -> int:\n    ensure result == 1\n",
		"a.sa":    "use std::time\n\nimpl answer() -> int:\n    return slowly()\n\nfn slowly() -> int:\n    ensure result == 42\n    while true:\n        woke = time.sleep(time.second)\n        if woke is Err:\n            return 42\n\nimpl other() -> int:\n    return 1\n",
	})
	if !r.OK || len(r.Waits) != 1 || r.Waits[0].Function != "answer" || r.Waits[0].Loop.Line != 8 {
		t.Error(r.Diagnostics, r.Waits)
	}
}
