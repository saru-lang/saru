package toolchain

import (
	"strings"
	"testing"
)

// A Heap, a Deque and a big.Int stand for what represents computes. The program compares all
// that they store, so two that are equal stand for the same, and of two that differ nothing is
// known: two heaps with the same elements may have them in another order.
func TestWhatIsComputedMayBeStoredInManyWays(t *testing.T) {
	t.Parallel()
	const uses = "use std::collections::deque\nuse std::collections::heap\nuse std::collections::sorted\nuse std::math::big\n\n"
	const types = "type Row(n: int, heap: heap.Heap[int]) implements Clone\n\ntype Choice = Nothing | With(heap: heap.Heap[int], n: int) implements Clone\n\ntype Tree = Leaf | Fork(heap: heap.Heap[int], more: List[Tree]) implements Clone\n\n"
	for name, of := range map[string]string{
		"a Heap":                "heap.Heap[int]",
		"a Deque":               "deque.Deque[int]",
		"a big.Int":             "big.Int",
		"a sorted Map":          "sorted.Map[int, int]",
		"in a list":             "List[heap.Heap[int]]",
		"in an Option":          "Option[heap.Heap[int]]",
		"in a record":           "Row",
		"in a list of records":  "List[Row]",
		"in one case":           "Choice",
		"in one with itself":    "Tree",
		"in a Shared":           "Shared[heap.Heap[int]]",
		"in a Deque":            "deque.Deque[heap.Heap[int]]",
		"as the value of a Map": "Map[int, heap.Heap[int]]",
	} {
		for what, c := range map[string]struct {
			code  string
			holds bool
		}{
			"equal":               {"    ensure result implies a == b\n    return a == b\n", true},
			"no more than equal":  {"    ensure a == b implies result\n    return a == b\n", false},
			"told apart":          {"    ensure result implies a != b\n    return a != b\n", false},
			"not told apart":      {"    ensure a != b implies result\n    return a != b\n", true},
			"not found in a list": {"    ensure a == b implies result\n    return a in [b.clone()]\n", false},
			"no more by its hash": {"    ensure a == b implies result\n    return hash(a) == hash(b)\n", false},
			"no false":            {"    ensure 1 == 2\n    return a == b\n", false},
			"no false beside it":  {"    ensure result\n    if a != b:\n        proof:\n            assert a != b\n        return true\n    return true\n", false},
		} {
			t.Run(name+" "+what, func(t *testing.T) {
				t.Parallel()
				r := check(t, map[string]string{"a.sa": uses + types + "fn told(a: " + of + ", b: " + of + ") -> bool:\n" + c.code})
				if r.OK != c.holds || !c.holds && r.Diagnostics[0].Code != "unproved" {
					t.Errorf("proved %v: %v", r.OK, r.Diagnostics)
				}
			})
		}
	}
	const besideSpec = "type Own(small: int):\n    fn small(self) -> int:\n        ensure result == self.small\n"
	const beside = `impl Own:
    small: int
    more: int

    represents Own(self.small)

    impl small(self) -> int:
        return self.small

    fn told(self, a: Both, b: Both) -> int:
        if a == b:
            assert a.own.more == b.own.more
            return 1
        return self.more

type Both(heap: heap.Heap[int], own: Own)
`
	for name, c := range map[string]struct{ spec, code, want string }{
		"two heaps in another order": {"", `fn told() -> int:
    ensure result == 0
    a = heap.Heap[int].from([1, 2, 3])
    b = heap.Heap[int].from([1, 3, 2])
    proof:
        assert a == b
    return 0 if a == b else 1
`, "unproved"},
		"as a key":                     {"", "fn told(m: Map[heap.Heap[int], int], key: heap.Heap[int]) -> bool:\n    return m.has(key)\n", "compared"},
		"in a record as a key":         {"", "fn told(s: Set[Row], row: Row) -> bool:\n    return row in s\n", "compared"},
		"looked for in a list":         {"", "fn told(of: List[big.Int], n: big.Int) -> bool:\n    ensure result implies n in of\n    return of.index(n) is Some\n", "compared"},
		"as JSON":                      {"", "use std::encoding::json\n\ntype Kept(n: int, heap: heap.Heap[int]) implements json.Coded\n\nfn told(a: Kept, b: Kept) -> bool:\n    ensure a == b implies result\n    return json.encode(a) == json.encode(b)\n", "derive"},
		"JSON of the same without it":  {"", "use std::encoding::json\n\ntype Kept(n: int, heap: List[int]) implements json.Coded\n\nfn told(a: Kept, b: Kept) -> bool:\n    ensure a == b implies result\n    return json.encode(a) == json.encode(b)\n", ""},
		"as text":                      {"", "fn told(a: heap.Heap[int], b: heap.Heap[int]) -> bool:\n    ensure a == b implies result\n    return f\"{a}\" == f\"{b}\"\n", "type"},
		"by an order it has not":       {"", "fn told(a: heap.Heap[int], b: heap.Heap[int]) -> bool:\n    ensure a == b implies not result\n    return a < b\n", "type"},
		"by an order that is promised": {"", "fn told(a: big.Int, b: big.Int) -> bool:\n    ensure result == (a < b)\n    return a < b\n", ""},
		"behind an interface":          {"", "fn same[T](a: T, b: T) -> bool:\n    ensure result == (a == b)\n    return a == b\n\nfn told(a: heap.Heap[int], b: heap.Heap[int]) -> bool:\n    return same(a, b)\n", "compared"},
		"what is hidden beside it":     {besideSpec, beside, "unproved"},
		"and what that shows":          {besideSpec, strings.ReplaceAll(beside, "a.own.more == b.own.more", "a.own.small == b.own.small and a.heap == b.heap"), ""},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			files := map[string]string{"a.sa": uses + types + c.code}
			if c.spec != "" {
				files = map[string]string{"spec.sa": uses + c.spec, "a.sa": uses + c.code}
			}
			r := check(t, files)
			if r.OK != (c.want == "") || !r.OK && r.Diagnostics[0].Code != c.want {
				t.Errorf("proved %v: %v", r.OK, r.Diagnostics)
			}
		})
	}
}
