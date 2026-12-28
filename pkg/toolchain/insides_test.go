package toolchain

import (
	"strings"
	"testing"
)

// Whoever uses a Map or another type of the library knows what it stands for, and cannot name
// its table. So a message speaks of the value and not of what is stored in it.
func TestMessagesAboutValuesWithATable(t *testing.T) {
	t.Parallel()
	const spec = `
type Value = Null | Object(members: Map[string, Value])

type Box(amounts: Map[string, int])

fn count(box: Box) -> int:
    return len(box.amounts) + 1

fn put(box: Box, key: string) -> Box:
    return Box(box.amounts.put(key, 1))

fn held(value: Value) -> int:
    ensure result >= 1
`
	const code = `
use std::collections::deque
use std::collections::sorted

impl count(box: Box) -> int:
    return len(box.amounts)
impl put(box: Box, key: string) -> Box:
    mut amounts = box.amounts.clone()
    amounts.put(key.clone(), 2)
    return Box(amounts)
impl held(value: Value) -> int:
    match value:
        case Object(members): return len(members)
        case _: return 1

fn grown(mut amounts: Map[string, int]):
    ensure len(amounts) == len(old(amounts)) + 1
    amounts.put("a", 1)
fn queued(mut waiting: deque.Deque[int], chosen: Set[int]):
    ensure len(waiting) == len(chosen)
    waiting.pushBack(1)
fn ordered(mut byKey: sorted.Map[int, int]) -> int:
    ensure result == byKey.len() and byKey.get(1) == Some(2)
    byKey.put(1, 3)
    return byKey.len()
fn twice(mut amounts: Map[string, int]):
    ensure amounts == old(amounts)
    amounts.put("a", 1)
    amounts.put("b", 2)
`
	want := map[string][2]string{
		"count":   {"Map.len(…) == len(box.amounts) + 1", `count(Box([])) returns 0, but the spec says 1`},
		"put":     {"Box(amounts) == Box(Map.put(box.amounts, key, 1))", `put(Box([]), "") returns Box([Map.Entry("", 2)]), but the spec says Box([Map.Entry("", 1)])`},
		"held":    {"1 <= Map.len(…)", "held(Object([])) returns 0"},
		"grown":   {"len(amounts) == len(old(amounts)) + 1", ""},
		"queued":  {"len(waiting) == len(chosen)", "queued([], []) returns [1]"},
		"ordered": {"sorted.get(byKey, 1) == Some(2)", "ordered([]) returns"},
		"twice":   {"amounts == old(amounts)", "twice([]) returns [Map.Entry("},
	}
	r := check(t, map[string]string{"spec.sa": spec, "a.sa": code})
	met := map[string]bool{}
	for _, d := range r.Diagnostics {
		w, ok := want[d.Function]
		if !ok {
			t.Errorf("%s", d)
			continue
		}
		met[d.Function] = true
		if d.Goal != w[0] || !strings.Contains(d.Counterexample, w[1]) {
			t.Errorf("%s has the goal %q and the counterexample %q", d.Function, d.Goal, d.Counterexample)
		}
		for _, s := range append(d.Facts, d.Goal, d.Counterexample) {
			for _, inside := range []string{".items", ".slots", "complete", ".root", "ringValues", "self", "False", "True"} {
				if strings.Contains(s, inside) {
					t.Errorf("%s speaks of %s: %s", d.Function, inside, s)
				}
			}
		}
	}
	for f := range want {
		if !met[f] {
			t.Errorf("%s is not refused", f)
		}
	}
}

// The module of such a type sees all of it, and so do messages about its own code.
func TestMessagesAboutValuesOfTheirOwnModule(t *testing.T) {
	t.Parallel()
	const spec = "type Tally(total: int):\n    fn add(mut self, amount: int):\n        require 0 <= amount <= 9 and 0 <= self.total <= 9\n        ensure self.total == old(self).total + amount\n"
	const code = "impl Tally:\n    left: int\n    right: int\n    represents Tally(self.left + self.right)\n    invariant 0 <= self.left <= 99 and 0 <= self.right <= 99\n    impl add(mut self, amount: int):\n        self.left += 1\n"
	r := check(t, map[string]string{"spec.sa": spec, "a.sa": code})
	said := ""
	for _, d := range r.Diagnostics {
		said += d.Goal + "\n" + d.Counterexample + "\n"
	}
	if !strings.Contains(said, "self.left") || !strings.Contains(said, "Tally.add(Tally(") {
		t.Errorf("the messages are\n%s", said)
	}
}
