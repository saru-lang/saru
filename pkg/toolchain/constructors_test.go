package toolchain

import (
	"strings"
	"testing"
)

const slotsOfDay = `type Slot(from: int, to: int)

type Held = Free | Taken(by: Slot, times: int)

fn isFree(xs: List[int], slot: Slot) -> bool:
    return all(x not in xs for x in range(slot.from, slot.to))

fn isHeld(xs: List[int], held: Held) -> bool:
    return held is Taken and isFree(xs, held.by)

`

// What holds of all values holds of one, also where the values that it speaks of are only
// parts of others.
func TestAllThroughConstructors(t *testing.T) {
	t.Parallel()
	for name, c := range map[string][3]string{
		"a part":           {"all(isFree(xs, Slot(k, 7)) for k in range(n))", "0 <= s < n", "isFree(xs, Slot(s, 7))"},
		"in two parts":     {"all(not isFree(xs, Slot(k, k + n)) for k in range(n))", "0 <= s < n", "not isFree(xs, Slot(s, s + n))"},
		"a part of a part": {"all(isHeld(xs, Taken(Slot(2, k + 1), n)) for k in range(n))", "0 < s <= n", "isHeld(xs, Taken(Slot(2, s), n))"},
		"one more":         {"all(not isFree(xs, Slot(k, k + 9)) for k in range(s + 1, n))", "not isFree(xs, Slot(s, s + 9))", "all(not isFree(xs, Slot(k, k + 9)) for k in range(s, n))"},
		"by a name":        {"all(isFree(xs, Slot(k, 7)) for k in range(n))", "0 <= s < n and slot == Slot(s, 7)", "isFree(xs, slot)"},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			lemma := "lemma holds(xs: List[int], n: int, s: int, slot: Slot):\n    require " + c[0] + "\n    require " + c[1] + "\n    ensure " + c[2] + "\n    pass\n"
			if r := check(t, map[string]string{"a.sa": slotsOfDay + lemma}); !r.OK {
				t.Errorf("%v", r.Diagnostics)
			}
			wrong := strings.Replace(lemma, "require "+c[1], "require true", 1)
			if r := check(t, map[string]string{"a.sa": slotsOfDay + wrong}); r.OK {
				t.Error("it holds without a reason")
			}
		})
	}
}
