package toolchain

import (
	"strings"
	"testing"
)

const tableLaws = `use std::container::set
use std::map

law same(m: map.Map[int, int], k: int, v: int):
    require map.unique(m)
    ensure map.get(map.put(m, k, v), k, 0) == v

law other(m: map.Map[int, int], k: int, v: int, j: int):
    require map.unique(m) and j != k
    ensure map.get(map.put(m, k, v), j, 0) == map.get(m, j, 0)

law hasSame(m: map.Map[int, int], k: int, v: int):
    ensure map.has(map.put(m, k, v), k)

law hasOther(m: map.Map[int, int], k: int, v: int, j: int):
    require j != k
    ensure map.has(map.put(m, k, v), j) == map.has(m, j)

law gone(m: map.Map[int, int], k: int):
    require map.unique(m)
    ensure not map.has(map.remove(m, k), k)

law goneOther(m: map.Map[int, int], k: int, j: int):
    require j != k
    ensure map.has(map.remove(m, k), j) == map.has(m, j)

law goneMissing(m: map.Map[int, int], k: int):
    require map.unique(m)
    ensure map.get(map.remove(m, k), k, 7) == 7

law kept(m: map.Map[int, int], k: int, j: int):
    require map.unique(m)
    require j != k
    ensure map.get(map.remove(m, k), j, 0) == map.get(m, j, 0)

law added(s: set.Set[int], x: int):
    ensure x in set.withValue(s, x)

law addedOther(s: set.Set[int], x: int, y: int):
    require x != y
    ensure (y in set.withValue(s, x)) == (y in s)

law removed(s: set.Set[int], x: int):
    require set.isUnique(s)
    ensure not (x in set.without(s, x, len(s)))

law removedOther(s: set.Set[int], x: int, y: int):
    require x != y
    ensure (y in set.without(s, x, len(s))) == (y in s)

law stillUnique(m: map.Map[int, int], k: int, v: int):
    require map.unique(m)
    ensure map.unique(map.put(m, k, v))

law stillUniqueRemoved(m: map.Map[int, int], k: int):
    require map.unique(m)
    ensure map.unique(map.remove(m, k))
`

const tableProofs = `proof same(m: map.Map[int, int], k: int, v: int):
    pass

proof other(m: map.Map[int, int], k: int, v: int, j: int):
    pass

proof hasSame(m: map.Map[int, int], k: int, v: int):
    pass

proof hasOther(m: map.Map[int, int], k: int, v: int, j: int):
    pass

proof gone(m: map.Map[int, int], k: int):
    pass

proof goneOther(m: map.Map[int, int], k: int, j: int):
    pass

proof goneMissing(m: map.Map[int, int], k: int):
    pass

proof kept(m: map.Map[int, int], k: int, j: int):
    pass

proof added(s: set.Set[int], x: int):
    pass

proof addedOther(s: set.Set[int], x: int, y: int):
    pass

proof removed(s: set.Set[int], x: int):
    pass

proof removedOther(s: set.Set[int], x: int, y: int):
    pass

proof stillUnique(m: map.Map[int, int], k: int, v: int):
    pass

proof stillUniqueRemoved(m: map.Map[int, int], k: int):
    pass
`

// What is put, removed and looked up in a table or a set needs no step.
// [spec: proving/tables-are-known]
func TestTablesAreKnown(t *testing.T) {
	t.Parallel()
	if r := check(t, map[string]string{"spec.sa": tableLaws, "tables.sa": tableProofs}); !r.OK {
		t.Fatal(r.Diagnostics)
	}
	for law, need := range map[string]string{
		"other": " and j != k", "hasOther": "    require j != k\n", "gone": "    require map.unique(m)\n",
		"kept": "    require map.unique(m)\n", "removed": "    require set.isUnique(s)\n",
	} {
		t.Run(law, func(t *testing.T) {
			t.Parallel()
			at := strings.Index(tableLaws, "law "+law+"(")
			loose := tableLaws[:at] + strings.Replace(tableLaws[at:], need, "", 1)
			if loose == tableLaws {
				t.Fatalf("%s does not need %q", law, need)
			}
			r := check(t, map[string]string{"spec.sa": loose, "tables.sa": tableProofs})
			if r.OK || len(r.Diagnostics) != 1 || r.Diagnostics[0].Function != law {
				t.Errorf("without %q: %v", need, r.Diagnostics)
			}
		})
	}
}

// Nor do the invariants of loops that do so.
func TestLoopsWithTables(t *testing.T) {
	t.Parallel()
	const spec = `use std::map

# Where a value of xs is, for each that is not skipped.
fn places(xs: List[int], skipped: List[int]) -> List[map.Entry[int, int]]:
    ensure all(x in skipped or map.has(result, x) for x in xs)
    ensure all(not map.has(result, x) for x in skipped)
    ensure all(x in skipped or 0 <= map.get(result, x, -1) < len(xs) for x in xs)

# How often id is in xs[:n].
fn count(xs: List[int], id: int, n: int) -> int:
    decreases n
    if n <= 0:
        return 0
    return count(xs, id, n - 1) + (1 if xs[n - 1] == id else 0)

fn countOf(xs: List[int], id: int) -> int:
    ensure result == count(xs, id, len(xs))

# Whether a value of xs is there twice.
fn twice(xs: List[int]) -> bool:
    ensure result == any(xs[k] in xs[:k] for k in range(len(xs)))
`
	const code = `use std::container::set
use std::map

impl places(xs: List[int], skipped: List[int]) -> map.Map[int, int]:
    mut at = map.Map[int, int].new()
    for i, x in xs:
        invariant all(map.has(at, y) for y in xs[:i])
        invariant all(0 <= map.get(at, y, -1) < i for y in xs[:i])
        at.put(x, i)
    for i, x in skipped:
        invariant all(y in skipped[:i] or map.has(at, y) for y in xs)
        invariant all(not map.has(at, y) for y in skipped[:i])
        invariant all(y in skipped[:i] or 0 <= map.get(at, y, -1) < len(xs) for y in xs)
        _ = at.remove(x)
    return at

impl countOf(xs: List[int], id: int) -> int:
    mut seen = map.Map[int, int].new()
    for i, x in xs:
        invariant map.get(seen, id, 0) == count(xs, id, i)
        invariant all(0 <= e.value <= i for e in seen)
        seen.put(x, seen.get(x, 0) + 1)
    return seen.get(id, 0)

impl twice(xs: List[int]) -> bool:
    mut seen = set.Set[int].new()
    for i, x in xs:
        invariant all(y in seen for y in xs[:i]) and all(y in xs[:i] for y in seen)
        invariant all(not (xs[k] in xs[:k]) for k in range(i))
        new = seen.add(x)
        if not new:
            return true
    return false
`
	if r := check(t, map[string]string{"spec.sa": spec, "loops.sa": code}); !r.OK {
		t.Fatal(r.Diagnostics)
	}
}
