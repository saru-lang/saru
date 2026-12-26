package toolchain

import (
	"strings"
	"testing"
)

const tableLaws = `use std::set
use std::map

law same(m: Map[int, int], k: int, v: int):
    require map.unique(m)
    ensure map.get(map.put(m, k, v), k, 0) == v

law other(m: Map[int, int], k: int, v: int, j: int):
    require map.unique(m) and j != k
    ensure map.get(map.put(m, k, v), j, 0) == map.get(m, j, 0)

law hasSame(m: Map[int, int], k: int, v: int):
    ensure map.has(map.put(m, k, v), k)

law hasOther(m: Map[int, int], k: int, v: int, j: int):
    require j != k
    ensure map.has(map.put(m, k, v), j) == map.has(m, j)

law gone(m: Map[int, int], k: int):
    require map.unique(m)
    ensure not map.has(map.remove(m, k), k)

law goneOther(m: Map[int, int], k: int, j: int):
    require j != k
    ensure map.has(map.remove(m, k), j) == map.has(m, j)

law goneMissing(m: Map[int, int], k: int):
    require map.unique(m)
    ensure map.get(map.remove(m, k), k, 7) == 7

law kept(m: Map[int, int], k: int, j: int):
    require map.unique(m)
    require j != k
    ensure map.get(map.remove(m, k), j, 0) == map.get(m, j, 0)

law added(s: Set[int], x: int):
    ensure x in set.withValue(s, x)

law addedOther(s: Set[int], x: int, y: int):
    require x != y
    ensure (y in set.withValue(s, x)) == (y in s)

law removed(s: Set[int], x: int):
    require set.isUnique(s)
    ensure not (x in set.without(s, x, len(s)))

law removedOther(s: Set[int], x: int, y: int):
    require x != y
    ensure (y in set.without(s, x, len(s))) == (y in s)

law stillUnique(m: Map[int, int], k: int, v: int):
    require map.unique(m)
    ensure map.unique(map.put(m, k, v))

law stillUniqueRemoved(m: Map[int, int], k: int):
    require map.unique(m)
    ensure map.unique(map.remove(m, k))
`

const tableProofs = `proof same(m: Map[int, int], k: int, v: int):
    pass

proof other(m: Map[int, int], k: int, v: int, j: int):
    pass

proof hasSame(m: Map[int, int], k: int, v: int):
    pass

proof hasOther(m: Map[int, int], k: int, v: int, j: int):
    pass

proof gone(m: Map[int, int], k: int):
    pass

proof goneOther(m: Map[int, int], k: int, j: int):
    pass

proof goneMissing(m: Map[int, int], k: int):
    pass

proof kept(m: Map[int, int], k: int, j: int):
    pass

proof added(s: Set[int], x: int):
    pass

proof addedOther(s: Set[int], x: int, y: int):
    pass

proof removed(s: Set[int], x: int):
    pass

proof removedOther(s: Set[int], x: int, y: int):
    pass

proof stillUnique(m: Map[int, int], k: int, v: int):
    pass

proof stillUniqueRemoved(m: Map[int, int], k: int):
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

// Nor do the invariants of loops that do so, whatever the keys are: also those of a
// type with an invariant, which is known only of what the code has at hand.
func TestLoopsWithTables(t *testing.T) {
	t.Parallel()
	const spec = `use std::map

type Point(x: int, name: string)
type Even(n: int):
    invariant self.n % 2 == 0

# Where a value of xs is, for each that is not skipped.
fn places(xs: List[KEY], skipped: List[KEY]) -> List[map.Entry[KEY, int]]:
    ensure all(x in skipped or map.has(result, x) for x in xs)
    ensure all(not map.has(result, x) for x in skipped)
    ensure all(x in skipped or 0 <= map.get(result, x, -1) < len(xs) for x in xs)

# How often id is in xs[:n].
fn count(xs: List[KEY], id: KEY, n: int) -> int:
    decreases n
    if n <= 0:
        return 0
    return count(xs, id, n - 1) + (1 if xs[n - 1] == id else 0)

fn countOf(xs: List[KEY], id: KEY) -> int:
    ensure result == count(xs, id, len(xs))

# Whether a value of xs is there twice.
fn twice(xs: List[KEY]) -> bool:
    ensure result == any(xs[k] in xs[:k] for k in range(len(xs)))

fn known(xs: List[KEY]) -> Map[KEY, int]:
    ensure all(x in result for x in xs) and all(e.key in xs for e in result)

# The values of xs that are not skipped.
fn others(xs: List[KEY], skipped: List[KEY]) -> Set[KEY]:
    ensure all(x in result or x in skipped for x in xs)
    ensure all(x not in result for x in skipped)

fn allKnown(m: Map[KEY, int], s: Set[KEY], xs: List[KEY]) -> bool:
    ensure result == all(x in m and x in s for x in xs)
`
	const code = `use std::set
use std::map

impl places(xs: List[KEY], skipped: List[KEY]) -> Map[KEY, int]:
    mut at = Map[KEY, int].new()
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

impl countOf(xs: List[KEY], id: KEY) -> int:
    mut seen = Map[KEY, int].new()
    for i, x in xs:
        invariant map.get(seen, id, 0) == count(xs, id, i)
        invariant all(0 <= e.value <= i for e in seen)
        seen.put(x, seen.get(x, 0) + 1)
    return seen.get(id, 0)

impl twice(xs: List[KEY]) -> bool:
    mut seen = Set[KEY].new()
    for i, x in xs:
        invariant all(y in seen for y in xs[:i]) and all(y in xs[:i] for y in seen)
        invariant all(not (xs[k] in xs[:k]) for k in range(i))
        new = seen.add(x)
        if not new:
            return true
    return false

impl known(xs: List[KEY]) -> Map[KEY, int]:
    mut m: Map[KEY, int] = Map.new()
    for i, x in xs:
        invariant all(xs[k] in m for k in range(i)) and all(e.key in xs for e in m)
        m.put(x.clone(), 1)
    return m

impl others(xs: List[KEY], skipped: List[KEY]) -> Set[KEY]:
    mut out: Set[KEY] = Set.new()
    for i, x in xs:
        invariant all(xs[k] in out for k in range(i))
        _ = out.add(x)
    for i, x in skipped:
        invariant all(y in out or y in skipped[:i] for y in xs)
        invariant all(skipped[k] not in out for k in range(i))
        _ = out.remove(x)
    return out

impl allKnown(m: Map[KEY, int], s: Set[KEY], xs: List[KEY]) -> bool:
    for i, x in xs:
        invariant all(y in m and y in s for y in xs[:i])
        if x not in m or x not in s:
            return false
    return true
`
	for _, key := range []string{"int", "bytes", "string", "char", "Point", "Even", "Option[string]"} {
		t.Run(key, func(t *testing.T) {
			t.Parallel()
			of := func(text string) string { return strings.ReplaceAll(text, "KEY", key) }
			if r := check(t, map[string]string{"spec.sa": of(spec), "loops.sa": of(code)}); !r.OK {
				t.Error(r.Diagnostics)
			}
		})
	}
}

// What is proved of a function for any type holds for every value that is given for it.
// What rests on the invariant of a type that it names still needs that.
func TestPromisesForAnyTypeNeedNoInvariant(t *testing.T) {
	t.Parallel()
	const spec = `type Level(n: int):
    invariant self.n > 0
opaque fn same[T](x: T, y: T) -> r: bool:
    ensure r == (x == y)
    return x == y
opaque fn above[T](x: T, y: Level) -> r: int:
    ensure r > 0 or x != x
    return y.n
law l(n: int, m: int):
    ensure `
	const code = "proof l(n: int, m: int):\n    pass\n"
	for claim, holds := range map[string]bool{
		"same(Level(n), Level(m)) == (n == m)":        true,
		"n > 0 implies above(Level(m), Level(n)) > 0": true,
		"m > 0 implies above(Level(m), Level(n)) > 0": false,
	} {
		r := check(t, map[string]string{"spec.sa": spec + claim + "\n", "a.sa": code})
		if r.OK != holds {
			t.Errorf("%s: %v", claim, r.Diagnostics)
		}
	}
}
