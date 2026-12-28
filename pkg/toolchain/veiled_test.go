package toolchain

import (
	"strings"
	"testing"
)

// A Map belongs to another module, so it is its entries to all that is proved here. Members
// wraps one, and Value holds that and is held by it.
const (
	veiledSpec = `type Value = Null | Number(size: int) | Array(items: Items) | Object(members: Members)

type Items = List[Value]:
    fn list(self) -> List[Value]:
        ensure result == self

type Members = Map[string, Value]:
    fn of(map: Map[string, Value]) -> Members:
        ensure result == map

    fn map(self) -> Map[string, Value]:
        ensure result == self

    fn put(mut self, name: string, value: Value):
        ensure self == old(self).put(name, value)

`
	veiledCode = `impl Items:
    shared: Share[List[Value]]

    represents self.shared.value

    impl list(self) -> view List[Value]:
        return self.shared.value

impl Members:
    shared: Share[Map[string, Value]]

    represents self.shared.value

    impl of(move map: Map[string, Value]) -> Members:
        return Members(Share(map))

    impl map(self) -> view Map[string, Value]:
        return self.shared.value

    impl put(mut self, name: string, move value: Value):
        self.shared.value.put(name, value)

`
	entries = "[Map.Entry(\"a\", Null), Map.Entry(\"a\", Number(1))]"
)

func TestWhatOtherModulesStoreIsWhatItMeans(t *testing.T) {
	t.Parallel()
	for name, c := range map[string]struct{ spec, code, want string }{
		"a loop over values": {`fn firstNested(items: List[Value], i: int) -> Option[Value]:
    decreases len(items) - i
    if i < 0 or i >= len(items):
        return None
    isNested = items[i] is Array or items[i] is Object
    return Some(items[i]) if isNested else firstNested(items, i + 1)
`, `impl firstNested(items: List[Value], i: int) -> Option[Value]:
    if i < 0 or i >= len(items):
        return None
    mut at = i
    while at < len(items):
        invariant i <= at and at <= len(items)
        invariant firstNested(items, i) == firstNested(items, at)
        decreases len(items) - at
        if items[at] is Array or items[at] is Object:
            return Some(items[at].clone())
        at += 1
    return None
`, ""},
		"a part is smaller": {`fn isEmpty(given: Value) -> bool:
    decreases size(given)
    match given:
        case Object(members): return all(isEmpty(m.value) for m in members)
        case _: return true
`, `impl isEmpty(given: Value) -> bool:
    decreases size(given)
    match given:
        case Object(members):
            entries: view List[Map.Entry[string, Value]] = members.map().entries()
            mut i = 0
            while i < len(entries):
                invariant 0 <= i <= len(entries)
                invariant all(isEmpty(entries[j].value) for j in range(i))
                decreases len(entries) - i
                if not isEmpty(entries[i].value):
                    return false
                i += 1
            return true
        case _: return true
`, ""},
		"but not as small as itself": {`fn depth(given: Value) -> int:
    ensure result >= 0
`, `impl depth(given: Value) -> int:
    decreases size(given)
    match given:
        case Object(members): return depth(Object(members.clone()))
        case _: return 0
`, "the recursion of depth ends"},
		"what it promises": {"fn grown(a: Members) -> Members:\n    return a.put(\"x\", Null)\n", `impl grown(a: Members) -> Members:
    mut out = a.clone()
    out.put("x", Null)
    return out
`, ""},
		"another value in it": {"fn grown(a: Members) -> Members:\n    return a.put(\"x\", Null)\n", `impl grown(a: Members) -> Members:
    mut out = a.clone()
    out.put("x", Number(0))
    return out
`, "the result equals spec grown"},
		"the order counts": {"fn told() -> bool:\n    ensure result\n", `impl told() -> bool:
    a = Map.from([Map.Entry("a", Null), Map.Entry("b", Null)])
    b = Map.from([Map.Entry("b", Null), Map.Entry("a", Null)])
    return Members.of(a) == Members.of(b)
`, "a check of spec told"},
		"and nothing else": {"fn told() -> bool:\n    ensure result\n", `impl told() -> bool:
    a = Map.from([Map.Entry("a", Null), Map.Entry("b", Null)])
    b = Map.from([Map.Entry("a", Null), Map.Entry("b", Null)])
    return Members.of(a) == Members.of(b)
`, ""},
		"nothing of how long it is": {"fn few(a: Members) -> bool:\n    ensure result\n", "impl few(a: Members) -> bool:\n    return len(a.map()) < 5\n", "a check of spec few"},
		"no name is there twice": {"fn told(a: Members) -> bool:\n    ensure result\n", `impl told(a: Members) -> bool:
    names = a.map()
    if len(names) == 2:
        return names.entries()[0].key != names.entries()[1].key
    return true
`, ""},
		"none is made with one twice": {"fn made() -> Members:\n    ensure len(result) == 2\n", "impl made() -> Members:\n    return Members.of(Map.from(" + entries + "))\n", "the precondition of Map~"},

		// A list with a name twice is no Map for a proof that asks for one, wherever it stands.
		"twice for a lemma":    {"", unique("m: Map[string, Value]", "Map.isUnique(m)") + twice("once("+entries+")"), "the precondition of once"},
		"twice in a list":      {"", unique("ms: List[Map[string, Value]]", "all(Map.isUnique(m) for m in ms)") + twice("once(["+entries+"])"), "the precondition of once"},
		"twice in an Option":   {"", unique("m: Option[Map[string, Value]]", "m is None or Map.isUnique(m.value)") + twice("once(Some("+entries+"))"), "the precondition of once"},
		"twice in a choice":    {"", unique("v: Value", "v is Object implies Map.isUnique(v.members)") + twice("once(Object("+entries+"))"), "the precondition of once"},
		"twice where it wraps": {"", unique("m: Members", "Map.isUnique(m)") + twice("once("+entries+")"), "the precondition of once"},
		"taken for once":       {"", "lemma once(v: Value):\n    ensure v is Object implies Map.isUnique(v.members)\n    pass\n", "a promise of once"},

		"a Map as the value of a Map": {"fn has(m: Map[int, Map[int, int]], a: int, b: int) -> bool:\n    return m.has(a) and m.getOr(a, []).has(b)\n", `impl has(m: Map[int, Map[int, int]], a: int, b: int) -> bool:
    match m.get(a):
        case Some(inner): return inner.has(b)
        case None: return false
`, ""},
		"and the wrong one": {"fn has(m: Map[int, Map[int, int]], a: int, b: int) -> bool:\n    return m.has(a) and m.getOr(a, []).has(b)\n", `impl has(m: Map[int, Map[int, int]], a: int, b: int) -> bool:
    match m.get(a):
        case Some(inner): return inner.has(a)
        case None: return false
`, "the result equals spec has"},
		"a Set of Maps": {"fn holds(s: Set[Map[int, int]], m: Map[int, int]) -> bool:\n    return m in s\n", "impl holds(s: Set[Map[int, int]], m: Map[int, int]) -> bool:\n    return s.has(m)\n", ""},
		"a Set that has more": {"fn more(s: Set[Map[int, int]], m: Map[int, int]) -> Set[Map[int, int]]:\n    ensure m in result and len(result) <= len(s)\n", `impl more(s: Set[Map[int, int]], m: Map[int, int]) -> Set[Map[int, int]]:
    mut out = s.clone()
    _ = out.add(m.clone())
    return out
`, "a check of spec more"},
		"two that hold each other": {`type Left = Map[int, Box]

type Box = Empty | Full(left: Map[int, Box], seen: Set[int])

fn count(b: Box) -> int:
    ensure result >= 0
`, `impl count(b: Box) -> int:
    decreases size(b)
    match b:
        case Empty: return 0
        case Full(left, seen):
            for e in left.entries():
                return min(count(e.value), len(seen))
            return 0
`, ""},
		"with something that closes": {"use std::fs\n\nfn told(m: Map[int, fs.File]) -> int:\n    return len(m)\n", "use std::fs\n\nimpl told(m: Map[int, fs.File]) -> int:\n    return len(m)\n", ""},
		"which has one owner":        {"use std::fs\n\nfn told(m: Map[int, fs.File]) -> int:\n    ensure true\n", "use std::fs\n\nimpl told(m: Map[int, fs.File]) -> int:\n    return len(m.clone())\n", "closed when its owner gives it up"},

		// What promises see of these is one part of several, or of a value within the value.
		"a part of it":       {"use std::crypto::aes\n", "use std::crypto::aes\n\nlemma same(a: aes.Key, b: aes.Key):\n    require a.raw == b.raw\n    ensure a == b and a.hashKey() == b.hashKey()\n    pass\n", ""},
		"but one of several": {"use std::random::seeded\n", "use std::random::seeded\n\nlemma same(a: seeded.ChaCha8, b: seeded.ChaCha8):\n    require a.seed == b.seed\n    ensure a == b\n    pass\n", "a promise of same"},
		"a part further in":  {"use std::crypto::sha256\n\ntype Kept(n: int, hash: sha256.Hash)\n", "use std::crypto::sha256\n\nlemma same(a: Kept, b: Kept):\n    require a.n == b.n and a.hash.added == b.hash.added\n    ensure a == b\n    pass\n", ""},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			spec, code := c.spec, c.code
			if !strings.HasPrefix(spec, "use ") {
				spec, code = veiledSpec+spec, veiledCode+code
			}
			ds := check(t, map[string]string{"spec.sa": spec, "a.sa": code}).Diagnostics
			if c.want == "" && len(ds) > 0 || c.want != "" && (len(ds) == 0 || !strings.Contains(ds[0].Message, c.want)) {
				t.Errorf("want %q, got %v", c.want, ds)
			}
		})
	}
}

// unique is a lemma that needs what always holds of a Map.
func unique(param, says string) string {
	return "lemma once(" + param + "):\n    require " + says + "\n    ensure " + says + "\n    pass\n\n"
}

func twice(call string) string {
	return "fn wrong() -> int:\n    ensure result == 1\n    proof:\n        " + call + "\n        assert 1 == 2\n    return 2\n"
}

// A module of the package at hand is proved in the same run, so nobody takes its values for
// what they stand for but those that see so anyway, and it knows all that it stores.
func TestWhatThisPackageStoresIsStored(t *testing.T) {
	t.Parallel()
	const bagSpec = `type Bag(n: int):
    fn of(n: int, more: int) -> Bag:
        ensure result.n == n

    fn both(self, other: Bag) -> bool:
        ensure true
`
	const bagCode = `pub impl Bag:
    shown: int
    more: int

    represents Bag(self.shown)

    pub impl of(n: int, more: int) -> Bag:
        return Bag(n, more)

    pub impl both(self, other: Bag) -> bool:
        return WHAT
`
	const user = "use bag\n\nfn same(a: bag.Bag, b: bag.Bag) -> bool:\n    ensure result == (a.n == b.n)\n    return a == b\n"
	files := func(does string) map[string]string {
		return map[string]string{"bag/spec.sa": bagSpec, "bag/bag.sa": strings.Replace(bagCode, "        return WHAT\n", does, 1), "a.sa": user}
	}
	if ds := check(t, files("        return self.more == other.more\n")).Diagnostics; len(ds) > 0 {
		t.Error(ds)
	}
	does := "        if self == other:\n            assert self.more == other.more\n        return true\n"
	if ds := check(t, files(does)).Diagnostics; len(ds) != 1 || !strings.Contains(ds[0].Message, "the assertion holds") {
		t.Errorf("what is stored beside it is equal as well: %v", ds)
	}
}

// A proof that was kept while a type only wrapped a Map is none for what it becomes. A claim
// has the types that it speaks of in it, and the kernel checks what was kept against those of
// now.
func TestWhatNoLongerWrapsAMap(t *testing.T) {
	t.Setenv("SARU_CACHE", t.TempDir())
	const more = `fn told(a: Value, b: Value) -> bool:
    return a == b

fn isEmpty(given: Value) -> bool:
    return given is Object and len(given.members) == 0
`
	const does = `impl told(a: Value, b: Value) -> bool:
    return a == b

impl isEmpty(given: Value) -> bool:
    match given:
        case Object(members): return len(members.map()) == 0
        case _: return false
`
	const wraps = "represents self.shared.value\n\n    impl of(move map"
	try := func(stands string) *Result {
		return check(t, map[string]string{"spec.sa": veiledSpec + more, "a.sa": strings.Replace(veiledCode, wraps, stands, 1) + does})
	}
	if r := try(wraps); !r.OK || r.Reused == r.Proved {
		t.Fatalf("%v, %d of %d reused at first", r.Diagnostics, r.Reused, r.Proved)
	}
	if r := try(strings.Replace(wraps, "self.shared.value", "Map.remove(self.shared.value, \"a\")", 1)); r.OK {
		t.Error("accepted with another meaning")
	}
	if r := try(wraps); !r.OK || r.Reused != r.Proved {
		t.Errorf("%v, %d of %d reused", r.Diagnostics, r.Reused, r.Proved)
	}
}
