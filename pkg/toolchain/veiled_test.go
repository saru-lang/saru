package toolchain

import (
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/prover"
	"github.com/saru-lang/saru/pkg/verify"
	"github.com/saru-lang/saru/std"
)

// A Map belongs to another module, so it is its entries to all that is proved here. Members
// wraps one, and Value holds that and is held by it.
const (
	veiledSpec = `type Value = Null | Number(size: int) | Array(items: Items) | Object(members: Members) implements Clone

type Items = List[Value] implements Clone:
    fn list(self) -> List[Value]:
        ensure result == self

type Members = Map[string, Value] implements Clone:
    fn of(map: Map[string, Value]) -> Members:
        ensure result == map

    fn map(self) -> Map[string, Value]:
        ensure result == self

    fn put(mut self, name: string, value: Value):
        ensure self == old(self).put(name, value)

`
	veiledCode = `impl Items:
    shared: Shared[List[Value]]

    represents self.shared.value

    impl list(self) -> view List[Value]:
        return self.shared.value

impl Members:
    shared: Shared[Map[string, Value]]

    represents self.shared.value

    impl of(move map: Map[string, Value]) -> Members:
        return Members(Shared.new(map))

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

// A field is stored with a type of code, and what this says of its values is known of the part
// that it shows, wherever the value is.
func TestWhatTypesSayOfPartsIsKnown(t *testing.T) {
	t.Parallel()
	const isBytes, some = "all(0 <= b < 256 for b in %s.raw)", "    proof:\n        assert all(0 <= b < 256 for b in %s.raw)\n"
	of := func(form, value string) string { return strings.Replace(form, "%s", value, 1) }
	deeper := func(code string) string { return strings.ReplaceAll(code, "\n    ", "\n        ") }
	for name, c := range map[string]struct {
		code  string
		holds bool
	}{
		"bytes":                  {"fn told(key: aes.Key) -> int:\n    ensure " + of(isBytes, "key") + "\n    return 1\n", true},
		"and no less":            {"fn told(key: aes.Key) -> int:\n    ensure all(0 <= b < 255 for b in key.raw)\n    return 1\n", false},
		"how long they are":      {"fn told(key: aes.Key) -> int:\n    ensure len(key.raw) <= 72057594037927936\n    return 1\n", true},
		"a condition":            {"fn told(key: aes.Key) -> int:\n    ensure len(key.raw) <= 32\n    return 1\n", true},
		"and no closer one":      {"fn told(key: aes.Key) -> int:\n    ensure len(key.raw) <= 31\n    return 1\n", false},
		"a number":               {"fn told(from: seeded.ChaCha8) -> int:\n    ensure from.used <= 9223372036854775807\n    return 1\n", true},
		"and no smaller one":     {"fn told(from: seeded.ChaCha8) -> int:\n    ensure from.used <= 5\n    return 1\n", false},
		"text":                   {"fn told(pattern: regex.Pattern) -> int:\n    ensure all(0 <= b < 256 for b in pattern.text)\n    return 1\n", true},
		"in a value":             {"type Held(n: int, key: aes.Key)\n\nfn told(held: Held) -> int:\n    ensure " + of(isBytes, "held.key") + "\n    return 1\n", true},
		"in a list":              {"fn told(keys: List[aes.Key]) -> int:\n    ensure result == 1\n    for key in keys:\n    " + deeper(of(some, "key")) + "    return 1\n", true},
		"in an Option":           {"fn told(key: Option[aes.Key]) -> int:\n    ensure result == 1\n    if key is Some:\n        it: view aes.Key = key.value\n    " + deeper(of(some, "it")) + "    return 1\n", true},
		"in a Map":               {"fn told(keys: Map[string, aes.Key]) -> int:\n    ensure result == 1\n    found = keys.get(\"a\")\n    if found is Some:\n        it: view aes.Key = found.value\n    " + deeper(of(some, "it")) + "    return 1\n", true},
		"what a call gives":      {"fn told(move raw: bytes) -> int:\n    require len(raw) == 16\n    ensure result == 1\n    key = aes.newKey(raw)\n" + of(some, "key") + "    return 1\n", true},
		"how long a Map is":      {"fn told(m: Map[string, int]) -> int:\n    ensure len(m) <= 72057594037927936\n    return 1\n", true},
		"but not how short":      {"fn told(m: Map[string, int]) -> int:\n    ensure len(m) < 4294967296\n    return 1\n", false},
		"the values of a Map":    {"fn told(m: Map[string, u8]) -> int:\n    ensure result == 1\n    for _, e in m.entries():\n        proof:\n            assert 0 <= e.value < 256\n    return 1\n", true},
		"what a Map gives":       {"fn told(m: Map[string, bytes]) -> int:\n    ensure result == 1\n    match m.get(\"a\"):\n        case Some(data):\n            proof:\n                assert all(0 <= b < 256 for b in data)\n            return 1\n        case None: return 1\n", true},
		"what a Set has":         {"fn told(s: Set[u8]) -> int:\n    ensure all(0 <= e < 256 for e in s)\n    return 1\n", true},
		"and nothing less of it": {"fn told(s: Set[u8]) -> int:\n    ensure all(0 <= e < 255 for e in s)\n    return 1\n", false},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			r := check(t, map[string]string{"a.sa": "use std::crypto::aes\nuse std::random::seeded\nuse std::regex\n\n" + c.code})
			if r.OK != c.holds || !c.holds && r.Diagnostics[0].Code != "unproved" {
				t.Errorf("proved %v: %v", r.OK, r.Diagnostics)
			}
		})
	}
}

// Of what a coroutine gives nothing is known but how large it may be, until somebody has waited
// for it. Here the library has types with a condition that no value meets.
func TestAHandleOfWhatThereIsNot(t *testing.T) {
	t.Parallel()
	library := map[string]string{
		"std/odd/spec.sa": `type Never(n: int) implements Clone:
    invariant 5 <= self.n and self.n < 3

type Held(first: Never, more: Set[Never])

type Deep(held: Held, size: int)

fn first() -> Never:
    ensure true

fn held() -> Held:
    ensure true

fn deep() -> Deep:
    ensure true

fn many() -> Map[int, Deep]:
    ensure len(result) == 1
`,
		"std/odd/odd.sa": `extern fn stops() -> int:
    ensure 1 == 2
    linux-arm64 = 1

pub impl Never:
    small: int
    other: int

    represents Never(self.small)

    fn made(small: int) -> Never:
        return Never(small, 1)

pub impl Held:
    kept: Never
    some: Set[Never]
    other: int

    represents Held(self.kept, self.some)

    fn made(move kept: Never) -> Held:
        return Held(kept, Set.new(), 1)

pub impl Deep:
    inner: Held
    small: u8
    other: int

    represents Deep(self.inner, self.small)

    fn made(move inner: Held) -> Deep:
        return Deep(inner, 1, 1)

pub impl first() -> Never:
    return Never.made(stops())

pub impl held() -> Held:
    return Held.made(first())

pub impl deep() -> Deep:
    return Deep.made(held())

pub impl many() -> Map[int, Deep]:
    return Map.from([Map.Entry(1, deep())])
`}
	module := func(name string) map[string]string {
		if name == "std/odd" {
			return library
		}
		return std.Module(name)
	}
	for _, of := range []string{"first", "held", "deep", "many"} {
		for waits, line := range map[bool]string{true: "    _ = running.wait()\n", false: ""} {
			code := "use std::odd\n\nfn told():\n    running = spawn odd." + of + "()\n" + line + "    assert 1 == 2\n    _ = running.wait()\n"
			if waits {
				code = strings.TrimSuffix(code, "    _ = running.wait()\n")
			}
			prog, d := frontend.Load(&frontend.Package{Shown: true, Files: map[string]string{"a.sa": code}}, module)
			if d != nil {
				t.Fatal(d)
			}
			proved := true
			for _, o := range verify.Obligations(prog, true) {
				if o.Fn == "told" && o.What == "the assertion holds" {
					proved = proved && prover.Prove(o.Env, o.Sequent) != nil
				}
			}
			if proved != (waits && of != "many") { // that of an element takes a search
				t.Errorf("%s, waited for %v: proved %v", of, waits, proved)
			}
		}
	}
}
