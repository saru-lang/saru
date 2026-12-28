package toolchain

import (
	"fmt"
	"math/rand"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/interp"
	"github.com/saru-lang/saru/std"
)

// runsEverywhere runs a function that takes a number and gives a text with the number
// 7, in the interpreter as well, and expects the same everywhere.
func runsEverywhere(t *testing.T, spec, code, want string) {
	t.Helper()
	prog, d := frontend.Load(&frontend.Package{Files: map[string]string{"spec.sa": spec, "a.sa": code}, Shown: true}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	got, err := interp.Run(prog, prog.Fn("run"), []*interp.Value{interp.IntValue(7)})
	if err != nil {
		t.Fatal(err)
	}
	var b strings.Builder
	for _, c := range got.Parts {
		b.WriteByte(byte(c.I.Int64()))
	}
	if b.String() != want {
		t.Errorf("the interpreter gives\n%s\nnot\n%s", b.String(), want)
	}
	runsAlike(t, spec, code, want)
}

// Map and Set need no use line. What is written in braces has its keys in the order
// of the text, and a loop goes in the order in which they were first put.
//
// [spec: tables/written-in-braces]
// [spec: tables/a-loop-gives-keys-and-values]
func TestTablesInTheLanguage(t *testing.T) {
	t.Parallel()
	const spec = `type Team(name: string, ages: Map[string, int], seen: Set[int])

fn run(n: int) -> bytes:
    require n == 7
    ensure true
fn ageOf(name: string) -> int:
    ensure name == "ann" implies result == 30
    ensure result == {"ann": 30, "bob": 25}.getOr(name, -1)
fn small(n: int) -> bool:
    ensure result == (n == 1 or n == 2 or n == 3)
`
	const code = `const names = ["x", "y"]
impl ageOf(name: string) -> int:
    ages = {"ann": 30, "bob": 25}
    return ages.getOr(name, -1)
impl small(n: int) -> bool:
    return n in {1, 2, 3}
fn known[K: Clone](m: Map[K, int], k: K) -> bool:
    return k in m
fn total(m: Map[int, int], s: Set[string]) -> int:
    return len(m) * 10 + len(s)
fn made(n: int) -> Map[int, List[int]]:
    require n > 1
    return {
        1: [],
        n: [n, 3],
    }
impl run(n: int) -> bytes:
    mut out: bytes = []
    mut ages: Map[string, int] = Map.new()
    ages.put("bob", 25)
    ages.put("ann", 30)
    ages.put("bob", 26)
    for name, age in ages:
        out.append(f"{name} {age} ")
    if "ann" in ages and "eve" not in ages:
        out.append(f"{len(ages)} {ages.has("bob")} ")
    out.append(f"{ageOf("bob")} {ageOf("eve")} {small(2)} {small(4)}\n")
    for i, name, age in {"x": 1, "y": n}:
        if i == 0:
            continue
        out.append(f"{i} {name} {age} ")
    for i, k, xs in made(n):
        out.append(f"{i} {k} {len(xs)} ")
    for i, x in {3, 1, n}:
        out.append(f"{i} {x} ")
    for _, _ in {'a': 1, 'b': 2}:
        out.push('.')
    for _ in {"a", "b"}:
        out.push(',')
    team = Team("t", {"z": 1}, {4, 5})
    for name, _ in team.ages:
        out.append(name)
    for x in team.seen:
        if x == 5:
            break
        out.append(f"{x}")
    out.append("\n")
    entries = ages.entries()
    a: Set[bytes] = {"a", "b"}
    b = {'a': None, 'é': Some(n)}
    c = {names[0].clone()}
    d = {1: 2}
    out.append(f"{total({1: 2}, {"a"})} {total(Map.new(), Set.new())} {known(d, 1)} {known(d, n)} ")
    out.append(f"{entries[0] in entries} {len(a)} {len(b)} {'é' in b} {"x" in c} ")
    e = {2: 1, 1: 2}
    f = {1: 2, 2: 1}
    out.append(f"{e == f} {e.isSame(f)} {e == {2: 1, 1: 2}} {"1" in {"1", "2"}}\n")
    return out
`
	const want = "bob 26 ann 30 2 true 25 -1 true false\n" +
		"1 y 7 0 1 0 1 7 2 0 3 1 1 2 7 ..,,z4\n" +
		"11 0 true false true 2 2 true true false true true true\n"
	runsEverywhere(t, spec, code, want)
}

// What a loop over a Map or a Set needs in its invariants is what one over a list
// does, and promises have the words of code.
//
// [spec: tables/promises-read-as-code]
func TestPromisesOfTables(t *testing.T) {
	t.Parallel()
	const spec = `type Ages = Map[string, int]

fn grown(ages: Ages, name: string) -> Ages:
    ensure result == ages.put(name, 1) and name in result and result.getOr(name, 0) == 1
fn half(mut m: Map[int, int], k: int):
    ensure m == (old(m).put(k, old(m).getOr(k, 0) // 2) if k in old(m) else old(m))
fn most(m: Map[int, int]) -> int:
    ensure all(e.value <= result for e in m)
    ensure all(m.getOr(e.key, 0) <= result for e in m)
fn keysOf(m: Map[int, int]) -> Set[int]:
    ensure all(e.key in result for e in m)
    ensure all(k in m for k in result)
fn copied(m: Map[int, int]) -> Map[int, int]:
    ensure result == m
fn allSmall(s: Set[int]) -> bool:
    ensure result == all(x < 10 for x in s)
fn pair(a: string, b: string) -> Map[string, int]:
    require a != b
    ensure result == {a: 1, b: 2} and len(result) == 2 and a in result

law kept(m: Map[int, int], k: int, v: int, j: int):
    require j != k
    ensure k in m.put(k, v) and m.put(k, v).getOr(k, 0) == v
    ensure m.put(k, v).getOr(j, 0) == m.getOr(j, 0) and (j in m.put(k, v)) == (j in m)
    ensure (j in m.remove(k)) == (j in m)
law written(k: int):
    ensure (k in {5: 1, 6: 2}) == (k == 5 or k == 6) and k in {k: 1} and k in {7, k}
    ensure {5: 1, 6: 2}.getOr(6, 0) == 2 and {5: 1, 6: 2} != {6: 2, 5: 1}
`
	const code = `proof kept(m: Map[int, int], k: int, v: int, j: int):
    pass
proof written(k: int):
    pass
impl grown(ages: Ages, name: string) -> Ages:
    mut out = ages.clone()
    out.put(name, 1)
    return out
impl half(mut m: Map[int, int], k: int):
    if k in m:
        m.put(k, m.getOr(k, 0) // 2)
impl most(m: Map[int, int]) -> int:
    mut n = 0
    for i, _, v in m:
        invariant all(e.value <= n for e in m[:i])
        invariant all(m.getOr(e.key, 0) <= n for e in m[:i])
        if v > n:
            n = v
    return n
impl keysOf(m: Map[int, int]) -> Set[int]:
    mut out: Set[int] = Set.new()
    for i, k, _ in m:
        invariant all(e.key in out for e in m[:i])
        invariant all(x in m for x in out)
        _ = out.add(k)
    return out
impl copied(m: Map[int, int]) -> Map[int, int]:
    mut out: Map[int, int] = Map.new()
    for i, k, v in m:
        invariant out == m[:i]
        out.put(k, v)
    return out
impl allSmall(s: Set[int]) -> bool:
    for i, x in s:
        invariant all(y < 10 for y in s[:i])
        if x >= 10:
            return false
    return true
impl pair(a: string, b: string) -> Map[string, int]:
    return {a.clone(): 1, b.clone(): 2}
`
	if r := check(t, map[string]string{"spec.sa": spec, "a.sa": code}); !r.OK {
		t.Fatal(r.Diagnostics)
	}
}

// [spec: tables/collections-read-as-the-language]
func TestCollectionsInTheLanguage(t *testing.T) {
	t.Parallel()
	const spec = `use std::collections::deque
use std::collections::sorted

fn run(n: int) -> bytes:
    require n == 7
    ensure true

fn largest(ages: sorted.Map[string, int]) -> int:
    require len(ages) > 0
    ensure all(e.value <= result for e in ages)

fn agree(ages: sorted.Map[string, int], name: string) -> bool:
    ensure result
        == ((name in ages) == (ages.get(name) is Some)
            and ages.put(name, 1).getOr(name, 0) == 1
            and not (name in ages.remove(name)))
    ensure result
`
	const code = `impl largest(ages: sorted.Map[string, int]) -> int:
    mut most = ages.at(0).value
    for i, _, age in ages:
        invariant all(e.value <= most for e in ages[:i])
        if age > most:
            most = age
    return most

impl agree(ages: sorted.Map[string, int], name: string) -> bool:
    proof:
        sorted.putGives(ages, name, 1, name, 0)
        sorted.removeGives(ages, name, name, 0)
        at = sorted.place(ages, name, len(ages))
        sorted.finds(ages.put(name, 1), at)
        if name in ages.remove(name):
            v = ages.remove(name).get(name).value
            sorted.removeGives(ages, name, name, v + 1)
    return true

impl run(n: int) -> bytes:
    mut out: bytes = []
    mut ages: sorted.Map[string, int] = sorted.Map.new()
    ages.put("bob", 25)
    ages.put("ann", n)
    for name, age in ages:
        out.append(f"{name} {age} ")
    out.append(f"{len(ages)} {"ann" in ages} {"cid" in ages} {largest(ages)}")
    mut line = deque.Deque[int].from([1, 2, 3])
    back = line.popBack()
    line.pushFront(back)
    for i, x in line:
        out.append(f" {i}:{x}")
    for x in line:
        if x == 1:
            continue
        out.append(f" {x}")
    out.append(f" {len(line)}\n")
    return out
`
	runsEverywhere(t, spec, code, "ann 7 bob 25 2 true false 25 0:3 1:1 2:2 3 2 3\n")
}

// [spec: tables/refused-with-what-to-write]
func TestTablesRefused(t *testing.T) {
	t.Parallel()
	const twice = "is there twice"
	for code, want := range map[string]string{
		"    m = {}\n    return len(m)\n":                                             "write Map.new() or Set.new()",
		"    return len({1: 2, 1: 3})\n":                                              "this key " + twice,
		"    return len({n: 2, n: 3})\n":                                              "this key " + twice,
		"    return len({-1: 2, -1: 3})\n":                                            "this key " + twice,
		"    return len({\"a\", \"b\", \"a\"})\n":                                     "this value " + twice,
		"    return 1 if n in {1, 2, 1} else 0\n":                                     "this value " + twice,
		"    return len({one: 2, 1: 3})\n":                                            "this key " + twice,
		"    return len({n: 2, 1: 3})\n":                                              "that the keys of this Map are all different",
		"    return len({n, 1})\n":                                                    "that the values of this Set are all different",
		"    return len({1, 2: 3})\n":                                                 "a Map has a colon between each key and its value",
		"    return len({1: 3, 2})\n":                                                 "a Map has a colon between each key and its value",
		"    return len({x for x in [n]})\n":                                          "made in a loop with put or add",
		"    m = {1: 2}\n    return m[n]\n":                                           "or m.getOr(k, missing)",
		"    s = {1}\n    return s[0]\n":                                              "write s.at(i)",
		"    for k in {1: 2}:\n        return k\n    return n\n":                      "as in for k, v in m",
		"    for i, k, v in {1}:\n        return i + k + v\n    return n\n":           "three names are for a Map",
		"    for i, k, v in [n]:\n        return i + k + v\n    return n\n":           "three names are for a Map",
		"    for a, b, c, d in [n]:\n        return a\n    return n\n":                "three names at most",
		"    for k, k in {1: 2}:\n        return k\n    return n\n":                   "already in scope",
		"    m: Map[int, int] = {1, 2}\n    return len(m)\n":                          "expected Map[int, int], found Set[int]",
		"    mut m = {1: 2}\n    for k, v in m:\n        m.put(k, v)\n    return n\n": "was changed",
	} {
		r := check(t, map[string]string{"spec.sa": "fn f(n: int) -> int:\n    ensure true\n", "a.sa": "const one = 1\nimpl f(n: int) -> int:\n" + code})
		if r.OK || !strings.Contains(fmt.Sprint(r.Diagnostics), want) {
			t.Errorf("%s\ngives %v, not %q", code, r.Diagnostics, want)
		}
	}
	for spec, want := range map[string]string{
		"type Set(a: int)\n": "Set belongs to the language",
		"type A = Map | B\n": "Map belongs to the language",
		"use std::set\n":     "there is no module named std::set",
		"use std::map\n":     "there is no module named std::map",
		"law l(m: Map[int, int]):\n    ensure m.first(1) == 1\n": "has no method first in promises",
	} {
		r := check(t, map[string]string{"spec.sa": spec})
		if r.OK || !strings.Contains(fmt.Sprint(r.Diagnostics), want) {
			t.Errorf("%s\ngives %v, not %q", spec, r.Diagnostics, want)
		}
	}
}

// Programs made at random put, remove and look up keys, and go over all of it. They
// give what a list in Go gives.
func TestRandomTables(t *testing.T) {
	t.Parallel()
	r := rand.New(rand.NewSource(11))
	type entry struct {
		key   string
		value int
	}
	type table struct {
		name    string
		isSet   bool
		entries []entry
	}
	var code, want strings.Builder
	const tables = 30 // each in a function of its own, since a check spends so much on one
	code.WriteString("impl run(n: int) -> bytes:\n    mut out: bytes = []\n")
	for i := range tables {
		fmt.Fprintf(&code, "    table%d(mut out)\n", i)
	}
	code.WriteString("    return out\n")
	line := func(s string, args ...any) { fmt.Fprintf(&code, "    "+s+"\n", args...) }
	// Half of the tables have numbers as keys, and the others texts.
	key := func(i int) string { return []string{"0", "1", "7", "12", "-3", "900", "4294967296"}[i] }
	text := func(i int) string {
		return []string{`""`, `"a"`, `"é"`, `"ab"`, `"\x00"`, `"longer than most"`, `"b"`}[i]
	}
	shown := func(i int) string { return []string{"", "a", "é", "ab", "\x00", "longer than most", "b"}[i] }
	// The interpreter cannot write large numbers, whose code has parts for proofs alone.
	small := func(k string) string {
		n, err := strconv.ParseInt(k, 10, 64)
		if err != nil {
			return k
		}
		return fmt.Sprint((n + 3) % 97)
	}
	for i := range tables {
		fmt.Fprintf(&code, "\nfn table%d(mut out: bytes):\n", i)
		m := table{name: fmt.Sprintf("m%d", i), isSet: r.Intn(2) == 0}
		texts := r.Intn(2) == 0
		spell, says := key, key
		if texts {
			spell, says = text, shown
		}
		find := func(k string) int { return slices.IndexFunc(m.entries, func(e entry) bool { return e.key == k }) }
		var parts []string
		for _, k := range r.Perm(7)[:r.Intn(5)] {
			v := r.Intn(100)
			m.entries = append(m.entries, entry{says(k), v})
			if m.isSet {
				parts = append(parts, spell(k))
			} else {
				parts = append(parts, fmt.Sprintf("%s: %d", spell(k), v))
			}
		}
		of := "int"
		if texts {
			of = "string"
		}
		kind := "Map[" + of + ", int]"
		if m.isSet {
			kind = "Set[" + of + "]"
		}
		if len(parts) == 0 {
			line("mut %s: %s = %s.new()", m.name, kind, kind[:3])
		} else {
			line("mut %s = {%s}", m.name, strings.Join(parts, ", "))
		}
		for range r.Intn(12) {
			k, v := r.Intn(7), r.Intn(100)
			at := find(says(k))
			switch r.Intn(4) {
			case 0, 1:
				if at < 0 {
					m.entries = append(m.entries, entry{says(k), v})
				} else if !m.isSet {
					m.entries[at].value = v
				}
				if m.isSet {
					line("_ = %s.add(%s)", m.name, spell(k))
				} else {
					line("%s.put(%s, %d)", m.name, spell(k), v)
				}
			case 2: // the last one takes its place
				if last := len(m.entries) - 1; at >= 0 {
					m.entries[at] = m.entries[last]
					m.entries = m.entries[:last]
				}
				line("_ = %s.remove(%s)", m.name, spell(k))
			default:
				line("out.append(f\"{%s in %s} \")", spell(k), m.name)
				fmt.Fprintf(&want, "%v ", at >= 0)
				if !m.isSet {
					line("out.append(f\"{%s.getOr(%s, -1)} \")", m.name, spell(k))
					if v = -1; at >= 0 {
						v = m.entries[at].value
					}
					fmt.Fprintf(&want, "%d ", v)
				}
			}
		}
		written := "(k % 97 + 3) % 97"
		if texts {
			written = "k"
		}
		if m.isSet {
			line("for i, k in %s:\n        out.append(f\"{i}:{%s} \")", m.name, written)
		} else {
			line("for i, k, v in %s:\n        out.append(f\"{i}:{%s}={v} \")", m.name, written)
		}
		for i, e := range m.entries {
			if fmt.Fprintf(&want, "%d:%s", i, small(e.key)); !m.isSet {
				fmt.Fprintf(&want, "=%d", e.value)
			}
			want.WriteString(" ")
		}
		line("out.append(f\"{len(%s)}\\n\")", m.name)
		fmt.Fprintf(&want, "%d\n", len(m.entries))
	}
	runsEverywhere(t, "fn run(n: int) -> bytes:\n    require n == 7\n    ensure true\n", code.String(), want.String())
}
