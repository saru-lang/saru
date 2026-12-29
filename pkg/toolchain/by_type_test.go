package toolchain

import (
	"strings"
	"testing"
)

const (
	keptSpec = `type Kept(name: bytes, parts: List[bytes], why: Option[bytes], by: Map[string, bytes])

type Row(size: int, name: string):
    invariant 0 <= self.size <= 100

type Rows(rows: List[Row], first: Option[Row])

type Two(low: int, high: int):
    invariant self.low <= self.high

    fn sum(self) -> int:
        require 0 <= self.low and self.high < 100
        return self.low + self.high
`
	keptCode = `impl Two:
    first: int
    more: int

    represents Two(self.first, self.first + self.more)
    invariant 0 <= self.more

    impl sum(self) -> int:
        return self.first + (self.first + self.more)

fn besideTwo(ghost two: Two) -> int:
    ensure two.low <= two.high
    return 1

fn asksBesideTwo(mut two: Two) -> int:
    return besideTwo(two) + 0 * besideTwo(old(two))

fn areBytes(b: bytes) -> bool:
    return all(0 <= x < 256 for x in b)

fn needs(b: bytes) -> int:
    require areBytes(b)
    return len(b)

fn within(args: List[bytes], kept: Kept, name: string) -> int:
    require len(args) > 1
    ensure areBytes(args[1]) and all(areBytes(a) for a in args)
    ensure areBytes(kept.name) and all(areBytes(p) for p in kept.parts)
    ensure kept.why is Some implies areBytes(kept.why.value)
    ensure kept.by.get(name) is Some implies areBytes(kept.by.get(name).value)
    return 0

fn calls(args: List[bytes], kept: Kept, name: string) -> int:
    for a in args:
        if needs(a) > 5:
            return 1
    match kept.why:
        case Some(why): return needs(why)
        case None: pass
    match kept.by.get(name):
        case Some(value): return needs(value)
        case None: pass
    return needs(kept.name)

fn sizes(rows: List[Row], lent: List[view Row], all2: view Rows, i: int) -> int:
    require 0 <= i < len(rows) and i < len(lent) and i < len(all2.rows)
    ensure 0 <= rows[i].size <= 100 and 0 <= lent[i].size <= 100 and 0 <= all2.rows[i].size <= 100
    return 1

fn beside(n: int, ghost row: Row) -> int:
    ensure 0 <= row.size <= 100
    return n

fn asksBeside(row: view Row, k: int) -> int:
    require 0 <= k <= 100
    ensure 0 <= row.size <= 100
    return beside(1, row) + 0 * beside(1, Row(k, "a"))
`
)

// What the type of a value says holds wherever the value lies: in a list, a field, a case, a Map,
// behind a view and in a parameter that only proofs have.
func TestWhatTypesSayOfParts(t *testing.T) {
	t.Parallel()
	if r := check(t, map[string]string{"spec.sa": keptSpec, "a.sa": keptCode}); !r.OK {
		t.Error(r.Diagnostics)
	}
}

// Nobody shows the same of a number that is not there, of a value of a proof, or of one that is
// being changed, so it is not known there.
func TestWhatTypesDoNotSay(t *testing.T) {
	t.Parallel()
	for name, c := range map[string]struct{ code, says string }{
		"behind the end":    {"fn f(args: List[bytes]) -> int:\n    ensure 0 <= args[3][0]\n    return 0\n", "a promise of f"},
		"the other case":    {"fn f(kept: Kept) -> int:\n    ensure areBytes(kept.why.value)\n    return 0\n", "a promise of f"},
		"a key that is not": {"fn f(kept: Kept) -> int:\n    ensure areBytes(kept.by.get(\"a\").value)\n    return 0\n", "a promise of f"},
		"plain numbers":     {"fn f(rows: List[List[int]]) -> int:\n    require len(rows) > 0\n    ensure all(0 <= n < 256 for n in rows[0])\n    return 0\n", "a promise of f"},
		"less than a byte":  {"fn f(args: List[bytes]) -> int:\n    require len(args) > 0\n    ensure all(c < 255 for c in args[0])\n    return 0\n", "a promise of f"},
		"a lemma":           {"lemma f(args: List[bytes]):\n    require len(args) > 0\n    ensure areBytes(args[0])\n    pass\n", "a promise of f"},
		"a ghost that is wrong": {"fn f(k: int) -> int:\n    require 0 <= k <= 200\n    return beside(1, Row(k, \"a\"))\n",
			"what always holds of Row"},
		"a ghost that is stored in another way": {"fn f(k: int) -> int:\n    return besideTwo(Two(k, 0))\n", "what always holds of Two"},
		"a ghost of a proof":                    {"fn f(ghost k: int) -> int:\n    proof:\n        row = Row(k, \"a\")\n    return beside(1, row)\n", "what always holds of Row"},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			r := check(t, map[string]string{"spec.sa": keptSpec, "a.sa": keptCode + "\n" + c.code})
			if r.OK {
				t.Fatal("it passes")
			}
			for _, d := range r.Diagnostics {
				if !strings.Contains(d.Message, c.says) {
					t.Errorf("another mistake: %v", d)
				}
			}
		})
	}
}

// A type whose values can be made larger in steps breaks its invariant on the way, so what a
// method calls then knows nothing of it.
func TestTheSelfOfAMethodThatChangesIt(t *testing.T) {
	t.Parallel()
	const spec = "type Pair(low: int, high: int):\n    invariant self.low <= self.high\n\n    fn moveTo(mut self, n: int):\n        ensure self == Pair(n, n)\n"
	const code = "impl Pair:\n    low: int\n    high: int\n\n    represents Pair(self.low, self.high)\n    invariant self.low <= self.high\n\n    impl moveTo(mut self, n: int):\n        self.low = n\n        LOOK\n        self.high = n\n\nfn look(pair: view Pair):\n    ensure pair.low <= pair.high\n    pass\n\nfn beside(ghost pair: Pair):\n    ensure pair.low <= pair.high\n    pass\n"
	for _, look := range []string{"look(self)", "beside(self)"} {
		if r := check(t, map[string]string{"spec.sa": spec, "a.sa": strings.Replace(code, "LOOK", look, 1)}); r.OK {
			t.Errorf("%s passes", look)
		}
	}
	if r := check(t, map[string]string{"spec.sa": spec, "a.sa": strings.Replace(code, "LOOK", "pass", 1)}); !r.OK {
		t.Error(r.Diagnostics)
	}
}
