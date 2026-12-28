package toolchain

import (
	"slices"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/core"
)

// Whoever has several mistakes sees all of them at once, and none that only follows from
// another one. Nothing is proved of such a package.
//
// [spec: proving/all-mistakes-at-once]
func TestAllMistakesAtOnce(t *testing.T) {
	t.Parallel()
	for name, c := range map[string]struct {
		files map[string]string
		want  []string
	}{
		"in one package": {map[string]string{
			"spec.sa": `type Item(name: string, price: int)

fn total(items: List[Item]) -> int:
    return sum(i.price for i in items)

fn cheapest(items: List[Item]) -> Option[int]:
    ensure result is None or 0 <= result.value < len(items)

fn later(n: int) -> int:
    ensure result == n + 1

fn names(items: List[Item]) -> List[strin]:
    ensure len(result) == len(items)
`,
			"shop.sa": `use std::nowhere

impl total(items: List[Item]) -> int:
    mut out = 0
    for item in items:
        out += item.prise
    return ou

impl cheapest(items: List[Item]) -> Option[int]:
    mut best: Option[int] = None
    lowest = helper(items)
    for i in range(items.len():
        if lowest > items[i].price:
            best = Some(i)
    size = "a" + 1
    print(size)
    return best

fn helper(items: List[Item]) -> int:
    count = items.size()
    return count + 1
`}, []string{
			"shop.sa:1:5: unknown-module", "shop.sa:6:20: type", "shop.sa:7:12: unknown-name", "shop.sa:12:31: syntax", "shop.sa:15:18: type",
			"shop.sa:16:5: unknown-name", "shop.sa:20:18: unknown-name", "spec.sa:9:1: unimplemented-spec", "spec.sa:12:1: unknown-type",
		}},
		"below a head that is wrong": {map[string]string{"a.sa": `fn f(xs: List[int]) -> int:
    require len(xs) > "a"
    if nothing(xs):
        return xs.first()
    at = missing(xs)
    if at > 3:
        return at
    return "b"
`}, []string{"a.sa:2:13: type", "a.sa:3:8: unknown-name", "a.sa:4:18: unknown-name", "a.sa:5:10: unknown-name", "a.sa:8:12: type"}},
		"of functions that nothing uses": {map[string]string{"a.sa": `fn f(n: int) -> int:
    return n + "a"

fn onlyForProofs(xs: List[int]) -> bool:
    return all(xs[i] >= 0 for i in range(len(xs))) and size(xs) >= 0

fn g(n: int) -> int:
    return n + "b"
`}, []string{"a.sa:2:12: type", "a.sa:8:12: type"}},
		"found after all is read": {map[string]string{"a.sa": `fn one(n: int) -> int:
    return one(n - 1)

fn two(n: int) -> int:
    return two(n - 1)
`}, []string{"a.sa:1:1: termination", "a.sa:4:1: termination"}},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			r := check(t, c.files)
			var got []string
			for _, d := range r.Diagnostics {
				got = append(got, d.Pos.String()+": "+d.Code)
			}
			if !slices.Equal(got, c.want) {
				t.Errorf("found %q, not %q: %v", got, c.want, r.Diagnostics)
			}
			if r.OK || r.Proved > 0 {
				t.Errorf("%d claims were proved of what has mistakes", r.Proved)
			}
		})
	}
}

// Who has another name for a parameter than the promise reads which name is wanted.
func TestOtherNameOfAParameter(t *testing.T) {
	t.Parallel()
	for name, files := range map[string]map[string]string{
		"an interface": {"a.sa": coded("v")},
		"a promise": {
			"spec.sa": "type Wallet(cents: int):\n    fn plus(self, value: int) -> int:\n        ensure result == self.cents + value\n",
			"a.sa":    "impl Wallet:\n    impl plus(self, v: int) -> int:\n        return self.cents + v\n",
		},
		"a fn with a body": {
			"spec.sa": "type Wallet(cents: int):\n    fn plus(self, value: int) -> int:\n        return self.cents + value\n",
			"a.sa":    "impl Wallet:\n    impl plus(self, v: int) -> int:\n        return v + self.cents\n",
		},
	} {
		if r := check(t, files); !slices.ContainsFunc(r.Diagnostics, func(d *core.Diagnostic) bool {
			return strings.HasSuffix(d.Message, ": v is called value there")
		}) {
			t.Errorf("%s: %v", name, r.Diagnostics)
		}
	}
}

// What was found before something went wrong in a way that nobody foresaw is still said.
func TestMistakesUntilThereIsNoGoingOn(t *testing.T) {
	t.Parallel()
	if r := check(t, map[string]string{"a.sa": coded("old")}); r.OK || len(r.Diagnostics) == 0 {
		t.Error(r)
	}
}

// coded has a type that a program reads from JSON, with a name for what it reads.
func coded(name string) string {
	return `use std::encoding
use std::encoding::json

type Age(years: int) implements json.Coded:
    fn toJson(self) -> json.Value:
        return json.Null

    fn fromJson(` + name + `: json.Value) -> Result[Age, encoding.Mismatch]:
        mut years = 1
        years += 1
        return Ok(Age(years))

    fn hasJson(self) -> bool:
        return true

    fn isKeptInJson(self) -> bool:
        return false

    proof jsonComesBack(self):
        pass
`
}
