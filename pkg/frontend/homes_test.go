package frontend

import (
	"strings"
	"testing"

	"github.com/saru-lang/saru/std"
)

// with gives the library with some files in the place of those that it has.
func with(files map[string]string) Library {
	return func(module string) map[string]string {
		out := map[string]string{}
		for name, text := range files {
			if name[:strings.LastIndexByte(name, '/')] == module {
				out[name] = text
			}
		}
		if len(out) == 0 {
			return std.Module(module)
		}
		return out
	}
}

// A claim about any List[T] is proved once, and the code of it is looked at again for each
// T. So a method of lists must be the same one when T is u8, which makes the list bytes, or
// an entry of a Map, whose list is that Map in promises. A library that has two of one name
// is refused where a value could have both.
func TestOneNameIsOneMethod(t *testing.T) {
	t.Parallel()
	const (
		list  = "std/builtin/list/spec.sa"
		bytes = "std/builtin/bytes/spec.sa"
		place = "pub fn place[T](xs: List[T], x: T) -> bool:\n    return x in xs\n"
		sized = "pub interface Sized:\n    fn width(self) -> int\n\n"
		user  = "fn f[T](xs: List[T], x: T) -> bool:\n    return xs.place(x)\n\nfn g(b: bytes) -> bool:\n    return f(b, 1)\n"
	)
	bounded := sized + strings.Replace(place, "[T]", "[T: Sized]", 1)
	for name, c := range map[string]struct {
		lib        map[string]string
		user, says string
	}{
		"lists alone": {map[string]string{list: place}, user, ""},
		"bytes with another meaning": {
			map[string]string{list: place, bytes: "pub fn place(s: bytes, x: int) -> bool:\n    return not x in s\n"}, user,
			"place cannot be a method of List, because bytes, which is a List[u8], has one of this name",
		},
		"bytes with another parameter": {
			map[string]string{list: place, bytes: "pub fn place(s: bytes, part: bytes) -> bool:\n    return s == part\n"}, user,
			"place cannot be a method of List",
		},
		"one of bytes without pub": {
			map[string]string{list: place, bytes: "pub fn other(s: bytes) -> int:\n    return 1\n\nfn place(s: bytes) -> int:\n    return other(s)\n"}, user,
			"place cannot be a method of List",
		},
		"bytes, and lists of what is no u8": {
			map[string]string{list: bounded, bytes: "pub fn place(s: bytes, x: int) -> bool:\n    return not x in s\n"},
			"fn g(b: bytes) -> bool:\n    return b.place(1)\n", "",
		},
		"such a list of u8": {
			map[string]string{list: bounded}, "fn g(b: bytes) -> bool:\n    return b.place(1)\n",
			"their elements do not implement Sized",
		},
		"a function of bytes that is no method": {
			map[string]string{list: place, bytes: "pub fn place(n: int) -> bytes:\n    return [n % 256]\n"}, user,
			"place cannot be a method of List",
		},
		"a name that a Map has in promises": {
			map[string]string{list: "pub fn has[T](xs: List[T], x: T) -> bool:\n    return x in xs\n"},
			"fn f[T](xs: List[T], x: T) -> bool:\n    return xs.has(x)\n",
			"has cannot be a method of List, because a Map, which promises see as the list of its entries, has one",
		},
		"a name that every list has": {
			map[string]string{list: "pub fn pop[T](xs: List[T]) -> List[T]:\n    return xs[1:]\n"},
			"fn f(xs: List[int]) -> List[int]:\n    return xs.pop()\n",
			"pop cannot be a method of List, because every list has one of this name",
		},
		"a copy of any value": {
			map[string]string{list: "pub fn clone[T](xs: List[T]) -> List[T]:\n    return xs[1:]\n"},
			"fn f(xs: List[int]) -> List[int]:\n    return xs.clone()\n",
			"clone cannot be a method of List",
		},
		"a name that every value has, with other parameters": {
			map[string]string{list: "pub fn clone[T](xs: List[T], from: int, x: T) -> List[T]:\n    return xs[:from] + [x]\n"},
			"fn f(xs: List[int]) -> List[int]:\n    return xs.clone(1, 2)\n", "",
		},
		"a name that the list of effects has": {
			map[string]string{list: "pub fn connects[T](xs: List[T]) -> int:\n    return 7\n"},
			"fn f[T](xs: List[T]) -> int:\n    return xs.connects()\n\nfn g(did: List[effects.Effect]) -> int:\n    return f(did)\n",
			"connects cannot be a method of List, because the list of effects has one",
		},
		"what an interface of the library asks of bytes": {
			map[string]string{list: "pub fn before[T](xs: List[T], b: List[T]) -> bool:\n    return len(xs) > len(b)\n"},
			"fn f(xs: List[int]) -> bool:\n    return xs.before(xs)\n\nfn g(b: bytes) -> bytes:\n    return min(b, b)\n",
			"before cannot be a method of List, because bytes, which is a List[u8], has one",
		},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			_, d := Load(&Package{Shown: true, Files: map[string]string{"spec.sa": c.user}}, with(c.lib))
			if c.says == "" && d != nil || c.says != "" && (d == nil || !strings.Contains(d.Message, c.says)) {
				t.Errorf("got %v, not %q", d, c.says)
			}
		})
	}
}

// What is no method of a value is refused with what to write.
func TestMethodsOfTypesOfTheLanguage(t *testing.T) {
	t.Parallel()
	for name, c := range map[string]struct{ spec, code, says string }{
		"a list":                              {"fn f(xs: List[int]) -> List[int]:\n    return xs.sort()\n", "", ""},
		"bytes":                               {"fn f(b: bytes) -> bytes:\n    return b.sort()\n", "", ""},
		"a list written out":                  {"fn f(n: int) -> List[int]:\n    return [n, 1].sort()\n", "", ""},
		"a part of a list":                    {"fn f(xs: List[int]) -> List[int]:\n    return xs[1:].sort()\n", "", ""},
		"a string in promises":                {"fn f(s: string) -> string:\n    return s.sort()\n", "", "a string has no method sort; its bytes have, as in s.bytes.sort(...)"},
		"a string in code":                    {"fn f(s: string) -> bool:\n    ensure true\n", "impl f(s: string) -> bool:\n    return s.isSorted()\n", "a string has no method isSorted; its bytes have"},
		"a literal":                           {"fn f(n: int) -> bool:\n    return \"ab\".isSorted()\n", "", "a string has no method isSorted; its bytes have"},
		"the bytes of one":                    {"fn f(s: string) -> bool:\n    return s.bytes.isSorted()\n", "", ""},
		"a Set in code":                       {"fn f(s: Set[int]) -> bool:\n    ensure true\n", "impl f(s: Set[int]) -> bool:\n    return s.isSorted()\n", "Set[int] has no method isSorted"},
		"elements without an order":           {"type P(a: int)\n\nfn f(xs: List[P]) -> List[P]:\n    return xs.sort()\n", "", "P does not implement Ordered"},
		"any elements":                        {"fn f[T](xs: List[T]) -> List[T]:\n    return xs.sort()\n", "", "T does not implement Ordered"},
		"a method on the type":                {"fn f(xs: List[int]) -> List[int]:\n    return List.sort(xs)\n", "", "sort is a method: write x.sort(...) for List.sort(x, ...)"},
		"a law of char":                       {"law f(c: char):\n    ensure c.isSameIgnoringCase(c.nextCase())\n", "proof f(c: char):\n    char.fourCasesAtMost(c)\n", ""},
		"a law of char on a value":            {"law f(c: char):\n    ensure c.isSameIgnoringCase(c.nextCase())\n", "proof f(c: char):\n    c.fourCasesAtMost()\n", "write char.fourCasesAtMost(...)"},
		"a law on a value":                    {"law f(xs: List[int]):\n    ensure len(xs.sort()) == len(xs)\n", "proof f(xs: List[int]):\n    xs.sortLen()\n", "sortLen is a law of List and no method: write List.sortLen(...)"},
		"a law of the type":                   {"law f(xs: List[int]):\n    ensure len(xs.sort()) == len(xs)\n", "proof f(xs: List[int]):\n    List.sortLen(xs)\n", ""},
		"a helper of the home":                {"fn f(xs: List[int]) -> Option[int]:\n    return xs.indexFrom(1, 0)\n", "", "only the module std::builtin::list can use indexFrom"},
		"a type and a constant of the home":   {"fn f(b: bytes) -> Option[bytes.Cut]:\n    return b.cut(\",\")\n", "impl f(b: bytes) -> Option[bytes.Cut] from b:\n    return b.cut(\",\")\n", ""},
		"a type that the home does not have":  {"fn f(b: bytes) -> bytes.Part:\n    return b\n", "", "bytes.Part"},
		"a method of bytes by its type":       {"fn f(b: bytes) -> bool:\n    return bytes.contains(b, \"a\")\n", "", "contains is a method: write x.contains(...) for bytes.contains(x, ...)"},
		"a function of bytes on a value":      {"fn f(b: bytes) -> bool:\n    return b.isSpace()\n", "", "isSpace is a function of bytes and no method: write bytes.isSpace(...)"},
		"what bytes alone have":               {"fn f(xs: List[int]) -> bool:\n    return xs.contains([1])\n", "", "List[int] has no method contains"},
		"what a generic list does not have":   {"fn f[T](xs: List[T]) -> Option[int]:\n    return xs.find(xs)\n", "", "List[T] has no method find"},
		"a place in a string":                 {"fn f(s: string) -> Option[int]:\n    return s.find(\"a\")\n", "", "a string has no method find; its bytes have, as in s.bytes.find(...)"},
		"letters of all kinds, for bytes":     {"fn f(b: bytes) -> bytes:\n    return b.toLower()\n", "", "toLower"},
		"both kinds of replace":               {"fn f(b: bytes) -> bytes:\n    return b.replace(\"a\", \"b\")\n", "impl f(b: bytes) -> bytes:\n    mut c = b.replace(\"a\", \"b\")\n    d = c.replace(\"\")\n    assert d == b.replace(\"a\", \"b\")\n    return d\n", ""},
		"a home in a use line":                {"use std::builtin::bytes\n\nfn f(b: bytes) -> bytes:\n    return b.trim()\n", "", "what std::builtin::bytes has belongs to bytes and needs no use line"},
		"cut was truncate":                    {"fn f(xs: List[int]) -> int:\n    ensure true\n", "impl f(xs: List[int]) -> int:\n    mut ys = xs.clone()\n    ys.cut(1)\n    return 1\n", "truncate leaves the first elements of a list"},
		"an idea in code":                     {"fn f(xs: List[int]) -> int:\n    ensure result >= 0 or true\n", "impl f(xs: List[int]) -> int:\n    return xs.count(1)\n", "count of the module std::builtin::list is for promises and proofs"},
		"a list that code cannot change":      {"fn f(xs: List[int]) -> bool:\n    ensure true\n", "impl f(xs: List[int]) -> bool:\n    xs.sort()\n    return true\n", "xs is not declared mut"},
		"a method of what a type stands for":  {"type Bag = List[int]:\n    fn new() -> Bag:\n        ensure result == []\n\n    fn sort(self) -> int:\n        ensure result >= 7\n\nfn f(n: int) -> int:\n    ensure true\n", "impl Bag:\n    items: List[int]\n    represents self.items\n\n    impl new() -> Bag:\n        return Bag([])\n\n    impl sort(self) -> int:\n        return 7\n\nimpl f(n: int) -> int:\n    b = Bag.new()\n    assert len(b.sort()) == 0\n    return b.sort()\n", "whose sort is another one than that of Bag"},
		"the old name":                        {"use std::slices\n\nfn f(xs: List[int]) -> List[int]:\n    return slices.sort(xs)\n", "", "slices.sort(x, ...) is x.sort(...) now, which needs no use line"},
		"the old name of a law":               {"law f(xs: List[int]):\n    ensure xs == xs\n", "use std::slices\n\nproof f(xs: List[int]):\n    slices.sortLen(xs)\n", "slices.sortLen is List.sortLen(...) now"},
		"what another form has":               {"use std::slices\n\nfn f(xs: List[int]) -> bool:\n    return slices.contains(xs, 1)\n", "", "slices.contains(a, b) is b in a now"},
		"the old module by a name":            {"use std::slices as lists\n\nfn f(xs: List[int]) -> List[int]:\n    return lists.replace(xs, 0, 0, xs)\n", "", "lists.replace(x, ...) is x.replaceRange(...) now"},
		"effects of a list of something else": {"fn f(xs: List[int]) -> int:\n    return xs.connects()\n", "", "List[int] has no method connects"},
		"effects of any list":                 {"fn f[T](xs: List[T], did: List[effects.Effect]) -> int:\n    return xs.connects()\n", "", "List[T] has no method connects"},
		"effects":                             {"fn f(did: List[effects.Effect]) -> List[bytes]:\n    return (did + [effects.Began]).sent().reverse()\n", "", ""},
		"the old module alone":                {"use std::slices\n\nfn f(xs: List[int]) -> List[int]:\n    return xs\n", "", "there is no std::slices: what it had belongs to the types of the language"},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			files := map[string]string{"spec.sa": c.spec}
			if c.code != "" {
				files["a.sa"] = c.code
			}
			_, d := Load(&Package{Shown: true, Files: files}, std.Module)
			if c.says == "" && d != nil || c.says != "" && (d == nil || !strings.Contains(d.Message, c.says)) {
				t.Errorf("got %v, not %q", d, c.says)
			}
		})
	}
}

// Only the parts of a home that a program names something of are loaded.
func TestHomesAreLoadedForWhatIsNamed(t *testing.T) {
	t.Parallel()
	for spec, want := range map[string]string{
		"fn f(xs: List[int]) -> int:\n    return len(xs)\n":                         "",
		"fn f(xs: List[int]) -> List[int]:\n    return xs.sort()\n":                 "std/builtin/list",
		"law f(xs: List[int]):\n    ensure List.none(xs)\n":                         "",
		"fn f(xs: List[int]) -> List[int]:\n    return xs.mapParallel(fn(x) = 1)\n": "std/builtin/list/parallel",
		"fn f(b: Box) -> int:\n    return b.sent()\n":                               "",
		"fn f(n: int) -> int:\n    ensure effects.sent() == []\n":                   "std/builtin/effects",
		"fn f(did: List[effects.Effect]) -> bool:\n    return true\n":               "std/builtin/effects",
	} {
		m := &module{pkg: &Package{}}
		m.read(map[string]string{"spec.sa": spec})
		m.needsHomes(std.Module)
		loaded := ""
		for _, u := range m.uses {
			if HomeAt(u.text) != "" {
				loaded += u.text
			}
		}
		if loaded != want {
			t.Errorf("%q loads %q, not %q", spec, loaded, want)
		}
	}
}

// A list has a method with the name that an interface asks for, and keeps none of its
// promises. TestMethodsAloneImplementNothing has the same for types with a declaration.
func TestMethodsOfAHomeImplementNothing(t *testing.T) {
	t.Parallel()
	const spec = "interface Always:\n    ghost fn isBefore(self, b: Self) -> bool:\n        ensure result\n\n" +
		"type One(n: int) implements Always:\n    fn isBefore(self, b: One) -> bool:\n        return true\n\nlaw wrong():\n    ensure 1 == 2\n"
	for _, args := range []string{"[2], [1]", `"b".bytes, "a".bytes`} {
		code := "lemma holds[T: Always](x: T, y: T):\n    ensure x.isBefore(y)\n    pass\n\nproof wrong():\n    holds(" + args + ")\n    assert [2].isBefore([1])\n"
		_, d := Load(&Package{Shown: true, Files: map[string]string{"spec.sa": spec, "a.sa": code}}, std.Module)
		if d == nil || !strings.Contains(d.Message, "does not implement Always") {
			t.Errorf("%s: got %v", args, d)
		}
	}
}

// A helper can stand in promises although some type has a method with the name of one of
// a list that only code can call, if its parameters say that it is not that one.
func TestReceiversOfHelpers(t *testing.T) {
	t.Parallel()
	const saw = "type Saw(n: int):\n    fn split(self, b: bytes) -> List[bytes]:\n        ensure len(result) >= 0\n\ntype Page(text: bytes, name: string)\n\nfn f(b: bytes) -> bool:\n    ensure result == result\n"
	const code = "impl Saw:\n    impl split(self, b: bytes) -> List[bytes]:\n        return [b.clone()]\n\nimpl f(b: bytes) -> bool:\n    assert helper(b) == helper(b)\n    return true\n\n"
	for name, c := range map[string][2]string{
		"bytes":                     {"fn helper(b: bytes) -> List[bytes]:\n    return b[1:].split(\",\")\n", ""},
		"a name for some of them":   {"fn helper(b: bytes) -> int:\n    c = b + \"a\"\n    return len(c.split(\",\"))\n", ""},
		"a method of a method":      {"fn helper(b: bytes) -> int:\n    return len(b.trim().split(\",\"))\n", ""},
		"a field":                   {"fn helper(b: bytes) -> int:\n    return parts(Page(b, \"\"))\n\nfn parts(p: Page) -> int:\n    return len(p.text.split(\",\")) + len(p.name.split(\",\"))\n", ""},
		"the type that has it":      {"fn helper(b: bytes) -> int:\n    return len(Saw(1).split(b))\n", "helper"},
		"a parameter of that type":  {"fn helper(b: bytes) -> int:\n    return cut(Saw(1), b)\n\nfn cut(s: Saw, b: bytes) -> int:\n    return len(s.split(b))\n", "helper"},
		"a name that is used twice": {"fn helper(b: bytes) -> int:\n    return len([1 for b in [Saw(1)] if len(b.split(\"\")) > 0])\n", "helper"},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			_, d := Load(&Package{Shown: true, Files: map[string]string{"spec.sa": saw, "a.sa": code + c[0]}}, std.Module)
			if c[1] == "" && d != nil || c[1] != "" && (d == nil || !strings.Contains(d.Message, c[1])) {
				t.Errorf("got %v, not %q", d, c[1])
			}
		})
	}
}
