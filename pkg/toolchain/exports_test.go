package toolchain

import (
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/frontend"
)

// stock is a module in which each kind of name is exported once, and one is not.
var stock = map[string]string{
	"stock/spec.sa": `pub const limit = 10

pub type Shop(money: List[int]):
    fn total(self) -> int:
        return sum(x for x in self.money)

    fn held(self) -> int:
        return len(self.money)

pub type Colour = Red | Green

type Queue = List[int]:
    fn new() -> Queue:
        ensure result == []

    fn add(mut self, x: int):
        ensure self == old(self) + [x]

fn eat(xs: List[int]) -> int:
    return len(xs)

fn isSpace(c: int) -> bool:
    return c == ' ' or 9 <= c <= 13

pub fn sound(shop: Shop) -> bool:
    return all(positive(x) for x in shop.money)

fn positive(x: int) -> bool:
    return x >= 0

pub law soundAdds(shop: Shop, x: int):
    require sound(shop) and x >= 0
    ensure sound(Shop(shop.money + [x]))
`,
	"stock/stock.sa": `impl Shop:
    pub impl held(self) -> int

pub impl Queue:
    items: List[int]
    represents self.items

    pub impl new() -> Queue:
        return Queue([])

    pub impl add(mut self, x: int):
        self.items.push(x)

pub impl eat(move xs: List[int]) -> int:
    return len(xs)

pub impl isSpace(c: int) -> bool

proof soundAdds(shop: Shop, x: int):
    pass
`,
}

// What code, promises and proofs of another module can do with it.
func TestExports(t *testing.T) {
	t.Parallel()
	for _, c := range []struct{ name, code, refused, says string }{
		{"an impl", "fn f(move xs: List[int]) -> int:\n    return stock.eat(xs)\n", "", ""},
		{"an impl without a body", "fn f() -> bool:\n    ensure result\n    return stock.isSpace(' ')\n", "", ""},
		{"a constant and the cases of a type", "fn f() -> stock.Colour:\n    return stock.Red if stock.limit > 5 else stock.Green\n", "", ""},
		{"a type with an impl", "fn f() -> stock.Queue:\n    ensure result == [1]\n    mut q = stock.Queue.new()\n    q.add(1)\n    return q\n", "", ""},
		{"a method without a body", "fn f(s: stock.Shop) -> int:\n    ensure result == len(s.money)\n    return s.held()\n", "", ""},
		{"an idea in a proof", "lemma f(s: stock.Shop):\n    require stock.sound(s)\n    ensure stock.sound(stock.Shop(s.money + [1]))\n    stock.soundAdds(s, 1)\n", "", ""},
		{"an impl in a proof", "lemma f(xs: List[int]):\n    ensure stock.eat(xs) == len(xs)\n    pass\n", "", ""},
		{"what an idea rests on is seen", "lemma f():\n    ensure stock.sound(stock.Shop([3]))\n    pass\n", "", ""},
		{"but not written", "lemma f():\n    ensure stock.positive(3)\n    pass\n", "private", "only the module stock can use positive"},
		{"an idea in code", "fn g(s: stock.Shop) -> bool:\n    return stock.sound(s)\n\nfn f(mut n: int, s: stock.Shop):\n    if g(s):\n        n = 1\n", "private", "pub impl sound"},
		{"a method that code cannot call", "fn f(s: stock.Shop) -> int:\n    return s.total()\n", "private", "only the module stock can use Shop.total"},
		{"an argument that was given away", "fn f(move xs: List[int]) -> int:\n    n = stock.eat(xs)\n    return n + len(xs)\n", "moved", "xs was moved"},
	} {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			files := map[string]string{"a.sa": "use stock\n\n" + c.code}
			for n, s := range stock {
				files[n] = s
			}
			wants(t, check(t, files), c.refused, c.says)
		})
	}
}

func wants(t *testing.T, r *Result, code, says string) {
	t.Helper()
	switch {
	case code == "":
		for _, d := range r.Diagnostics {
			t.Errorf("%s\n goal %s", d, d.Goal)
		}
	case len(r.Diagnostics) == 0 || r.Diagnostics[0].Code != code || !strings.Contains(r.Diagnostics[0].Message, says):
		t.Errorf("got %v, not %s: %s", r.Diagnostics, code, says)
	}
}

// Where pub stands, and what it asks for.
func TestWhereExportsStand(t *testing.T) {
	t.Parallel()
	const f = "fn f(n: int) -> int:\n    return n\n"
	for _, c := range []struct{ name, spec, code, refused, says string }{
		{"private", "private " + f, "", "syntax", "a name without pub is known to its module only"},
		{"private before a field", "type T(n: int)\n", "impl T:\n    private n: int\n", "syntax", "a name without pub is known to its module only"},
		{"an impl without a promise", "fn g() -> int:\n    return 1\n", "pub impl f(n: int) -> int:\n    return n\n", "unknown-spec", "declare fn f in spec.sa"},
		{"a function of the code", f, "pub fn g() -> int:\n    return 1\n", "syntax", "pub impl g"},
		{"a constant of the code", f, "pub const g = 1\n", "syntax", "pub const g belongs there"},
		{"a proof", f + "\nlaw l():\n    ensure 1 == 1\n", "pub proof l():\n    pass\n", "syntax", "pub does not stand before proof"},
		{"both", "pub " + f, "pub impl f(n: int) -> int:\n    return n\n", "syntax", "pub impl f"},
		{"an idea that the module computes faster", "pub " + f, "impl f(n: int) -> int:\n    return n\n", "", ""},
		{"what only an impl can do", "pub fn f(mut xs: List[int]):\n    ensure xs == old(xs) + [1]\n", "impl f(mut xs: List[int]):\n    xs.push(1)\n", "syntax", "pub impl f"},
		{"a type that is not exported", "type T(n: int)\n\nfn f(t: T) -> int:\n    return t.n\n", "pub impl f(t: T) -> int\n", "private", "whoever uses f has to know T"},
		{"an idea about such a type", "type T(n: int)\n\npub fn f(t: T) -> int:\n    return t.n\n", "", "private", "whoever uses f has to know T"},
		{"a method of such a type", "type T(n: int):\n    fn f(self) -> int:\n        return self.n\n", "impl T:\n    pub impl f(self) -> int\n", "private", "whoever uses T.f has to know T"},
		{"a type stored as it is declared", "type T(n: int):\n    fn f(self) -> int:\n        return self.n\n", "pub impl T:\n    impl f(self) -> int:\n        return self.n\n", "syntax", "pub type T"},
		{"a type with an impl of its own", "pub type T = List[int]:\n    fn new() -> T:\n        ensure result == []\n", "impl T:\n    xs: List[int]\n    represents self.xs\n    impl new() -> T:\n        return T([])\n", "syntax", "pub impl T"},
		{"a field that stands for nothing outside", "type T = List[int]:\n    fn new() -> T:\n        ensure result == []\n", "pub impl T:\n    pub xs: List[int]\n    represents self.xs\n    pub impl new() -> T:\n        return T([])\n", "syntax", "only its methods know its field xs"},
		{"no body and no pub", f, "impl f(n: int) -> int\n", "syntax", "without a body is there for code of other modules"},
		{"no body and no answer", "fn f(n: int) -> int:\n    ensure result > 0\n", "pub impl f(n: int) -> int\n", "syntax", "needs a body"},
		{"no body where code cannot run it", "fn f(xs: List[int]) -> List[int]:\n    return xs + xs\n", "pub impl f(xs: List[int]) -> List[int]\n", "", "needs an impl with a body"},
		{"no body where it does not fit", "fn f(n: int) -> int:\n    return n + 1\n", "pub impl f(n: int) -> int\n", "unproved", "fits in int"},
	} {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			files := map[string]string{"spec.sa": c.spec}
			if c.code != "" {
				files["a.sa"] = c.code
			}
			r := check(t, files)
			if c.refused == "" && c.says != "" {
				if len(r.Diagnostics) == 0 || !strings.Contains(r.Diagnostics[0].Message, c.says) {
					t.Errorf("got %v, not %s", r.Diagnostics, c.says)
				}
				return
			}
			wants(t, r, c.refused, c.says)
		})
	}
}

// An impl takes all that its promise lets a caller give it.
func TestImplAdmitsWhatIsPromised(t *testing.T) {
	t.Parallel()
	const body = "    return 0\n"
	for _, c := range []struct{ name, params, require, impl, refused string }{
		{"the same type", "n: int", "", "n: int", ""},
		{"a smaller one", "n: int", "", "n: u32", "unproved"},
		{"a smaller one that a require allows", "n: int", "    require 0 <= n < 4294967296\n", "n: u32", ""},
		{"one without numbers below 0", "n: int", "    require n > -5\n", "n: u64", "unproved"},
		{"a list", "xs: List[int]", "", "xs: List[u16]", "unproved"},
		{"a list that a require allows", "xs: List[int]", "    require all(0 <= x < 65536 for x in xs)\n", "xs: List[u16]", ""},
		{"bytes", "xs: bytes", "", "xs: bytes", ""},
		{"a list in a list", "xs: List[List[int]]", "", "xs: List[List[u16]]", "unproved"},
		{"a text for numbers", "xs: List[List[int]]", "", "xs: List[bytes]", "signature"},
		{"a case", "n: Option[int]", "", "n: Option[u8]", "signature"},
	} {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			wants(t, check(t, map[string]string{
				"spec.sa": "fn f(" + c.params + ") -> int:\n" + c.require + "    ensure result >= 0\n",
				"a.sa":    "pub impl f(" + c.impl + ") -> int:\n" + body,
			}), c.refused, "")
			// The same for a function that changes something.
			wants(t, check(t, map[string]string{
				"spec.sa": "fn f(" + c.params + ", mut out: List[int]):\n" + c.require + "    ensure out == old(out) + [0]\n",
				"a.sa":    "pub impl f(" + c.impl + ", mut out: List[int]):\n    out.push(0)\n",
			}), c.refused, "")
		})
	}
}

// The fields of an impl belong to its module, unless they have pub.
func TestFieldsOfAnImpl(t *testing.T) {
	t.Parallel()
	files := map[string]string{
		"lib/spec.sa": "type Pair(a: int, b: int)\n\nfn pair() -> Pair:\n    return Pair(1, 2)\n",
		"lib/lib.sa":  "pub impl Pair:\n    pub a: int\n    b: int\n\npub impl pair() -> Pair:\n    return Pair(1, 2)\n\nfn sum(p: Pair) -> int:\n    require p.a == 1 and p.b == 2\n    return p.a + p.b\n",
	}
	for field, refused := range map[string]string{"a": "", "b": "private"} {
		files["a.sa"] = "use lib\n\nfn f() -> int:\n    p = lib.pair()\n    return p." + field + "\n"
		wants(t, check(t, files), refused, "")
	}
}

func TestDocListsExports(t *testing.T) {
	t.Parallel()
	dir := t.TempDir()
	for name, text := range map[string]string{
		"spec.sa": "use lib\n\npub fn both() -> int:\n    return lib.twice(1)\n",
		"lib/spec.sa": `use std::time

const hidden = 3

# How many there are.
pub const most = 4

type Secret(n: int)

# Two numbers.
type Pair(a: int, b: int):
    # Both together.
    fn sum(self) -> int:
        return self.a + self.b

    fn inner(self) -> int:
        return self.a

    # Whether a comes first.
    pub fn ordered(self) -> bool:
        return self.a <= self.b

# Twice n.
fn twice(n: int) -> int:
    require 0 <= n < 1000
    return 2 * n

fn helper(n: int) -> int:
    return n

fn clock() -> int:
    ensure result >= 0

fn add(mut xs: List[int], x: int):
    ensure xs == old(xs) + [x]

fn doubled[T: Sized](x: T) -> Result[
    int, string
]:
    return Ok(2 * x.count())

pub interface Sized:
    fn count(self) -> int

    fn show(self, mut out: bytes)

pub law even(n: int):
    ensure twice(n) % 2 == 0
`,
		"lib/lib.sa": `use std::time

pub impl Pair:
    pub a: u32
    b: int

    pub impl sum(self) -> int:
        return self.a + self.b

pub impl twice(n: u32) -> int:
    ensure result < 2000
    return 2 * n

pub impl clock() -> int:
    return time.now().seconds

pub impl add(mut xs: List[int], x: int):
    xs.push(x)

pub impl doubled[T: Sized](x: T) -> Result[int, string]:
    mut out: bytes = []
    x.show(mut out)
    return Ok(2 * x.count())

proof even(n: int):
    pass
`,
	} {
		p := filepath.Join(dir, name)
		if err := os.MkdirAll(filepath.Dir(p), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(p, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	want := []frontend.Export{
		{Name: "most", Kind: "const", Text: "# How many there are.\npub const most = 4"},
		{Name: "Pair", Kind: "type", Text: `# Two numbers.
type Pair(a: int, b: int):
    # Both together.
    pub impl sum(self) -> int:
        return self.a + self.b

    # Whether a comes first.
    pub fn ordered(self) -> bool:
        return self.a <= self.b

pub impl Pair:
    pub a: u32`},
		{Name: "twice", Kind: "impl", Text: "# Twice n.\npub impl twice(n: u32) -> int:\n    require 0 <= n < 1000\n    ensure result < 2000\n    return 2 * n"},
		{Name: "clock", Kind: "impl", Text: "# It may give something else each time.\npub impl clock() -> int:\n    ensure result >= 0", Varies: true},
		{Name: "add", Kind: "impl", Text: "pub impl add(mut xs: List[int], x: int):\n    ensure xs == old(xs) + [x]"},
		// The body says what it gives, whatever a type does.
		{Name: "doubled", Kind: "impl", Text: "pub impl doubled[T: Sized](x: T) -> Result[int, string]:\n    return Ok(2 * x.count())"},
		{Name: "Sized", Kind: "interface", Text: "pub interface Sized:\n    fn count(self) -> int\n\n    fn show(self, mut out: bytes)"},
		{Name: "even", Kind: "law", Text: "pub law even(n: int):\n    ensure twice(n) % 2 == 0"},
	}
	r, err := Doc(dir, "lib")
	if err != nil || len(r.Diagnostics) > 0 {
		t.Fatal(err, r)
	}
	if !slices.Equal(r.Exports, want) {
		for _, e := range r.Exports {
			t.Errorf("%s %s %v\n%s\n", e.Kind, e.Name, e.Varies, e.Text)
		}
	}
	if r, err = Doc(dir, ""); err != nil || len(r.Exports) != 1 || r.Exports[0].Name != "both" {
		t.Errorf("the package itself: %v %v", r, err)
	}
	if r, err = Doc("std::uuid", ""); err != nil || len(r.Exports) < 5 {
		t.Errorf("std::uuid: %v %v", r, err)
	}
	if r, err = Doc(dir, "nothing"); err != nil || len(r.Diagnostics) != 1 || r.Diagnostics[0].Code != "unknown-module" {
		t.Errorf("no such module: %v %v", r, err)
	}
}
