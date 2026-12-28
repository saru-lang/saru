package frontend

import (
	"strings"
	"testing"

	"github.com/saru-lang/saru/std"
)

// A value is there twice only if its type says Clone, and the message has the line to write.
func TestWhatIsThereTwiceSaysSo(t *testing.T) {
	t.Parallel()
	const (
		config  = "type Config(name: string, port: int)\n\n"
		plain   = "type Plain(name: string) implements Clone\n\n"
		point   = "type Point(x: int, y: int)\n\n"
		mode    = "type Mode = On(level: int) | Off\n\n"
		shape   = "interface Shape:\n    fn area(self) -> int\n\ntype Square(side: int) implements Clone, Shape:\n    fn area(self) -> int:\n        return 1\n\n"
		rank    = "type Rank(name: string) implements Ordered:\n    fn before(self, b: Self) -> bool:\n        return self.name < b.name\n\n    proof oneWay(self, b: Self):\n        pass\n\n    proof leadsOn(self, b: Self, c: Self):\n        pass\n\n    proof decides(self, b: Self):\n        pass\n\n"
		largest = "fn largest[T: Ordered + Clone](xs: List[T], other: T) -> T:\n    return other.clone()\n\n"
		twice   = "fn twice[T: Clone](x: T) -> List[T]:\n    return [x.clone(), x.clone()]\n\n"
		pool    = "type Pool[T](items: List[T]):\n    fn len(self) -> int:\n        return len(self.items)\n\n    fn copies[T: Clone](self) -> List[T]:\n        return self.items.clone()\n\n"
	)
	for name, c := range map[string]struct{ spec, code, says string }{
		"without the line":              {"", config + "fn f(c: Config) -> Config:\n    return c.clone()\n", "a Config has one owner, because its type does not say that it can be there twice; if it may, write implements Clone behind the type Config at"},
		"an argument of an open type":   {"fn g() -> int:\n    ensure true\n", config + "impl g() -> int:\n    c = Config(\"a\", 1)\n    s = Some(c.clone())\n    return 1 if s is Some else 0\n", "a Config has one owner"},
		"a type of the library":         {"", "use std::net\n\nfn f(c: net.ClientTls) -> net.ClientTls:\n    ensure true\n    return c.clone()\n", "the module that declares it does not let it be there twice; hand this one on, or make another one"},
		"beside another interface":      {"", "type Note(text: string) implements Written:\n    fn text(self) -> string:\n        return \"a\"\n\nfn f(n: Note) -> Note:\n    return n.clone()\n", "write implements Clone, Written behind the type Note at"},
		"with the line":                 {"", plain + "fn f(c: Plain) -> Plain:\n    return c.clone()\n", ""},
		"numbers, truth and texts":      {"", "fn f(n: int, b: bool, s: string, x: f64) -> bool:\n    return n.clone() == n and b.clone() == b and s.clone() == s and x.clone() == x\n", ""},
		"what is in a list":             {"", config + "fn f(xs: List[Config]) -> List[Config]:\n    return xs.clone()\n", "this List[Config] cannot be copied: a Config has one owner"},
		"appending a list":              {"", config + "fn f(xs: List[Config]) -> int:\n    mut ys: List[Config] = []\n    ys.append(xs)\n    return len(ys)\n", "a Config has one owner"},
		"what is in an Option":          {"", config + "fn f(x: Option[Config]) -> Option[Config]:\n    return x.clone()\n", "this Option[Config] cannot be copied"},
		"what is in a Map":              {"", plain + "fn f(m: Map[string, Plain]) -> Map[string, Plain]:\n    return m.clone()\n", ""},
		"a field that has one owner":    {"", config + "type Site(at: Config) implements Clone\n", "a Site cannot be there twice, because its field at has a Config: a Config has one owner"},
		"what is closed":                {"", "use std::fs\n\ntype Log(to: fs.File) implements Clone\n", "one"},
		"a type that has itself":        {"", "type Tree(name: string, below: List[Tree]) implements Clone\n\nfn f(t: Tree) -> Tree:\n    return t.clone()\n", ""},
		"an owner more of a Shared":     {"", config + "fn f(c: Shared[Config]) -> Shared[Config]:\n    return c.clone()\n", ""},
		"a change in a Shared":          {"", config + "fn f(move c: Shared[Config]) -> Shared[Config]:\n    mut own = c\n    own.value.port = 3\n    return own\n", "has one owner"},
		"any type":                      {"", "fn f[T](x: T) -> T:\n    return x.clone()\n", "a T may be of a type that cannot be copied; write [T: Clone]"},
		"any type that says it":         {"", twice + plain + "fn f(p: Plain) -> int:\n    return len(twice(p)) + len(twice(1)) + len(twice([\"a\"]))\n", ""},
		"a type that does not, for one": {"fn g() -> int:\n    ensure true\n", twice + config + "impl g() -> int:\n    return len(twice(Config(\"a\", 1)))\n", "a Config has one owner"},
		"any type for one that says it": {"fn f[T](x: T) -> int:\n    ensure true\n", twice + "impl f[T](x: T) -> int:\n    return len(twice(x))\n", "write [T: Clone]"},
		"a promise of any type":         {"fn f[T](x: T) -> List[T]:\n    ensure result == [x, x]\n", "impl f[T](x: T) -> List[T]:\n    return [x.clone(), x.clone()]\n", "write [T: Clone]"},
		"more than the promise asks":    {"fn f[T](x: T) -> List[T]:\n    ensure result == [x, x]\n", "impl f[T: Clone](x: T) -> List[T]:\n    return [x.clone(), x.clone()]\n", "both have to say it"},
		"a proof":                       {"", twice + config + "lemma f(c: Config):\n    ensure twice(c) == [c, c]\n    pass\n", ""},
		"a method that asks more":       {"", pool + plain + "fn f(p: Pool[Plain]) -> int:\n    return len(p.copies())\n", ""},
		"a method that asks too much":   {"fn g() -> int:\n    ensure true\n", pool + config + "impl g() -> int:\n    p = Pool([Config(\"a\", 1)])\n    return p.len() + len(p.copies())\n", "a Config has one owner"},
		"an interface that asks":        {"", "interface Named:\n    fn clone(self) -> Self\n    fn name(self) -> string\n\nfn f[T: Named](x: T) -> T:\n    return x.clone()\n", ""},
		"an interface that does not":    {"", "interface Named:\n    fn name(self) -> string\n\nfn f[T: Named](x: T) -> T:\n    return x.clone()\n", "since Named does not ask for that; write [T: Named + Clone]"},
		"a type for one that asks":      {"", "interface Named:\n    fn clone(self) -> Self\n    fn name(self) -> string\n\ntype A(text: string) implements Named:\n    fn name(self) -> string:\n        return self.text.clone()\n", "write implements Clone, Named"},
		"the name":                      {"", "interface Clone:\n    fn name(self) -> string\n", "use another name"},
		"values of a Map":               {"", config + "fn f(m: Map[string, Config]) -> int:\n    return len(m) + len(m.values())\n", "a Config has one owner"},
		"numbers without the line":      {point + "fn f(p: Point) -> Point:\n    ensure true\n", "impl f(p: Point) -> Point:\n    return p\n", "p is borrowed, so it cannot be moved: a Point has one owner, because its type does not say that it can be there twice; if it may, write implements Clone behind the type Point at"},
		"numbers used again":            {point + "fn f(n: int) -> List[Point]:\n    ensure true\n", "impl f(n: int) -> List[Point]:\n    p = Point(n, 1)\n    return [p, p]\n", "p was moved: a Point has one owner"},
		"numbers that are handed on":    {"", point + "fn f(n: int) -> Point:\n    p = Point(n, 1)\n    q = p\n    return q\n", ""},
		"numbers in a list":             {point + "fn f(ps: List[Point]) -> Point:\n    require len(ps) > 0\n    ensure true\n", "impl f(ps: List[Point]) -> Point:\n    return ps[0]\n", "a Point has one owner"},
		"numbers chosen":                {point + "fn f(n: int, p: Point, q: Point) -> int:\n    ensure true\n", "impl f(n: int, p: Point, q: Point) -> int:\n    r = p if n == 1 else q\n    return r.x\n", "a Point has one owner"},
		"numbers with the line":         {"", "type Point(x: int, y: int) implements Clone\n\nfn f(p: Point) -> List[Point]:\n    q = p\n    return [p, q, q]\n", ""},
		"cases without fields":          {"", "type Color = Red | Blue\n\nfn f(c: Color) -> List[Color]:\n    return [c, c]\n", ""},
		"a case with a field":           {mode + "fn f(m: Mode) -> Mode:\n    ensure true\n", "impl f(m: Mode) -> Mode:\n    return m\n", "a Mode has one owner"},
		"an Option of numbers":          {point + "fn f(p: Option[Point]) -> Option[Point]:\n    ensure true\n", "impl f(p: Option[Point]) -> Option[Point]:\n    return p\n", "a Point has one owner"},
		"behind an interface":           {"", shape + "fn f(x: Shape) -> Shape:\n    return x.clone()\n", "a Shape may be of any type that implements it, so it has one owner"},
		"an interface and Clone":        {"", largest + "fn f() -> string:\n    return largest([\"a\"], \"b\")\n", ""},
		"an interface without Clone":    {"", "fn f[T: Ordered](x: T) -> T:\n    return x.clone()\n", "write [T: Ordered + Clone]"},
		"numbers for both":              {"", point + largest + "fn f(p: Point) -> Point:\n    return largest([], p)\n", "Point does not implement Ordered"},
		"a text for both, in order":     {"fn g() -> int:\n    ensure true\n", rank + largest + "impl g() -> int:\n    return 1 if largest([], Rank(\"a\")).name == \"a\" else 0\n", "a Rank has one owner"},
		"three interfaces":              {"", "interface Named:\n    fn name(self) -> string\n\nfn f[T: Ordered + Clone + Named](x: T) -> int:\n    return 1\n", "declare an interface with the functions of Ordered and Named"},
		"Clone twice":                   {"", "fn f[T: Clone + Clone](x: T) -> int:\n    return 1\n", "Clone stands there twice"},
		"a parameter declared twice":    {"", "fn f[T, T](x: T) -> int:\n    return 1\n", "type parameter T is declared twice"},
		"a parameter of the type":       {"", "type Pool[T](items: List[T]):\n    fn f[T](self, x: T) -> int:\n        return 1\n", "T is a type parameter of the type that this method belongs to"},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			files := map[string]string{"a.sa": c.code}
			if c.spec != "" {
				files["spec.sa"] = c.spec
			}
			_, d := Load(&Package{Shown: true, Files: files}, std.Module)
			if c.says == "" && d != nil || c.says != "" && (d == nil || !strings.Contains(d.Message, c.says)) {
				t.Errorf("got %v, not %q", d, c.says)
			}
		})
	}
}

// Whoever writes a package is told of all types at once that need the line, and of each once.
func TestEveryTypeThatNeedsTheLine(t *testing.T) {
	t.Parallel()
	root := &Package{Shown: true, Files: map[string]string{
		"spec.sa": "type Note(text: string)\n\ntype Point(x: int, y: int)\n\ntype Pair(size: Size, note: Note)\n\ntype Size(width: int)\n\nfn run(n: int) -> int:\n    ensure result == n\n",
		"a.sa": `impl run(n: int) -> int:
    notes = [Note("a")]
    more = notes.clone()
    point = Point(1, 2)
    other = point
    again = point
    last = point
    pair = Pair(Size(1), Note("b"))
    pairs = [pair.clone()]
    return n
`,
	}}
	_, first := Load(root, std.Module)
	if first == nil {
		t.Fatal("nothing is wrong with it")
	}
	all, _ := Mistakes(root, std.Module, first, nil)
	for _, name := range []string{"Note", "Point", "Pair", "Size"} {
		n := 0
		for _, d := range all {
			if strings.Contains(d.Message, "write implements Clone behind the type "+name+" at spec.sa") {
				n++
			}
		}
		if n != 1 {
			t.Errorf("%s is named %d times in %v", name, n, all)
		}
	}
}
