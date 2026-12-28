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
		config = "type Config(name: string, port: int)\n\n"
		plain  = "type Plain(name: string) implements Clone\n\n"
		twice  = "fn twice[T: Clone](x: T) -> List[T]:\n    return [x.clone(), x.clone()]\n\n"
		pool   = "type Pool[T](items: List[T]):\n    fn len(self) -> int:\n        return len(self.items)\n\n    fn copies[T: Clone](self) -> List[T]:\n        return self.items.clone()\n\n"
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
		"a field that has one owner":    {"", config + "type Site(at: Config) implements Clone\n", "a Site cannot be there twice, because its field at has a Config, which has one owner"},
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
		"an interface that does not":    {"", "interface Named:\n    fn name(self) -> string\n\nfn f[T: Named](x: T) -> T:\n    return x.clone()\n", "since Named does not ask for that; it does with fn clone(self) -> Self"},
		"a type for one that asks":      {"", "interface Named:\n    fn clone(self) -> Self\n    fn name(self) -> string\n\ntype A(text: string) implements Named:\n    fn name(self) -> string:\n        return self.text.clone()\n", "write implements Clone, Named"},
		"the name":                      {"", "interface Clone:\n    fn name(self) -> string\n", "use another name"},
		"values of a Map":               {"", config + "fn f(m: Map[string, Config]) -> int:\n    return len(m) + len(m.values())\n", "a Config has one owner"},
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
