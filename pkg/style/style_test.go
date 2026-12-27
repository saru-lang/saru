package style

import (
	"fmt"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/frontend"
)

// lines repeats a line with a number in it.
func lines(n int, text string) string {
	var b strings.Builder
	for i := range n {
		b.WriteString(strings.ReplaceAll(text, "%", fmt.Sprint(i)))
	}
	return b.String()
}

func TestHints(t *testing.T) {
	const unread = "what cannot be read"
	const calls = "    show(%)\n    names.push(value%)\n"
	for name, c := range map[string]struct {
		code string
		want string // each rule with the line that it is found in
	}{
		"underscore": {"fn f(all_: int) -> int:\n    old_ = all_\n    proof:\n        new_ = 1\n        assert new_ == 1\n    return old_\n", "underscore:1 underscore:2 underscore:4"},
		"a value that nobody needs, and a name twice": {"fn f():\n    _ = g()\n    mut x_ = 1\n    x_ = 2\n    show(x_)\n", "underscore:3"},
		"a field": {"type Pair(first_: int)\n", "underscore:1"},

		"letters":                                {"fn f(w: Window, at: int) -> int:\n    r = look(w, at)\n    return r.size\n", "letter:1"},
		"a text that is given":                   {"fn f(s: bytes) -> int:\n    return size(s)\n\npub impl g(at: int, s: view string) -> int:\n    return size(s)\n", ""},
		"a text of its own":                      {"fn f(name: string) -> int:\n    s: string = name.trim()\n    return size(s)\n", "letter:2"},
		"a text that changes":                    {"fn f(mut s: bytes):\n    s.push(0)\n", "letter:1"},
		"several texts":                          {"fn f(s: List[bytes]) -> int:\n    return size(s)\n", "letter:1"},
		"s for another thing":                    {"fn f(s: Show) -> int:\n    return size(s)\n", "letter:1"},
		"letters for places, counts and nothing": {"fn f(n: int) -> int:\n    for i in range(n):\n        for j, _ in rows:\n            show(i, j)\n    return 0\n", ""},
		"a calculation":                          {"fn f(v: Point, k: List[int]) -> int:\n    return v.x * 2 + k[3]\n", ""},
		"two of one kind":                        {"fn f(a: Name, b: Name) -> bool:\n    return isLess(a, b)\n", ""},
		"two parameters alike":                   {"fn f(key: bytes, r: view bytes, s: view bytes) -> bool:\n    return isRight(key, r, s)\n", ""},
		"a value of any type":                    {"fn f[T](t: T, k: List[T]) -> bool:\n    return holds(k, t)\n", ""},
		"any element":                            {"fn f(xs: List[Name]):\n    for x in xs:\n        show(x)\n", ""},
		"in one line":                            {"fn f(names: List[Name]) -> List[int]:\n    return [size(w) for w in names]\n", ""},
		"in a proof":                             {"lemma f(s: bytes):\n    ensure true\n    t = s\n    assert t == s\n\nfn g(ghost s: bytes):\n    proof:\n        t = s\n        assert t == s\n", ""},
		"a loop over names":                      {"fn f(names: List[Name]):\n    for w in names:\n        show(w)\n", "letter:2"},
		"in a case":                              {"fn f(found: Option[Name]):\n    match found:\n        case Some(w):\n            show(w)\n        case None:\n            pass\n", "letter:3"},

		"long":                    {"fn f():\n" + lines(21, calls), "long:1"},
		"40 lines":                {"fn f():\n" + lines(20, calls), ""},
		"long in a type":          {"impl T:\n    size: int\n\n    fn f(self):\n" + strings.ReplaceAll("\n"+lines(21, calls), "\n    ", "\n        ")[1:], "long:4"},
		"proofs do not count":     {"fn f():\n    ensure true\n" + lines(20, calls) + "    assert a == b:\n" + lines(9, "        c%()\n") + "    proof:\n" + lines(9, "        c%()\n"), ""},
		"a list":                  {"fn f() -> List[int]:\n    return [\n" + lines(60, "        %,\n") + "        0\n    ]\n", ""},
		"a long calculation":      {"fn f(first: int) -> int:\n    mut sum = first\n" + lines(60, "    sum = sum * first + %\n") + "    return sum\n", ""},
		"a calculation in a list": {"fn f(mut table: List[int], first: int):\n" + lines(60, "    table[%] = first * %\n"), ""},
		"a match as a table":      {"fn f(kind: Kind) -> int:\n    match kind:\n" + lines(60, "        case K%:\n            return %\n"), ""},
		"a table of questions":    {"fn f(code: int) -> int:\n" + lines(60, "    if code == %:\n        return %\n") + "    return 0\n", ""},

		"deep":                   {"fn f():\n    for _ in range(9):\n        if a:\n            while b:\n                match c:\n                    case Some(name):\n                        if d:\n                            show(name)\n", "deep:7"},
		"four levels":            {"fn f():\n    for _ in range(9):\n        if a:\n            while b:\n                match c:\n                    case Some(name):\n                        show(name)\n", ""},
		"a table that is halved": {"fn f(at: int) -> int:\n    if at < 8:\n        if at < 4:\n            if at < 2:\n                if at < 1:\n                    if at < 0:\n                        return 0\n                    return 1\n                return 2\n            return 3\n        return 4\n    return 5\n", ""},

		"a choice":                {"fn f(yes: bool) -> int:\n    return 1 if yes else 2\n", ""},
		"a choice between three":  {"fn f(yes: bool, no: bool) -> int:\n    return 1 if yes else 2 if no else 3\n", "choice:2"},
		"a choice over two lines": {"fn f(yes: bool) -> int:\n    return first\n        if yes\n        else second\n", "choice:2"},
		"a choice in a promise":   {"fn f(yes: bool, no: bool) -> int:\n    ensure result == (1 if yes else 2 if no else 3)\n    return g(yes, no)\n", ""},

		unread: {"fn f(:\n", ""},
	} {
		t.Run(name, func(t *testing.T) {
			if _, d := frontend.Sketch("a.sa", c.code); (d != nil) != (name == unread) {
				t.Fatal(d)
			}
			var got []string
			for _, h := range Module(map[string]string{"a.sa": c.code}) {
				got = append(got, fmt.Sprintf("%s:%d", h.Rule, h.Pos.Line))
			}
			if strings.Join(got, " ") != c.want {
				t.Errorf("got %v, not %s, in\n%s", got, c.want, c.code)
			}
		})
	}
	// The file with the promises has no code.
	if got := Module(map[string]string{"spec.sa": "fn f(s: bytes) -> int:\n    return 1 if len(s) == 0 else 2 if len(s) == 1 else 3\n"}); len(got) > 0 {
		t.Error(got)
	}
}
