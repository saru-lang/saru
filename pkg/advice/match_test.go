package advice

import (
	"maps"
	"testing"
)

func TestMatches(t *testing.T) {
	params := []param{{name: "x"}, {name: "y"}, {name: "n"}}
	for _, c := range []struct {
		pattern, text string
		want          map[string]string
	}{
		{"x", "(a + b)", map[string]string{"x": "a + b"}},
		{"f(x, x + y, n)", "f(a, (a + b), len(a))", map[string]string{"x": "a", "y": "b", "n": "len(a)"}},
		{"f(x, x)", "f(a, b)", nil},
		{"f(x + y)", "f(a + b + c)", map[string]string{"x": "a + b", "y": "c"}},
		{"all.f(x[n:])", "f(a[(i + 1):])", map[string]string{"x": "a", "n": "i + 1"}},
		{"f(x)", "g(a)", nil},
		{"f(x[:1])", "f(a[b:1])", nil},
		{"f(g(x))", "f(a + b)", nil},
		{"f(x) == y", "(f(g(a)) == 0)", map[string]string{"x": "g(a)", "y": "0"}},
	} {
		at := map[string]string{}
		if ok := matches(c.pattern, c.text, params, at); ok != (c.want != nil) || ok && !maps.Equal(at, c.want) {
			t.Errorf("%s and %s: %v %v, not %v", c.pattern, c.text, ok, at, c.want)
		}
	}
}
