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

// Lists that follow each other in one take fewer words together.
func TestListsThatFollowEachOther(t *testing.T) {
	for text, want := range map[string]string{
		"did + effects[len(did):len(done)]":                         "done",
		"did + effects[len(did):]":                                  "effects",
		"effects[len(did):len(done)] + effects[len(done):]":         "effects[len(did):]",
		"did + effects[len(did):len(done)] + effects[len(done):]":   "effects",
		"a + effects[len(did):]":                                    "a + effects[len(did):]",
		"{out 1} + x[len({out 1}):len({out 0})] + x[len({out 0}):]": "x",
		"a + b": "a + b",
	} {
		if got := whole(text); got != want {
			t.Errorf("%s: %s and not %s", text, got, want)
		}
	}
}

func TestExpressionsFilledIn(t *testing.T) {
	at := map[string]string{"x": "b + c", "y": "n - 1"}
	for text, want := range map[string]string{"x": "b + c", "a + x": "a + b + c", "a + y": "a + (n - 1)", "x * 2": "(b + c) * 2", "f(x.y)": "f((b + c).y)", "x[1:]": "(b + c)[1:]"} {
		if got := filled(text, at); got != want {
			t.Errorf("%s: %s and not %s", text, got, want)
		}
	}
}
