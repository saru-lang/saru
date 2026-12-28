package advice

import (
	"testing"

	"github.com/saru-lang/saru/pkg/core"
)

// The laws of an interface are looked at only for what may change a value of one that has such
// a law, which the text tells before anything is proved.
func TestWhoIsTriedWithLaws(t *testing.T) {
	const meter = "pub interface Meter:\n    law ranOn(self, was: Self, now: Self, m: int, n: int):\n        ensure now.hasRun(was, m) and self.hasRun(now, n)\n            implies self.hasRun(was, m + n)\n\npub interface Named:\n    law isShort(self):\n        ensure self.length() <= 9\n"
	for name, c := range map[string]struct {
		head string
		code string
		want bool
	}{
		"it changes one":                {"impl lap[M: Meter](mut meter: M):", "unproved", true},
		"nobody has looked":             {"impl lap[M: Meter](mut meter: M):", "unread", true},
		"of another module":             {"impl lap[M: far.Meter](mut meter: M):", "unproved", true},
		"beside another one":            {"impl lap[M: Named + Meter](mut meter: M):", "unproved", true},
		"it only reads one":             {"impl lap[M: Meter](meter: M):", "unproved", false},
		"one without such a law":        {"impl lap[M: Named](mut meter: M):", "unproved", false},
		"one that nobody knows":         {"impl lap[M: Other](mut meter: M):", "unproved", false},
		"no interface":                  {"impl lap(mut meter: int):", "unproved", false},
		"what no proof has to do with":  {"impl lap[M: Meter](mut meter: M):", "type", false},
		"what it is given is any order": {"impl lap[M: Ordered](mut meter: M):", "unproved", false},
	} {
		files := map[string]string{"spec.sa": meter, "a.sa": "use sub::far\n\n" + c.head + "\n    pass\n"}
		a := &adviser{files: files, check: Checker{Source: func(file string) string {
			return map[string]string{"sub/far/spec.sa": meter}[file]
		}}}
		d := &core.Diagnostic{Code: c.code, Pos: core.Pos{File: "a.sa", Line: 4}}
		if got := a.lawful(a.placed([]*core.Diagnostic{d}, nil)[0]); got != c.want {
			t.Errorf("%s: %v", name, got)
		}
	}
}
