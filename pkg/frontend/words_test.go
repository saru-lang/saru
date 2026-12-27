package frontend

import (
	"strings"
	"testing"
)

// Words that other languages have, or that cannot stand in a place, are refused with what to
// write.
func TestRefusedWordsSayWhatToWrite(t *testing.T) {
	t.Parallel()
	for src, want := range map[string]string{
		"interface I:\n    fn f(take self) -> int\n":                        `found "self"; write move`,
		"fn f(n: int, take xs: List[int]) -> int:\n    return n\n":          `found "xs"; write move`,
		"fn f(x: A) -> int:\n    match take x:\n        case _: return 1\n": `found "x"; write move`,
		"fn f(x: A) -> int:\n    return match take x:\n        case _: 1\n": `found "x"; write move`,
		"fn move(x: int) -> int:\n    return x\n":                           `found "move"; move stands before a parameter`,
		"use std.errors\n":                                            "the path of a module is written with ::",
		"fn f(x: float) -> int:\n    return 1\n":                      `found "float"; write f64`,
		"fn f(x: Bytes) -> int:\n    return 1\n":                      `found "Bytes"; write bytes`,
		"fn f(x: int) -> f64:\n    return float(x)\n":                 `found "float"; write f64`,
		"fn f(x: f64) -> int:\n    return float.trunc(x)\n":           `found "float"; write f64`,
		"type A = Bytes\n":                                            `found "Bytes"; write bytes`,
		"fn float.f(x: int) -> int:\n    return 1\n":                  `found "float"; write f64`,
		"impl Bytes implements A:\n    pass\n":                        `found "Bytes"; write bytes`,
		"fn f(s: bytes) -> bytes:\n    return errors::trim(s)\n":      "write errors.trim; :: stands in use lines alone",
		"fn f(s: bytes) -> bytes:\n    return std::errors::trim(s)\n": "write errors.trim below a line use std::errors; ::",
		"fn f(s: std::net::url::URL) -> int:\n    return 1\n":         "write url.URL below a line use std::net::url; ::",
		"fn f(bytes: int) -> int:\n    return 1\n":                    `found "bytes"; it is a type, so nothing else can have this name`,
		"type P = Unread(errors.Problem)\n":                           "a field has a name ahead of its type, as in Unread(why: errors.Problem)",
		"type P(List[Map[int, bool]], n: int)\n":                      "as in P(value: List[Map[int, bool]])",
		"fn f(float: f64) -> f64:\n    return float\n":                "give a variable another name",
		"fn f(char: int) -> int:\n    return 1\n":                     `found "char"; it is a type, so nothing else can have this name`,
		"fn f(x: int) -> int:\n    return f32(x)\n":                   `found "f32"; this word is for a type that a later version has`,
	} {
		file := "spec.sa"
		if strings.HasPrefix(src, "impl") {
			file = "code.sa"
		}
		_, d := Sketch(file, src)
		if d == nil || d.Code != "syntax" || !strings.Contains(d.Message, want) {
			t.Errorf("%q gives %v, not %q", src, d, want)
		}
	}
	for _, src := range []string{
		"use std::template::pages as pages\nuse a\n",
		"fn f(x: f64, s: bytes) -> int:\n    return f64.trunc(x) + len(s[0:1])\n",
	} {
		if _, d := Sketch("spec.sa", src); d != nil {
			t.Errorf("%q gives %v", src, d)
		}
	}
}
