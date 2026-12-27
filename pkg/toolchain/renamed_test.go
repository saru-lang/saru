package toolchain

import (
	"slices"
	"strings"
	"testing"

	"github.com/saru-lang/saru/std"
)

// Whoever writes a name that the standard library had before is told the one that it has
// now, whatever kind of thing it is, in promises and in code.
func TestOldNamesOfTheLibrary(t *testing.T) {
	t.Parallel()
	const spec = "fn f(n: int) -> int:\n    ensure true\n"
	for _, c := range []struct{ name, spec, code, want string }{
		{"a function", spec, "use std::encoding::csv\nimpl f(n: int) -> int:\n    return 1 if csv.read(\"a\", ',') is Ok else 0\n", "it is called parse now"},
		{"a function in a promise", "use std::encoding::pem\nfn f(n: int) -> int:\n    ensure len(pem.read(\"a\", \"b\")) >= 0\n", "impl f(n: int) -> int:\n    return n\n", "it is called decode now"},
		{"a function that is a method", spec, "use std::time\nimpl f(n: int) -> int:\n    return 1 if time.isTime(time.epoch) else 0\n", "it is a method of Time now: write x.isValid(...) for isTime(x, ...)"},
		{"a method", spec, "use std::math::big\nimpl f(n: int) -> int:\n    return big.Int.of(1).bits()\n", "it is called from now"},
		{"a method of a value", spec, "use std::math::big\nimpl f(n: int) -> int:\n    return big.Int.from(1).bits()\n", "it is called bitLength now"},
		{"the get of a Map, which means something else now", spec, "impl f(n: int) -> int:\n    m = {1: 2}\n    return m.get(n, 0)\n", "write getOr(key, missing) for get(key, missing)"},
		{"the get of a Map in a promise", "fn f(m: Map[int, int]) -> int:\n    ensure result == m.get(1, 0)\n", "impl f(m: Map[int, int]) -> int:\n    return 0\n", "write getOr(key, missing) for get(key, missing)"},
		{"the get of a sorted Map", spec, "use std::collections::sorted\nimpl f(n: int) -> int:\n    return sorted.Map[int, int].new().get(n, 0)\n", "write getOr(key, missing) for get(key, missing)"},
		{"a method of a Map", spec, "impl f(n: int) -> int:\n    m = {1: 2}\n    return 1 if m.find(n) is Some else 0\n", "it is called index now"},
		{"a method that gave a new list", spec, "impl f(n: int) -> int:\n    xs = [n, 1]\n    ys = xs.replaceRange(0, 1, [2])\n    return len(ys)\n", "x.clone().replaceRange(...) gives a changed copy"},
		{"a method that gave a new list, on one that may change", spec, "impl f(n: int) -> int:\n    mut xs = [n, 1]\n    ys = xs.removeRepeatsBy(fn(x) = x)\n    return len(ys)\n", "x.clone().removeRepeatsBy(...) gives a changed copy"},
		{"a field", spec, "use std::image::color\nimpl f(n: int) -> int:\n    return color.rgb(1, 2, 3).a\n", "it is called opacity now"},
		{"a method of a type with another name", spec, "use std::net\nimpl f(n: int) -> int:\n    match net.connect(\"localhost:1\"):\n        case Ok(c): return c.localAddr().port\n        case Err(_): return 0\n", "it is called localAddress now"},
		{"a field whose name a method has now", spec, "use std::net::http\nfn g(r: http.Request) -> bool:\n    return r.path == \"/\"\nimpl f(n: int) -> int:\n    return n\n", "it is called target now"},
		{"a member of a module with another name", spec, "use std::net::header\nimpl f(n: int) -> int:\n    return len(header.write([]))\n", "it is called encode now"},
		{"a constant", spec, "use std::archive::tar\nimpl f(n: int) -> int:\n    return tar.limit % 7\n", "it is called largest now"},
		{"a type", spec, "use std::os\nimpl f(n: int) -> int:\n    return len(os.Folder(\"a\").path)\n", "it is fs.Directory of std::fs now"},
		{"a constructor", spec, "use std::errors\nimpl f(n: int) -> int:\n    p: errors.Problem = errors.Cut\n    return 1 if p is Closed else 0\n", "it is called Truncated now"},
		{"a pattern", spec, "use std::errors\nfn g(p: errors.Problem) -> int:\n    match p:\n        case Garbled: return 1\n        case _: return 2\nimpl f(n: int) -> int:\n    return g(errors.Closed)\n", "it is called Malformed now"},
		{"what an interface asks for", "use std::io\ntype Zeros(left: int) implements io.Reader:\n    fn gave(self, was: Zeros, did: List[effects.Effect], got: bytes) -> bool:\n        return true\n    fn isOver(self, did: List[effects.Effect]) -> bool:\n        return true\n", "use std::errors\nimpl Zeros:\n    impl read(mut self, mut into: bytes, most: int) -> Result[int, errors.Problem]:\n        return Ok(0)\n", "needs fn hasGiven; it was called gave before"},
		{"what a call did outside", "use std::outside\nfn f(n: int) -> int:\n    ensure outside.connects(effects) == 0\n", "impl f(n: int) -> int:\n    return n\n", "outside.connects(x, ...) is x.connects(...) now"},
		{"the word for it", "fn f(n: int) -> int:\n    ensure acts == []\n", "impl f(n: int) -> int:\n    return n\n", "it is effects now"},
		{"bytes that one byte splits", spec, "impl f(n: int) -> int:\n    b: bytes = \"a,b\"\n    return len(b.split(','))\n", "write b.split(\",\") for b.split(',')"},
		{"bytes that a byte of the program splits", "fn f(b: bytes, c: int) -> int:\n    require 0 <= c < 256\n    ensure result == len(b.split(c))\n", "impl f(b: bytes, c: int) -> int:\n    return 1\n", "write b.split([c]) for b.split(c)"},
		{"a function that a type of the language has now", spec, "use std::text::format\nimpl f(n: int) -> int:\n    return format.padLeft(\"a\", 3, ' ').countBytes()\n", "it is a method of string now: write x.padStart(...) for padLeft(x, ...)"},
		{"a module", spec, "use std::math::cmplx\nimpl f(n: int) -> int:\n    return n\n", "it is std::math::complex now"},
		{"a module that is gone", spec, "use std::net::http::cgi\nimpl f(n: int) -> int:\n    return n\n", "it is gone, and std::net::http::fcgi has some of its names"},
		{"another way to write it", spec, "use std::time\nimpl f(n: int) -> int:\n    return 1 if time.parseRfc3339(\"a\") is None else 0\n", "write parse(s, time.rfc3339)"},
	} {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			r := check(t, map[string]string{"spec.sa": c.spec, "a.sa": c.code})
			if len(r.Diagnostics) == 0 || !strings.Contains(r.Diagnostics[0].Message, c.want) {
				t.Errorf("want %q, got %v", c.want, r.Diagnostics)
			}
		})
	}
}

// Each name of the list is told, so none stands there in a form that nobody can read. A
// name that stayed says something only where its module went, as it needs no use line now.
func TestRenamesAreRead(t *testing.T) {
	t.Parallel()
	for _, r := range std.Renames() {
		if r.Release == "" || r.Old == r.New && !slices.Contains(std.AtHome(), r.Module) || r.Module != "" && !std.Public(r.Module) {
			t.Errorf("renamed.txt has a line that says nothing: %+v", r)
		}
	}
	if len(std.Renames()) < 600 {
		t.Errorf("renamed.txt has only %d names", len(std.Renames()))
	}
}
