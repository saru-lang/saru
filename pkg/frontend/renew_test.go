package frontend

import (
	"strings"
	"testing"
)

func TestRenewed(t *testing.T) {
	t.Parallel()
	for name, c := range map[string][2]string{
		"use lines": {
			"use std.errors  # not std.maps\nuse std . html.template as pages\nuse toml\n",
			"use std::errors  # not std.maps\nuse std::template::pages\nuse toml\n",
		},
		"types": {
			"fn f(xs: List[Bytes],  x: float) -> view Bytes:\n    return g(float.trunc(x), float(3), Map[Bytes, float].new())\n",
			"fn f(xs: List[bytes],  x: f64) -> view bytes:\n    return g(f64.trunc(x), f64(3), Map[bytes, f64].new())\n",
		},
		"values in a text": {
			`x = f"float {{Bytes}} \{ {g(f"{float.trunc(y)}", "Bytes")} {'"'}{z}"` + "\n",
			`x = f"float {{Bytes}} \{ {g(f"{f64.trunc(y)}", "Bytes")} {'"'}{z}"` + "\n",
		},
		"tables": {
			"use std::map\nuse std.container.set\nfn f(a: map.Map[int, set.Set[int]]) -> bytes:\n    return f\"{len(map.Map[int, int].new())} map.Map\"\n",
			"fn f(a: Map[int, Set[int]]) -> bytes:\n    return f\"{len(Map[int, int].new())} map.Map\"\n",
		},
		"tables by other names": {
			"use std::map as tables\nuse std::container::set as sets\nuse my::set\nx = tables.Map[int, sets.Set[int]].new() + set.Set.new() + tables.found\n",
			"use my::set\nx = Map[int, Set[int]].new() + set.Set.new() + Map.found\n",
		},
		"what only looks like it": {
			"# a float\nx = \"Bytes\" + s.floatOf + errors.trim(floats) + a.map.Map + map.Mapped\nused.a.b\n",
			"# a float\nx = \"Bytes\" + s.floatOf + errors.trim(floats) + a.map.Map + map.Mapped\nused.a.b\n",
		},
		"methods of lists": {
			"use std::log\nuse std::slices  # for lists\n\nimpl f(mut xs: List[int]):\n    slices.sort(mut xs)\n    ys = slices.map[int, int](a + b, fn(x) = slices.max([x, 1]))\n    if slices.contains(f(xs, 1), y) and slices.count(-x, 2) == slices.min(\n        xs):\n        slices.sortHas(xs, y)\n    z = f\"{slices.index(xs.ys, ',')}\"\n",
			"use std::log\n\nimpl f(mut xs: List[int]):\n    xs.sort()\n    ys = (a + b).map[int, int](fn(x) = [x, 1].max())\n    if (y in f(xs, 1)) and (-x).count(2) == xs.min():\n        List.sortHas(xs, y)\n    z = f\"{xs.ys.index(',')}\"\n",
		},
		"methods of bytes": {
			"use std::strings\n\nimpl f(s: bytes) -> bytes:\n    if strings.hasPrefix(s, \"a\") or strings.isSpace(s[0]):\n        return strings.trimSpace(self.bytes)\n    strings.indexAt(s, \"b\")\n    return strings.join(strings.split(s[1:], ','), \";\")\n",
			"\nimpl f(s: bytes) -> bytes:\n    if s.startsWith(\"a\") or bytes.isSpace(s[0]):\n        return self.bytes.trim()\n    bytes.findAt(s, \"b\")\n    return bytes.join(s[1:].split(','), \";\")\n",
		},
		"functions that a type of the language has now": {
			"use std.fmt\nx = fmt.padLeft(a + b, 3, ' ') + fmt.padRight(s, n, c) + fmt.show(a)\n",
			"use std::text::format\nx = (a + b).padStart(3, ' ') + s.padEnd(n, c) + format.show(a)\n",
		},
		"names of the language": {
			"use std::cmp\nuse std::ops\n\ntype A(n: int) implements cmp.Ordered, ops.Over\n\nfn f[T: cmp.Ordered](a: T, b: T) -> T:\n    return cmp.min(a, b)\n",
			"\ntype A(n: int) implements Ordered, Divide\n\nfn f[T: Ordered](a: T, b: T) -> T:\n    return min(a, b)\n",
		},
		"names of the language that the file has": {
			"use std::cmp\n\nfn min(a: int) -> int:\n    return cmp.min(a, 1)\n",
			"\nfn min(a: int) -> int:\n    return cmp.min(a, 1)\n",
		},
		"numbers and tables": {
			"use std::strconv\nuse std::map\n\nimpl f(s: bytes) -> string:\n    n = strconv.parseInt(s, 16)\n    if strconv.isNumber(s) and n == Err(strconv.TooLarge):\n        return strconv.formatInt(n + 1, 16) + strconv.quote(s)\n    map.putGives(m, 1, 2, 3, 0)\n    e = map.Entry(1, strconv.formatFloat(x))\n",
			"\nimpl f(s: bytes) -> string:\n    n = int.parse(s, 16)\n    if int.areDigits(s) and n == Err(int.TooLarge):\n        return (n + 1).format(16) + s.quote()\n    Map.putGives(m, 1, 2, 3, 0)\n    e = Map.Entry(1, x.text())\n",
		},
		"what a call did outside": {
			"use std::net\nuse std::outside\n\nfn ask(place: bytes) -> bool:\n    ensure outside.connects(acts) == 1 and outside.isOn(outside.plain(place), acts[1:])\n    ensure acts == [outside.Connected(outside.plain(place))] or t.acts == acts\n",
			"use std::net\n\nfn ask(place: bytes) -> bool:\n    ensure effects.connects() == 1 and effects[1:].isOn(effects.plain(place))\n    ensure effects == [effects.Connected(effects.plain(place))] or t.acts == effects\n",
		},
		"acts without the module": {
			"fn f():\n    ensure acts == []\n",
			"fn f():\n    ensure effects == []\n",
		},
		"a name of the program": {
			"impl f(n: int) -> int:\n    acts = n + 1\n    return acts\n",
			"impl f(n: int) -> int:\n    acts = n + 1\n    return acts\n",
		},
		"another module of that name": {
			"use my::slices\nx = slices.sort(xs) + a.slices.sort(xs)\n",
			"use my::slices\nx = slices.sort(xs) + a.slices.sort(xs)\n",
		},
		"the module by another name": {"use std::slices as l\nx = l.sort(xs)\n", "x = xs.sort()\n"},
		"modules that moved": {
			"use std::bufio\nuse std.math.rand  # by chance\nuse std::fmt\n\nfn f(r: rand.Rand, x: bufio.Reader[A]) -> string:\n    mut r = rand.Rand.unknown()\n    return fmt.sprintf(\"%s\", [f\"{fmt.show(a.fmt.x)} fmt.show\"])\n",
			"use std::io::buffered\nuse std::random::seeded  # by chance\nuse std::text::format\n\nfn f(r: seeded.Generator, x: buffered.Reader[A]) -> string:\n    mut r = seeded.Generator.random()\n    return format.fill(\"%s\", [f\"{format.show(a.fmt.x)} fmt.show\"])\n",
		},
		"a module that moved and has another name here": {
			"use std::regexp as re\nfn f(r: re.Regexp) -> string:\n    return re.quote(\"a\")\n",
			"use std::regex as re\nfn f(r: re.Pattern) -> string:\n    return re.escape(\"a\")\n",
		},
		"the new name of a module is taken": {
			"use std::flag\nfn main(cli: List[bytes]) -> int:\n    return flag.typed(usual, cli).size\n",
			"use std::cli as flag\nfn main(cli: List[bytes]) -> int:\n    return flag.parseAs(usual, cli).size\n",
		},
		"by another module": {
			"use my::regex\nuse std::container::tree\nuse std::html::template\nuse std::io::fs\nuse std::regexp\nx = regexp.quote(s) + template.read(p, tree.Tree(fs.File))\n",
			"use my::regex\nuse std::collections::sorted\nuse std::template::pages\nuse std::fs::tree as fs\nuse std::regex as regexp\nx = regexp.escape(s) + pages.parse(p, sorted.Map(fs.File))\n",
		},
		"a module that became two": {
			"use std::io::fs\nuse std::os  # both\n\nfn f(a: os.Folder, b: fs.Tree) -> string:\n    return f\"{os.read(os.variable(\"x\"))} {fs.below(a, b)}\"\n",
			"use std::fs::tree\nuse std::fs\nuse std::os  # both\n\nfn f(a: fs.Directory, b: tree.Files) -> string:\n    return f\"{fs.read(os.environmentVariable(\"x\"))} {tree.join(a, b)}\"\n",
		},
		"of which only one is left": {
			"use std::os  # files\nx = os.edit(\"a\")\n",
			"use std::fs  # files\nx = fs.openToEdit(\"a\")\n",
		},
		"by a name of its own": {
			"use std::os as system\nx = system.File(1)\n",
			"use std::fs as system\nx = system.File(1)\n",
		},
		"both by a name of its own": {
			"use std::os as system\nfs = system.File(1)\ny = system.input()\n",
			"use std::fs as fs2\nuse std::os as system\nfs = fs2.File(1)\ny = system.stdin()\n",
		},
		"a module of which the names that moved are not used": {
			"use std::os\nx = os.input()\n",
			"use std::os\nx = os.stdin()\n",
		},
		"a module that went into another one": {
			"use std::log\nuse std::log::slog\n\nx = slog.Logger.new(slog.Plain, slog.Info)\nlog.print(slog.text(a, b))\n",
			"use std::log\n\nx = log.Logger.new(log.Pairs, log.Info)\nlog.print(log.field(a, b))\n",
		},
		"without the other one": {
			"use std::log::slog\nx = slog.Form.line(slog.Plain)\n",
			"use std::log\nx = log.Form.line(log.Pairs)\n",
		},
		"a module that is gone, for names that another one has": {
			"use std::net::http::cgi\nx: cgi.Asked = cgi.asked(vs)\n",
			"use std::net::http::fcgi\nx: fcgi.RequestHead = fcgi.decodeRequest(vs)\n",
		},
		"a module that is gone with what it did": {
			"use std::net::http::cgi\nx = cgi.serve(h)\n",
			"use std::net::http::cgi\nx = cgi.serve(h)\n",
		},
		"a value with the name of a module that moved": {
			"use std::flag\nfn f(xs: List[flag.Flag]) -> int:\n    for flag in xs:\n        n += flag.Typed\n",
			"use std::cli as flag\nfn f(xs: List[flag.Flag]) -> int:\n    for flag in xs:\n        n += flag.Typed\n",
		},
		"take, which gives something another owner": {
			"interface I:\n    fn go(take self, g: fn(int) -> int)\nimpl f[T](mut xs: List[T],\n    take x: T) -> int:\n    y = match take x:\n        case _: 1\n    match take self.next(y):\n        case _: pass\n",
			"interface I:\n    fn go(move self, g: fn(int) -> int)\nimpl f[T](mut xs: List[T],\n    move x: T) -> int:\n    y = match move x:\n        case _: 1\n    match move self.next(y):\n        case _: pass\n",
		},
		"take as a name": {
			"fn take(take: int, xs: List[int]) -> int:\n    # take x: T\n    match take:\n        case _ if take in xs: return take(take, xs) + r.take(1)\n    match take(1, take) :\n        case _: return take\n",
			"fn take(take: int, xs: List[int]) -> int:\n    # take x: T\n    match take:\n        case _ if take in xs: return take(take, xs) + r.take(1)\n    match take(1, take) :\n        case _: return take\n",
		},
		"names of a module with the path of before": {
			"use std.net\nuse std.sound as noise\nfn f(at: net.Addr) -> net.Conn:\n    return f\"{noise.wave(net.dial(at))}\"\n",
			"use std::net\nuse std::sound as noise\nfn f(at: net.Address) -> net.Connection:\n    return f\"{noise.encodeWave(net.connect(at))}\"\n",
		},
		"names that mean something else now, in the form of before": {
			"use std.archive.tar\nx = tar.Link(tar.Symlink)\n",
			"use std::archive::tar\nx = tar.HardLink(tar.Link)\n",
		},
		"names that mean something else now, in the form of now": {
			"use std::archive::tar\nx = tar.Link(tar.Symlink)\n",
			"use std::archive::tar\nx = tar.Link(tar.Link)\n",
		},
		"a function that is a method of a type of its module": {
			"use std.errors\nx = errors.possible(p) and errors.possible(a + b)\ny = errors.given(1)\n",
			"use std::errors\nx = p.isPossible() and (a + b).isPossible()\ny = errors.toResult(1)\n",
		},
		"a value with the name of a module": {
			"use std.sound\nfn f(sound: bytes) -> bytes:\n    return sound.wave()\n",
			"use std::sound\nfn f(sound: bytes) -> bytes:\n    return sound.wave()\n",
		},
		"what an interface asks for": {
			"use std.net\nuse std.net.http\ntype Own(r: int) implements http.Handler:\n    fn right(self, r: http.Request, a: http.Response) -> bool:\n        return self.r == a.status and ok(r = f\"{r.method} {a}\")\n\n    fn serve(\n        self, r: http.Request, client: net.Addr\n    ) -> http.Response:\n        return answer(r)\n\n    fn other(self, r: int) -> int:\n        return r\n\nfn right(r: int) -> int:\n    return r\n",
			"use std::net\nuse std::net::http\ntype Own(r: int) implements http.Handler:\n    fn isRight(self, request: http.Request, response: http.Response) -> bool:\n        return self.r == response.status and ok(r = f\"{request.method} {response}\")\n\n    fn serve(\n        self, request: http.Request, client: net.Address\n    ) -> http.Response:\n        return answer(request)\n\n    fn other(self, r: int) -> int:\n        return r\n\nfn right(r: int) -> int:\n    return r\n",
		},
		"a parameter whose new name something else has": {
			"use std::net::http\nimpl Own implements http.Handler:\n    fn isRight(self, r: http.Request, response: http.Response) -> bool:\n        request = 1\n        return r == request\n",
			"use std::net::http\nimpl Own implements http.Handler:\n    fn isRight(self, r: http.Request, response: http.Response) -> bool:\n        request = 1\n        return r == request\n",
		},
		"new forms":                  {"use std::a\nx: f64 = y[1:]\n", "use std::a\nx: f64 = y[1:]\n"},
		"words that nobody can read": {"use std.a\nx = \"\n", "use std.a\nx = \"\n"},
		"nothing":                    {"", ""},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			if got := Renewed("a.sa", c[0]); got != c[1] {
				t.Errorf("got:\n%s\nwant:\n%s", got, c[1])
			}
			if got := Renewed("a.sa", c[1]); got != c[1] {
				t.Errorf("it changes again:\n%s", got)
			}
		})
	}
}

// The use lines of all files of a module count for each of them.
func TestRenewedBeside(t *testing.T) {
	t.Parallel()
	spec, code := "use std::os\nfn f(x: os.File) -> int:\n    return 1\n", "x = os.variable(os.read(y))\n"
	if got := Renewed("spec.sa", spec, code); got != "use std::fs\nuse std::os\nfn f(x: fs.File) -> int:\n    return 1\n" {
		t.Errorf("got:\n%s", got)
	}
	if got := Renewed("code.sa", code, spec); got != "x = os.environmentVariable(fs.read(y))\n" {
		t.Errorf("got:\n%s", got)
	}
}

// What an older version took is refused with a message that says what to write.
// [spec: formatting/writes-old-forms-anew]
func TestOldFormsAreRefused(t *testing.T) {
	t.Parallel()
	for src, want := range map[string]string{
		"interface I:\n    fn f(take self) -> int\n":                        `found "self"; take is move now`,
		"fn f(n: int, take xs: List[int]) -> int:\n    return n\n":          `found "xs"; take is move now`,
		"fn f(x: A) -> int:\n    match take x:\n        case _: return 1\n": `found "x"; take is move now`,
		"fn f(x: A) -> int:\n    return match take x:\n        case _: 1\n": `found "x"; take is move now`,
		"fn move(x: int) -> int:\n    return x\n":                           `found "move"; move stands before a parameter`,
		"use std.errors\n":                                            "write use std::errors; saru fmt",
		"use std.html.template as pages\n":                            "write use std::template::pages as pages; saru fmt",
		"use std::net.http\n":                                         "write use std::net::http; saru fmt",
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
