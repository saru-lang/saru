package toolchain

import (
	"slices"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/std"
)

const asks = `use std::net

fn ask(place: bytes, data: bytes) -> bool:
    ensure effects.connectCount() == 1
    ensure result implies effects == [effects.ConnectStarted(effects.plain(place)), effects.Sent(effects.plain(place), data), effects.ConnectionClosed(place)]
`

// What a function says that it does outside of the program is what its code
// does, in this order and no more.
func TestEffects(t *testing.T) {
	t.Parallel()
	const good = `use std::net

impl ask(place: bytes, data: bytes) -> bool:
    match net.connect(place):
        case Ok(c):
            return c.write(data) is Ok
        case Err(_):
            return false
`
	quiet := "fn ask(place: bytes) -> int:\n    ensure effects == []\n"
	many := "fn ask(place: bytes, n: int) -> int:\n    require 0 <= n\n    ensure effects.connectCount() <= n\n"
	for _, c := range []struct{ name, spec, code, refused string }{
		{"as it says", asks, good, ""},
		{"it sends twice", asks, strings.Replace(good, "            return", "            _ = c.write(data)\n            return", 1), "unproved"},
		{"it sends something else", asks, strings.Replace(good, "write(data)", "write(place)", 1), "unproved"},
		{"it connects twice", asks, strings.Replace(good, "    match", "    _ = net.connect(place)\n    match", 1), "unproved"},
		{"it does nothing", asks, "impl ask(place: bytes, data: bytes) -> bool:\n    return false\n", "unproved"},
		{"it does nothing, as it says", quiet, "impl ask(place: bytes) -> int:\n    return len(place)\n", ""},
		{"it does something in a part of an expression", quiet,
			"use std::net\n\nimpl ask(place: bytes) -> int:\n    return 1 if len(place) > 3 and tried(place) == 1 else 0\n\nfn tried(place: bytes) -> int:\n    return 1 if net.connect(place) is Ok else 0\n", "unproved"},
		{"it does something in a loop", quiet,
			"use std::net\n\nimpl ask(place: bytes) -> int:\n    for _ in range(len(place)):\n        _ = net.connect(place)\n    return 1\n", "unproved"},
		{"a loop with an invariant", many,
			"use std::net\n\nimpl ask(place: bytes, n: int) -> int:\n    for i in range(n):\n        invariant effects.connectCount() <= i\n        _ = net.connect(place)\n    return 1\n", ""},
		{"a loop that does too much", many,
			"use std::net\n\nimpl ask(place: bytes, n: int) -> int:\n    for i in range(n):\n        invariant effects.connectCount() <= i\n        _ = net.connect(place)\n        _ = net.connect(place)\n    return 1\n", "unproved"},
		{"a function that does not say what it does", quiet,
			"use std::net\n\nimpl ask(place: bytes) -> int:\n    return tried(place)\n\nfn tried(place: bytes) -> int:\n    return 1 if net.connect(place) is Ok else 0\n", "unproved"},
		{"a coroutine", quiet,
			"use std::net\n\nimpl ask(place: bytes) -> int:\n    t = spawn tried(place)\n    return t.wait()\n\nfn tried(place: bytes) -> int:\n    return 1 if net.connect(place) is Ok else 0\n", "unproved"},
		{"a coroutine that says so", "fn ask(place: bytes) -> int:\n    ensure effects == [effects.CoroutineStarted]\n",
			"use std::net\n\nimpl ask(place: bytes) -> int:\n    t = spawn tried(place)\n    return t.wait()\n\nfn tried(place: bytes) -> int:\n    return 1 if net.connect(place) is Ok else 0\n", ""},
		{"an interface that does not tell", quiet,
			"use std::net\n\ninterface Asker:\n    fn go(self) -> int:\n        ensure 0 <= result\n\ntype Dialer(n: int) implements Asker\n\nimpl Dialer:\n    n: int\n\n    impl go(self) -> int:\n        return 1 if net.connect(\"a:1\") is Ok else 0\n\nfn led[A: Asker](a: A) -> int:\n    ensure 0 <= result\n    return a.go()\n\nimpl ask(place: bytes) -> int:\n    return led(Dialer(1))\n", "unproved"},
		{"a value of any type", quiet,
			"use std::net\n\ninterface Asker:\n    fn go(self) -> int:\n        ensure 0 <= result\n\ntype Dialer(n: int) implements Asker\n\nimpl Dialer:\n    n: int\n\n    impl go(self) -> int:\n        return 1 if net.connect(\"a:1\") is Ok else 0\n\nimpl ask(place: bytes) -> int:\n    a: Asker = Dialer(1)\n    return a.go()\n", "unproved"},
		{"a program that adds an effect", asks, strings.Replace(good, "            return false", "            proof:\n                effects += [effects.CoroutineStarted]\n            return false", 1), "extern"},
		{"a program that sets the effects", quiet, "use std::net\n\nimpl ask(place: bytes) -> int:\n    _ = net.connect(place)\n    proof:\n        effects = [effects.CoroutineStarted]\n    return 1\n", "effects"},
		{"a parameter that hides them", "use std::net\n\nfn ask(effects: bytes) -> int:\n    ensure effects == \"\" or effects != \"\"\n", "impl ask(effects: bytes) -> int:\n    return 1 if net.connect(effects) is Ok else 0\n", "effects"},
		{"a parameter of proofs that hides them", quiet, "use std::net\n\nimpl ask(place: bytes) -> int:\n    return hidden(place, 0)\n\nfn hidden(place: bytes, ghost effects: int) -> int:\n    ensure result >= 0\n    return 1 if net.connect(place) is Ok else 0\n", "effects"},
		{"a value that acts when it is given up, and is only lent", "use std::sql\nuse std::sql::driver\n\nfn ask[C: driver.Connection](s: sql.Session[C]) -> int:\n    require s.open\n    ensure effects == []\n", "use std::sql\nuse std::sql::driver\n\nimpl ask[C: driver.Connection](s: sql.Session[C]) -> int:\n    return 0\n", ""},
		{"a require", "fn ask() -> int:\n    require effects == []\n    ensure result == 1\n", "impl ask() -> int:\n    return 1\n", "unknown-name"},
		{"nothing outside, in a program without the network", "fn ask() -> int:\n    ensure effects == []\n", "impl ask() -> int:\n    return 1\n", ""},
		{"a list of something else", "fn ask(xs: List[int]) -> int:\n    ensure result == xs.connectCount()\n", "impl ask(xs: List[int]) -> int:\n    return 0\n", "unknown-name"},
		{"a law as a method", "fn ask() -> int:\n    ensure effects.connectCountOfOne()\n", "impl ask() -> int:\n    return 0\n", "unknown-name"},
		{"a method as a function", "fn ask() -> int:\n    ensure effects.connectCount(effects) == 0\n", "impl ask() -> int:\n    return 0\n", "type"},
		{"a module of this name", "use std::log as effects\n\nfn ask() -> int:\n    ensure effects == []\n", "impl ask() -> int:\n    return 0\n", "effects"},
		{"a value ahead of what the module has", "fn isQuiet(effects: List[effects.Effect]) -> bool:\n    return effects == [effects.CoroutineStarted]\n", "", "effects"},
		{"another name in its place", "fn isQuiet(did: List[effects.Effect]) -> bool:\n    return did == [effects.CoroutineStarted] and did.connectCount() == 0\n", "", ""},
		{"code that reads them", quiet, "impl ask(place: bytes) -> int:\n    return len(effects)\n", "ghost"},
	} {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			r := check(t, map[string]string{"spec.sa": c.spec, "a.sa": c.code})
			got := ""
			if len(r.Diagnostics) > 0 {
				got = r.Diagnostics[0].Code
			}
			if got != c.refused {
				t.Errorf("refused for %q, not %q: %v", got, c.refused, r.Diagnostics)
			}
		})
	}
}

// Nobody but the library says that something was done outside, and nobody gives the list of it
// a method: what a promise says of effects would mean what a program likes.
func TestOnlyTheLibraryHasEffects(t *testing.T) {
	t.Parallel()
	const promise = "fn ask(place: bytes) -> int:\n    ensure effects == [effects.Unspecified(\"\")]\n"
	const sized = "interface Sized:\n    fn count(self) -> int\n"
	proof := func(step string) string {
		return "impl ask(place: bytes) -> int:\n    proof:\n        " + step + "\n    return 0\n"
	}
	method := func(of string) string {
		return "impl " + of + " implements Sized:\n    impl count(self) -> int:\n        return 1\n"
	}
	for name, c := range map[string]struct{ spec, code, says string }{
		"adding one":                {promise, proof("effects += [effects.Unspecified(\"\")]"), "only the standard library"},
		"another list in its place": {promise, proof("effects = [effects.Unspecified(\"\")]"), "nothing else can have this name"},
		"a value of its name":       {promise, proof("mut effects = [effects.Unspecified(\"\")]"), "nothing else can have this name"},
		"a method that changes it":  {promise, proof("effects.push(effects.Unspecified(\"\"))"), "has no method"},
		"the same in code":          {promise, "impl ask(place: bytes) -> int:\n    effects.push(effects.Unspecified(\"\"))\n    return 0\n", "effects exists only in proofs"},
		"a lemma that says so":      {promise, proof("did(place)") + "\nlemma did(place: bytes):\n    ensure effects == [effects.Unspecified(\"\")]\n    pass\n", "effects is not declared"},
		"a lemma that adds one":     {promise, proof("did(place)") + "\nlemma did(place: bytes):\n    ensure true\n    effects += [effects.Unspecified(\"\")]\n", "only the standard library"},
		"a call of the system":      {promise, "impl ask(place: bytes) -> int:\n    return did(place)\n\nextern fn did(place: bytes) -> int:\n    ensure effects == [effects.Unspecified(\"\")]\n    macos-arm64 = 1\n    linux-arm64 = 1\n    linux-x86-64 = 1\n", "only the standard library"},
		"the module by itself":      {promise, "use std::builtin::effects\n\nimpl ask(place: bytes) -> int:\n    return 0\n", "needs no use line"},
		"nothing done at all":       {promise, "impl ask(place: bytes) -> int:\n    return 0\n", "cannot prove"},
		"a method of the list":      {sized, method("List[effects.Effect]"), "only the standard library gives List methods"},
		"a method of every list":    {sized, method("List[T]"), "only the standard library gives List methods"},
		"a method of the word":      {sized, method("effects"), "write implements at the declaration of the type"},
		"a method of an effect":     {sized, method("effects.Effect"), "only the standard library gives effects methods"},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			r := check(t, map[string]string{"spec.sa": c.spec, "a.sa": c.code})
			if r.OK || len(r.Diagnostics) == 0 || !strings.Contains(r.Diagnostics[0].Message, c.says) {
				t.Errorf("want %q, got %v", c.says, r.Diagnostics)
			}
		})
	}
}

// Every way from a promised function of the standard library to a call of the system or of
// another library goes through one that adds to effects, so that a new call cannot be forgotten.
// docs/trust.md says why the exceptions are none.
func TestStdTellsOfWhatItDoes(t *testing.T) {
	t.Parallel()
	// These modules are the system itself, what the library asks it for its own sake, and what
	// runs a program before and beside its functions.
	apart := []string{"std::internal::syscall", "std::internal::own", "std::internal::coroutines", "std::internal::machine", "std::internal::entry"}
	// These give up values that call another library, which no line tells yet.
	untold := []string{"std::internal::objc", "std::window", "std::gpu", "std::sound"}
	// The directories that std::fs goes through by itself are opened and closed without a line.
	// A Socket that no Connection has yet belongs to an attempt, which ConnectionFailed ends, or
	// to a question to DNS. The Connection tells of the end of its own.
	quiet := []string{"Folder.drop", "Socket.drop"}
	// These ask nobody, and nothing follows an exit.
	computes := []string{"here", "ended", "place", "placeOfFile", "addressIn", "portIn", "entryKind", "userOne", "userTwo", "exit"}
	for _, m := range std.Modules() {
		if slices.Contains(apart, m) || slices.Contains(untold, m) {
			continue
		}
		t.Run(m, func(t *testing.T) {
			t.Parallel()
			p, err := library(m)
			if err != nil {
				t.Fatal(err)
			}
			p.Shown = true // of the other modules, only what this one needs is looked at
			prog, d := frontend.Load(p, std.Module)
			if d != nil {
				t.Fatal(d)
			}
			seen := map[string]bool{}
			var silent func(f *core.Fn) string
			silent = func(f *core.Fn) string {
				if seen[f.Name] || f.Proof || records(f.Body) {
					return ""
				}
				seen[f.Name] = true
				for _, n := range f.Calls {
					name, system := strings.CutPrefix(n, "syscall.")
					g := prog.Fn(n)
					switch {
					case system && !slices.Contains(computes, name), g != nil && g.On != nil:
						return f.Name + " calls " + n
					case !system && g != nil && g.Module == "" && !strings.HasPrefix(n, "~"): // others are tried by themselves
						if at := silent(g); at != "" {
							return at
						}
					}
				}
				return ""
			}
			for _, of := range prog.Types {
				if f := prog.Fn(of.Drop); f != nil && !strings.HasPrefix(f.Pos.File, "std/") && !slices.Contains(quiet, f.Name) {
					if at := silent(f); at != "" {
						t.Errorf("%s does not say what it does: %s", f.Name, at)
					}
				}
			}
			for _, f := range prog.Fns {
				if strings.HasPrefix(f.Pos.File, "std/") || f.Implements == nil &&
					!slices.ContainsFunc(f.Ensures, func(e *core.Expr) bool { return e.Pos.File == "spec.sa" }) {
					continue
				}
				if at := silent(f); at != "" {
					t.Errorf("%s does not say what it does: %s", f.Name, at)
				}
			}
		})
	}
}

// records says that some statement adds to effects.
func records(b []*core.Stmt) bool {
	return slices.ContainsFunc(b, func(s *core.Stmt) bool {
		return s.Kind == core.Assign && s.Ghost && s.Place.Name == core.EffectsName || records(s.Then) || records(s.Else) ||
			slices.ContainsFunc(s.Arms, func(a *core.Arm) bool { return records(a.Body) })
	})
}

// A module of a program can be called effects as well, if it gets another name where it is
// used. What it declares is apart from what the library has, whose methods it does not get.
func TestAnotherModuleCalledEffects(t *testing.T) {
	t.Parallel()
	const own = "pub type Effect = Connected(n: int) | Mine\n\npub fn sends(xs: List[Effect]) -> int:\n    return 7\n"
	const use = "use effects as other\n\n"
	const code = use + "impl ask(xs: List[other.Effect]) -> int:\n    return 7\n"
	for name, c := range map[string]struct{ promise, says string }{
		"both apart":            {"result == other.sends(xs) and effects == [] and effects.connectCount() == 0", ""},
		"a method of the other": {"result == xs.connectCount()", "has no method connectCount"},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			r := check(t, map[string]string{"effects/spec.sa": own, "spec.sa": use + "fn ask(xs: List[other.Effect]) -> int:\n    ensure " + c.promise + "\n", "a.sa": code})
			if c.says == "" && !r.OK || c.says != "" && (r.OK || len(r.Diagnostics) == 0 || !strings.Contains(r.Diagnostics[0].Message, c.says)) {
				t.Errorf("want %q, got %v", c.says, r.Diagnostics)
			}
		})
	}
}
