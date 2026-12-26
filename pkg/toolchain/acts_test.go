package toolchain

import (
	"slices"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/std"
)

const asks = `use std.net
use std.outside

fn ask(place: Bytes, data: Bytes) -> bool:
    ensure outside.dials(acts) == 1
    ensure not result or acts == [outside.Dialed(outside.plain(place)), outside.Sent(outside.plain(place), data)]
`

// What a function says that it does outside of the program is what its code
// does, in this order and no more.
func TestActs(t *testing.T) {
	const good = `use std.net

impl ask(place: Bytes, data: Bytes) -> bool:
    match net.dial(place):
        case Ok(c):
            return c.write(data) is Ok
        case Err(_):
            return false
`
	quiet := "use std.outside\n\nfn ask(place: Bytes) -> int:\n    ensure acts == []\n"
	many := "use std.outside\n\nfn ask(place: Bytes, n: int) -> int:\n    require 0 <= n\n    ensure outside.dials(acts) <= n\n"
	for _, c := range []struct{ name, spec, code, refused string }{
		{"as it says", asks, good, ""},
		{"it sends twice", asks, strings.Replace(good, "            return", "            first = c.write(data)\n            return", 1), "unproved"},
		{"it sends something else", asks, strings.Replace(good, "write(data)", "write(place)", 1), "unproved"},
		{"it connects twice", asks, strings.Replace(good, "    match", "    other = net.dial(place)\n    match", 1), "unproved"},
		{"it does nothing", asks, "impl ask(place: Bytes, data: Bytes) -> bool:\n    return false\n", "unproved"},
		{"it does nothing, as it says", quiet, "impl ask(place: Bytes) -> int:\n    return len(place)\n", ""},
		{"it does something in a part of an expression", quiet,
			"use std.net\n\nimpl ask(place: Bytes) -> int:\n    return 1 if len(place) > 3 and tried(place) == 1 else 0\n\nfn tried(place: Bytes) -> int:\n    return 1 if net.dial(place) is Ok else 0\n", "unproved"},
		{"it does something in a loop", quiet,
			"use std.net\n\nimpl ask(place: Bytes) -> int:\n    for i in range(len(place)):\n        c = net.dial(place)\n    return 1\n", "unproved"},
		{"a loop with an invariant", many,
			"use std.net\nuse std.outside\n\nimpl ask(place: Bytes, n: int) -> int:\n    for i in range(n):\n        invariant outside.dials(acts) <= i\n        c = net.dial(place)\n    return 1\n", ""},
		{"a loop that does too much", many,
			"use std.net\nuse std.outside\n\nimpl ask(place: Bytes, n: int) -> int:\n    for i in range(n):\n        invariant outside.dials(acts) <= i\n        c = net.dial(place)\n        d = net.dial(place)\n    return 1\n", "unproved"},
		{"a function that does not say what it does", quiet,
			"use std.net\n\nimpl ask(place: Bytes) -> int:\n    return tried(place)\n\nfn tried(place: Bytes) -> int:\n    return 1 if net.dial(place) is Ok else 0\n", "unproved"},
		{"a coroutine", quiet,
			"use std.net\n\nimpl ask(place: Bytes) -> int:\n    t = spawn tried(place)\n    return t.wait()\n\nfn tried(place: Bytes) -> int:\n    return 1 if net.dial(place) is Ok else 0\n", "unproved"},
		{"a coroutine that says so", "use std.outside\n\nfn ask(place: Bytes) -> int:\n    ensure acts == [outside.Began]\n",
			"use std.net\n\nimpl ask(place: Bytes) -> int:\n    t = spawn tried(place)\n    return t.wait()\n\nfn tried(place: Bytes) -> int:\n    return 1 if net.dial(place) is Ok else 0\n", ""},
		{"many calls at once", quiet,
			"use std.net\n\nimpl ask(place: Bytes) -> int:\n    made = [parallel tried(i) for i in range(3)]\n    return len(made)\n\nfn tried(i: int) -> int:\n    return 1 if net.dial(\"a:1\") is Ok else 0\n", "parallel"},
		{"an interface that does not tell", quiet,
			"use std.net\n\ninterface Asker:\n    fn go(self) -> int:\n        ensure 0 <= result\n\ntype Dialer(n: int)\n\nstruct Dialer implements Asker:\n    n: int\n\n    impl go(self) -> int:\n        return 1 if net.dial(\"a:1\") is Ok else 0\n\nfn led[A: Asker](a: A) -> int:\n    ensure 0 <= result\n    return a.go()\n\nimpl ask(place: Bytes) -> int:\n    return led(Dialer(1))\n", "unproved"},
		{"a value of any type", quiet,
			"use std.net\n\ninterface Asker:\n    fn go(self) -> int:\n        ensure 0 <= result\n\ntype Dialer(n: int)\n\nstruct Dialer implements Asker:\n    n: int\n\n    impl go(self) -> int:\n        return 1 if net.dial(\"a:1\") is Ok else 0\n\nimpl ask(place: Bytes) -> int:\n    a: Asker = Dialer(1)\n    return a.go()\n", "unproved"},
		{"a program that adds an act", asks, strings.Replace(good, "            return false", "            proof:\n                acts += [outside.Began]\n            return false", 1), "extern"},
		{"a program that sets the acts", quiet, "use std.net\nuse std.outside\n\nimpl ask(place: Bytes) -> int:\n    c = net.dial(place)\n    proof:\n        acts = [outside.Began]\n    return 1\n", "acts"},
		{"a parameter that hides them", "use std.net\n\nfn ask(acts: Bytes) -> int:\n    ensure acts == \"\" or acts != \"\"\n", "impl ask(acts: Bytes) -> int:\n    return 1 if net.dial(acts) is Ok else 0\n", "acts"},
		{"a parameter of proofs that hides them", quiet, "use std.net\n\nimpl ask(place: Bytes) -> int:\n    return hidden(place, 0)\n\nfn hidden(place: Bytes, proof acts: int) -> int:\n    ensure result >= 0\n    return 1 if net.dial(place) is Ok else 0\n", "acts"},
		{"a value that acts when it is given up", "use std.database.sql\nuse std.database.sql.driver\nuse std.outside\n\nfn ask[C: driver.Conn](s: sql.Session[C]) -> int:\n    require s.open\n    ensure acts == []\n", "use std.database.sql\nuse std.database.sql.driver\n\nimpl ask[C: driver.Conn](s: sql.Session[C]) -> int:\n    return 0\n", "acts"},
		{"a require", "use std.outside\n\nfn ask() -> int:\n    require acts == []\n    ensure result == 1\n", "impl ask() -> int:\n    return 1\n", "unknown-name"},
		{"no use line", "fn ask() -> int:\n    ensure acts == []\n", "impl ask() -> int:\n    return 1\n", "unknown-name"},
		{"code that reads them", quiet, "use std.outside\n\nimpl ask(place: Bytes) -> int:\n    return len(acts)\n", "ghost"},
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

// Every way from a promised function of the standard library to a call of the
// system for connections or files goes through one that adds to acts.
func TestStdTellsOfWhatItDoes(t *testing.T) {
	connections := []string{"connect", "beginConnect", "listen", "accept", "serveAt", "dialAt", "next", "receive", "send", "receiveFrom", "sendTo", "endSending", "stop", "resolve"}
	files := []string{"open", "openTo", "read", "readAt", "readAll", "write", "writeAt", "put", "seek", "length", "truncate", "sync", "order", "lock", "rename", "remove", "makeDirectory", "removeDirectory", "link", "symlink", "readLink", "permit", "permitAt", "setTimes", "entries", "mode", "about", "aboutOpen", "enter"}
	// std/outside/spec.sa says that acts leave these out: what is given to the log,
	// other programs and signals, the rules of time zones, what the network reads of
	// the system, such as the keys that it trusts, and what a program shows at its end.
	apart := []string{"std/log", "std/log/slog", "std/os/exec", "std/os/signal", "std/time", "std/net", "std/internal/entry"}
	for _, m := range std.Modules() {
		if m == "std.syscall" || strings.HasPrefix(m, "std.internal.coroutines") {
			continue
		}
		t.Run(m, func(t *testing.T) {
			t.Parallel()
			p, err := library(m)
			if err != nil {
				t.Fatal(err)
			}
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
					if name, ok := strings.CutPrefix(n, "syscall."); ok {
						in := f.Module
						if in == "" {
							in = strings.ReplaceAll(m, ".", "/")
						}
						if slices.Contains(connections, name) || slices.Contains(files, name) && !slices.Contains(apart, in) {
							return f.Name + " calls " + n
						}
					} else if g := prog.Fn(n); g != nil && !strings.HasPrefix(n, "~") {
						if at := silent(g); at != "" {
							return at
						}
					}
				}
				return ""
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

// records says that some statement adds to acts.
func records(b []*core.Stmt) bool {
	return slices.ContainsFunc(b, func(s *core.Stmt) bool {
		return s.Kind == core.Assign && s.Ghost && s.Place.Name == core.ActsName || records(s.Then) || records(s.Else) ||
			slices.ContainsFunc(s.Arms, func(a *core.Arm) bool { return records(a.Body) })
	})
}
