package toolchain

import (
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/prover"
	"github.com/saru-lang/saru/pkg/verify"
	"github.com/saru-lang/saru/std"
)

const taskHead = `
type Pair(a: int, b: int)
type Named(name: Bytes, n: int)
fn square(x: int) -> int:
    require 0 <= x <= 1000
    ensure result == x * x
    return x * x
fn total(xs: List[int]) -> int:
    ensure result == 0
    return 0
fn eat(take xs: List[int]) -> int:
    return len(xs)
fn nap():
    pass
`

// What tasks can do.
func TestRightTasksAreProved(t *testing.T) {
	for name, code := range map[string]string{
		"a task is its result": `
fn f(x: int) -> int:
    require 0 <= x <= 1000
    ensure result == 2 * x * x
    t = start square(x)
    y = square(x)
    assert t == y
    return t.wait() + y`,
		"a list of tasks is a list of results": `
fn f(n: int) -> List[int]:
    require 0 <= n <= 1000
    ensure len(result) == n and all(result[i] == (n - 1 - i) * (n - 1 - i) for i in range(n))
    mut ts: List[Task[int]] = []
    for i in range(n):
        invariant len(ts) == i and all(ts[k] == k * k for k in range(i))
        ts.push(start square(i))
    mut out: List[int] = []
    for i in range(n):
        invariant len(ts) == n - i and all(ts[k] == k * k for k in range(n - i))
        invariant len(out) == i and all(out[k] == (n - 1 - k) * (n - 1 - k) for k in range(i))
        r = ts.pop().wait()
        assert r == (n - 1 - i) * (n - 1 - i)
        out.push(r)
    return out`,
		"nothing to give": `
fn f():
    t = start nap()
    t.wait()
    mut ts: List[Task] = [start nap(), start nap()]
    ts.pop().wait()
    u = start nap()
    ts.push(u)`,
		"tasks without names": `
fn f(n: int, xs: List[int]) -> int:
    ensure result == n
    for i in range(n):
        start rest(xs, i)
        if i == 7:
            start nap()
    return n
fn rest(xs: List[int], i: int):
    start nap()`,
		"the last thing in a loop": `
fn f(xs: List[int]):
    for i in range(3):
        start look(xs)
fn look(xs: List[int]):
    pass`,
		"what is lent comes back": `
fn f() -> int:
    ensure result == 3
    mut xs = [1, 2]
    a = start total(xs)
    b = start total(xs)
    n = a.wait() + b.wait()
    xs.push(n)
    return len(xs)`,
		"it is waited for at the end of a scope": `
fn f(n: int) -> int:
    require 0 <= n < 100
    mut sum = 0
    for i in range(n):
        invariant 0 <= sum <= i
        mut xs = [i]
        t = start total(xs)
        if i == 7:
            break
        sum += len(xs)
        if i == 9:
            return sum
    mut ys = [1]
    if n > 3:
        t = start total(ys)
    ys.push(2)
    return sum`,
		"numbers and records without memory are copied": `
fn sumOf(p: Pair) -> int:
    ensure result == 0
    return 0
fn f(n: int) -> int:
    require 0 <= n < 100
    mut p = Pair(n, 1)
    mut k = n
    t = start sumOf(p)
    u = start square(k)
    p.a = 5
    k = 7
    return t.wait() + u.wait() + k + p.a`,
		"what it takes moves": `
fn f() -> int:
    xs = [1, 2, 3]
    t = start eat(xs)
    return t.wait()`,
		"a task goes to another function": `
fn both(take a: Task[int], take rest: List[Task[int]]) -> int:
    require a == 0 and len(rest) == 0
    ensure result == 0
    return a.wait()
fn f(xs: List[int]) -> int:
    ensure result == 0
    t = start total(xs)
    u = start both(t, [])
    return u.wait()`,
		"another task in its place": `
fn f(xs: List[int]) -> int:
    ensure result == 4
    mut t = start square(1)
    t = start square(2)
    was = t.replace(start square(3))
    return was.wait()`,
		"a list that is empty again": `
fn f() -> int:
    ensure result == 2
    mut xs = [1]
    mut ts = [start total(xs)]
    ts.clear()
    xs.push(1)
    return len(xs)`,
		"a thread of its own": `
fn f() -> int:
    ensure result == 9
    t = start alone square(3)
    return t.wait()`,
		"start, alone and guarded are names": `
fn start(alone: int) -> int:
    ensure result == alone
    return alone
fn f(start: int, guarded: int) -> int:
    ensure result == start + guarded
    require 0 <= start < 9 and 0 <= guarded < 9
    alone = start
    return alone + guarded`,
		"a guarded task": `
fn f() -> int:
    ensure result == 9 or result == 0
    t = start guarded square(3)
    match t.wait():
        case Ok(n):
            return n
        case Err(why):
            assert why is Exhausted
            return 0`,
		"guarded tasks in a list": `
fn f(n: int):
    mut ts: List[Task[Result[int, errors.Problem]]] = []
    for i in range(n):
        invariant all(t is Err or t.value == 9 for t in ts)
        ts.push(start guarded square(3))`,
		"a guarded task that gives nothing": `
fn quiet(n: int):
    pass
fn f():
    start guarded quiet(1)
    t = start guarded quiet(2)
    r = t.wait()
    assert r is Ok or r.why is Exhausted`,
		"a type named Task": `
type Task(n: int)
fn f(t: Task) -> int:
    ensure result == t.n
    return t.n`,
		"calls of itself": `
fn count(n: int) -> int:
    require 0 <= n <= 30
    ensure 0 <= result <= n
    decreases n
    if n == 0:
        return 0
    t = start count(n - 1)
    return t.wait() + 1`,
		"generic code": `
fn same[T](take x: T) -> T:
    ensure result == x
    return x
fn f[T](take x: T) -> T:
    ensure result == x
    t = start same(x)
    return t.wait()
fn g() -> List[int]:
    ensure result == [1, 2]
    return f([1, 2])`,
	} {
		t.Run(name, func(t *testing.T) {
			head := taskHead
			if strings.Contains(code, "type Task") {
				head = ""
			}
			for _, d := range check(t, map[string]string{"a.sa": head + code}).Diagnostics {
				t.Errorf("%s\n goal %s", d, d.Goal)
			}
		})
	}
}

// What they cannot do, with the line of the mistake.
func TestWrongTasksAreRejected(t *testing.T) {
	for _, c := range []struct{ name, code, kind, says string }{
		{"another result", `fn f() -> int:
    ensure result == 5
    t = start square(2)
    return t.wait()`, "unproved", ""},
		{"a require", `fn f(x: int) -> int:
    t = start square(x)
    return 0`, "unproved", "precondition"},
		{"a circle", `fn f(n: int) -> int:
    t = start f(n)
    return t.wait()`, "termination", ""},
		{"a circle that goes on", `fn f(n: int) -> int:
    decreases n
    t = start f(n)
    return 0`, "unproved", "ends"},
		{"a change while it reads", `fn f() -> int:
    mut xs = [1]
    t = start total(xs)
    xs.push(2) #!
    return t.wait()`, "lent", "xs was changed while a task in t may still read it"},
		{"an element", `fn f() -> int:
    mut xs = [1]
    t = start total(xs)
    xs[0] = 2 #!
    return 0`, "lent", ""},
		{"another value", `fn f():
    mut xs = [1]
    t = start total(xs)
    xs = [2] #!`, "lent", ""},
		{"a move", `fn f() -> int:
    xs = [1]
    t = start total(xs)
    return eat(xs) #!`, "lent", "was moved"},
		{"a move in a return", `fn f() -> List[int]:
    xs = [1]
    t = start total(xs)
    return xs #!`, "lent", ""},
		{"a call that changes it", `fn grow(mut xs: List[int]):
    xs.push(1)
fn f():
    mut xs = [1]
    t = start total(xs)
    grow(mut xs) #!`, "lent", ""},
		{"through a view", `fn f():
    mut xs = [1, 2]
    v = xs[0:1]
    t = start total(v)
    xs.clear() #!`, "lent", ""},
		{"a field", `fn f():
    mut n = Named("a".own(), 1)
    t = start sizeOf(n.name)
    n.name = "b".own() #!
fn sizeOf(b: Bytes) -> int:
    return len(b)`, "lent", ""},
		{"a record", `fn f():
    mut n = Named("a".own(), 1)
    t = start sizeOf(n)
    n.n = 2 #!
fn sizeOf(n: Named) -> int:
    return n.n`, "lent", ""},
		{"what the caller owns", `fn f(mut xs: List[int]):
    t = start total(xs)
    xs.push(1) #!`, "lent", ""},
		{"in one branch", `fn f(b: bool):
    mut xs = [1]
    mut ts: List[Task[int]] = []
    if b:
        ts.push(start total(xs))
    xs.push(1) #!`, "lent", "a task in ts"},
		{"in the next round", `fn f(n: int):
    mut xs = [1]
    mut ts: List[Task[int]] = []
    for i in range(n):
        xs.push(1) #!
        ts.push(start total(xs))`, "lent", ""},
		{"after a break", `fn f(n: int):
    mut xs = [1]
    mut ts: List[Task[int]] = []
    for i in range(n):
        ts.push(start total(xs))
        if i == 3:
            break
    xs.push(1) #!`, "lent", ""},
		{"what ends before it", `fn f(n: int):
    mut ts: List[Task[int]] = []
    for i in range(n): #!
        xs = [i]
        ts.push(start total(xs))`, "lent", "was freed"},
		{"a value without a name", `fn f():
    t = start total([size1(1)]) #!
fn size1(n: int) -> int:
    return n`, "lent", "give it a name"},
		{"through a task that moved", `fn f():
    mut xs = [1]
    t = start total(xs)
    u = t
    xs.push(1) #!
    ts = [u]`, "lent", "a task in u"},
		{"through a task that has it", `fn give(take t: Task[int]) -> int:
    return t.wait()
fn f():
    mut xs = [1]
    t = start total(xs)
    u = start give(t)
    xs.push(1) #!`, "lent", ""},
		{"in one statement", `fn give(take t: Task[int], take xs: List[int]) -> int:
    return t.wait()
fn f() -> int:
    xs = [1]
    return give(start total(xs), xs) #!`, "lent", ""},
		{"a change and a task in one call", `fn give(take t: Task[int], mut xs: List[int]):
    xs.push(1)
fn f():
    mut xs = [1]
    t = start total(xs)
    give(t, mut xs) #!`, "aliasing", ""},
		{"an element that stays", `fn f() -> int:
    mut ts = [start square(1)]
    return ts[0].wait() #!`, "task", "out of its list first"},
		{"twice", `fn f() -> int:
    t = start square(1)
    return t.wait() + t.wait() #!`, "moved", ""},
		{"once in a loop", `fn f():
    t = start square(1)
    for i in range(3):
        x = t.wait()`, "moved", ""},
		{"a change by the task", `fn grow(mut xs: List[int]):
    xs.push(1)
fn f():
    mut xs = [1]
    t = start grow(mut xs) #!`, "task", "shares nothing that changes"},
		{"a view", `fn part(xs: List[int]) -> view List[int]:
    return xs[0:0]
fn f(xs: List[int]):
    t = start part(xs) #!`, "task", "gives a view"},
		{"no call", `fn f(x: int):
    t = start (x + 1)`, "unknown-name", ""},
		{"a wait that starts", `fn f():
    t = start square(1)
    u = start t.wait() #!`, "task", "before a call"},
		{"a result", `fn f() -> Task[int]: #!
    return start square(1)`, "task", "cannot return a task"},
		{"a list as a result", `fn f() -> List[Task[int]]: #!
    return [start square(1)]`, "task", "cannot return a task"},
		{"a field", `type Box(t: Task[int]) #!`, "task", "nowhere else"},
		{"a type parameter", `type Box[T](t: T)
fn f():
    b = Box(start square(1)) #!`, "task", "nowhere else"},
		{"generic code", `fn len1[T](xs: List[T]) -> int:
    return len(xs)
fn f() -> int:
    ts = [start square(1)]
    return len1(ts) #!`, "task", "nowhere else"},
		{"a parameter that is lent", `fn f(t: Task[int]): #!
    pass`, "task", "write take"},
		{"a list that is lent", `fn f(ts: List[Task[int]]): #!
    pass`, "task", "write take"},
		{"a list that changes", `fn f(mut ts: List[Task[int]]): #!
    pass`, "task", "write take"},
		{"compared", `fn f() -> bool:
    t = start square(1)
    return t == t #!`, "task", "only be waited for"},
		{"lists compared", `fn f() -> bool:
    ts = [start square(1)]
    return ts == ts #!`, "task", "only be waited for"},
		{"cloned", `fn f():
    t = start square(1)
    u = t.clone() #!`, "task", "no method clone"},
		{"a list cloned", `fn f():
    ts = [start square(1)]
    us = ts.clone() #!`, "task", "only be waited for"},
		{"hashed", `fn f() -> int:
    t = start square(1)
    return hash(t) #!`, "task", "only be waited for"},
		{"read", `fn f() -> int:
    t = start square(1)
    return t + 1 #!`, "type", ""},
		{"a view of tasks", `fn f():
    ts = [start square(1)]
    v = ts[0:1] #!`, "task", "only be waited for"},
		{"read by a nameless function", `use std.slices
fn f(xs: List[int]) -> List[int]:
    ts = [start square(1)]
    return slices.map(xs, fn(x) = len(ts)) #!`, "task", "nowhere else"},
		{"no name", `fn f():
    start square(1) #!`, "unused-result", ""},
		{"a change after a task without a name", `fn look(xs: List[int]):
    pass
fn f():
    mut xs = [1]
    start look(xs)
    xs.push(2) #!`, "lent", ""},
		{"what ends before a task without a name", `fn look(xs: List[int]):
    pass
fn f():
    for i in range(3): #!
        xs = [i]
        start look(xs)`, "lent", ""},
		{"a guarded task that is sure to end well", `fn f() -> int:
    ensure result == 4
    t = start guarded square(2)
    r = t.wait()
    return r.value if r is Ok else 0`, "unproved", ""},
		{"a guarded task as if it gave the result", `fn f() -> int:
    t = start guarded square(2)
    return t.wait()`, "type", ""},
		{"a change while a guarded task reads", `fn f():
    mut xs = [1]
    t = start guarded total(xs)
    xs.push(2) #!`, "lent", ""},
		{"a result of a guarded task that nobody gets", `fn f():
    start guarded square(2) #!`, "unused-result", ""},
		{"in a proof", `proof f(x: int):
    ensure x == x
    assert start square(1) == 1`, "ghost", ""},
	} {
		t.Run(c.name, func(t *testing.T) {
			code := taskHead + c.code
			if use, rest, ok := strings.Cut(c.code, "\n"); ok && strings.HasPrefix(use, "use ") {
				code = use + "\n" + taskHead + rest
			}
			ds := check(t, map[string]string{"a.sa": code}).Diagnostics
			if len(ds) == 0 {
				t.Fatal("accepted")
			}
			line := 0
			for i, l := range strings.Split(code, "\n") {
				if strings.HasSuffix(l, "#!") {
					line = i + 1
				}
			}
			if d := ds[0]; d.Code != c.kind || !strings.Contains(d.Message, c.says) || line > 0 && d.Pos.Line != line {
				t.Errorf("got %v, not %s: %s at line %d", ds, c.kind, c.says, line)
			}
		})
	}
}

// Promises say nothing of tasks.
func TestNoTasksInPromises(t *testing.T) {
	for name, spec := range map[string]string{
		"a parameter": "fn f(take t: Task[int]):\n    ensure t == t",
		"a type":      "type Box(t: Task[int])",
		"a start":     "fn f(x: int) -> int:\n    return start g(x)\nfn g(x: int) -> int:\n    return x",
	} {
		if check(t, map[string]string{"spec.sa": spec + "\n"}).OK {
			t.Errorf("%s: accepted", name)
		}
	}
}

// Nothing may be learned from a task that may never end before it was waited
// for. The extern functions in here promise what is never true, so all that is
// learned too early shows.
func TestEndlessTasksProveNothing(t *testing.T) {
	const head = `
type Never(n: int):
    invariant 1 == 2
extern fn stops() -> int:
    ensure 1 == 2
    linux-arm64 = 1
extern fn rests():
    ensure 1 == 2
    linux-arm64 = 2
fn never() -> Never:
    return Never(stops())
fn deep() -> int:
    ensure 1 == 2
    return stops()
fn deeper(n: int) -> int:
    ensure 1 == 2
    decreases n
    if n > 0:
        return deeper(n - 1)
    return deep()
fn holds() -> List[Never]:
    ensure len(result) == 1
    return [never()]
fn waits() -> int:
    ensure 1 == 2
    t = start stops()
    return t.wait()
fn takes(take t: Task[Never]) -> int:
    ensure 1 == 2
    n = t.wait()
    return 0
interface Odd:
    fn go(self) -> int:
        ensure 1 == 2
type Real(n: int) implements Odd:
    fn go(self) -> int:
        return stops()
type Same(n: int)
struct Same:
    n: int
    fn receive(self) -> Option[int]:
        return Some(1)
fn listens() -> int:
    ensure 1 == 2
    s = Same(1)
    for x in s:
        pass
    return 1
`
	prove := func(body string) bool {
		p := &frontend.Package{Std: true, Path: "std/odd", Files: map[string]string{"a.sa": head + "fn f(b: bool):\n    " + strings.ReplaceAll(body, "\n", "\n    ") + "\n"}}
		prog, d := frontend.Load(p, std.Module)
		if d != nil {
			t.Fatal(body, d)
		}
		for _, o := range verify.Obligations(prog, true) {
			if o.Fn == "f" && prover.Prove(o.Env, o.Sequent) == nil {
				return false
			}
		}
		return true
	}
	for _, body := range []string{
		"t = start stops()\nassert 1 == 2",
		"t = start rests()\nassert 1 == 2",
		"t = start never()\nassert 1 == 2",
		"t = start never()\nassert t.n == t.n and 1 == 2",
		"t = start deep()\nassert 1 == 2",
		"t = start deeper(3)\nassert 1 == 2",
		"t = start waits()\nassert 1 == 2",
		"t = start alone stops()\nassert 1 == 2",
		"t = start listens()\nassert 1 == 2",
		"u = start takes(start never())\nassert 1 == 2",
		"t = start Real(1).go()\nassert 1 == 2",
		"r: Odd = Real(1)\nt = start r.go()\nassert 1 == 2",
		"t = start stops()\nu = t\nassert 1 == 2",
		"ts = [start never()]\nassert ts[0].n == ts[0].n and 1 == 2",
		"mut ts = [start never()]\nt = ts.pop()\nassert 1 == 2",
		"mut ts = [start never()]\nassert len(ts) == 1\nts.push(start never())\nassert 1 == 2",
		"mut t = start stops()\nfor i in range(3):\n    t = start stops()\nassert 1 == 2",
		"mut t = start never()\nfor i in range(3):\n    t = start never()\nassert 1 == 2",
		"t = start takes(start never())\nassert 1 == 2",
		"mut t = start stops()\nu = t.replace(start Real(1).go())\nassert 1 == 2",
		"t = start stops()\nif b:\n    x = t.wait()\n    assert 1 == 2\nelse:\n    assert 1 == 2",
	} {
		if prove(body) {
			t.Errorf("this proves that 1 == 2:\n%s", body)
		}
	}
	for _, body := range []string{
		"t = start stops()\nx = t.wait()\nassert 1 == 2",
		"t = start rests()\nt.wait()\nassert 1 == 2",
		"t = start never()\nx = t.wait()\nassert 1 == 2",
		"t = start stops()\nu = t\nx = u.wait()\nassert 1 == 2",
		"mut ts = [start never()]\nx = ts.pop().wait()\nassert 1 == 2",
	} {
		if !prove(body) {
			t.Errorf("waiting tells nothing here:\n%s", body)
		}
	}
}
