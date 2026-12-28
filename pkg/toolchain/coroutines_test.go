package toolchain

import (
	"fmt"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/prover"
	"github.com/saru-lang/saru/pkg/verify"
	"github.com/saru-lang/saru/std"
)

const coroutineHead = `
type Pair(a: int, b: int)
type Named(name: bytes, n: int)
fn square(x: int) -> int:
    require 0 <= x <= 1000
    ensure result == x * x
    return x * x
fn total(xs: List[int]) -> int:
    ensure result == 0
    return 0
fn eat(move xs: List[int]) -> int:
    return len(xs)
fn nap():
    pass
`

// What coroutines can do.
func TestRightCoroutinesAreProved(t *testing.T) {
	t.Parallel()
	for name, code := range map[string]string{
		"a coroutine is its result": `
fn f(x: int) -> int:
    require 0 <= x <= 1000
    ensure result == 2 * x * x
    t = spawn square(x)
    y = square(x)
    assert t == y
    return t.wait() + y`,
		"a list of coroutines is a list of results": `
fn f(n: int) -> List[int]:
    require 0 <= n <= 1000
    ensure len(result) == n and all(result[i] == (n - 1 - i) * (n - 1 - i) for i in range(n))
    mut ts: List[Coroutine[int]] = []
    for i in range(n):
        invariant len(ts) == i and all(ts[k] == k * k for k in range(i))
        ts.push(spawn square(i))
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
    t = spawn nap()
    t.wait()
    mut ts: List[Coroutine] = [spawn nap(), spawn nap()]
    ts.pop().wait()
    u = spawn nap()
    ts.push(u)`,
		"coroutines without names": `
fn f(n: int, xs: List[int]) -> int:
    ensure result == n
    for i in range(n):
        spawn rest(xs, i)
        if i == 7:
            spawn nap()
    return n
fn rest(xs: List[int], i: int):
    spawn nap()`,
		"the last thing in a loop": `
fn f(xs: List[int]):
    for _ in range(3):
        spawn look(xs)
fn look(xs: List[int]):
    pass`,
		"what is lent comes back": `
fn f() -> int:
    ensure result == 3
    mut xs = [1, 2]
    a = spawn total(xs)
    b = spawn total(xs)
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
        _ = spawn total(xs)
        if i == 7:
            break
        sum += len(xs)
        if i == 9:
            return sum
    mut ys = [1]
    if n > 3:
        _ = spawn total(ys)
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
    t = spawn sumOf(p)
    u = spawn square(k)
    p.a = 5
    k = 7
    return t.wait() + u.wait() + k + p.a`,
		"what it takes moves": `
fn f() -> int:
    xs = [1, 2, 3]
    t = spawn eat(xs)
    return t.wait()`,
		"a coroutine goes to another function": `
fn both(move a: Coroutine[int], move rest: List[Coroutine[int]]) -> int:
    require a == 0 and len(rest) == 0
    ensure result == 0
    return a.wait()
fn f(xs: List[int]) -> int:
    ensure result == 0
    t = spawn total(xs)
    u = spawn both(t, [])
    return u.wait()`,
		"another coroutine in its place": `
fn f(xs: List[int]) -> int:
    ensure result == 4
    mut t = spawn square(1)
    t = spawn square(2)
    was = t.replace(spawn square(3))
    return was.wait()`,
		"a list that is empty again": `
fn f() -> int:
    ensure result == 2
    mut xs = [1]
    mut ts = [spawn total(xs)]
    ts.clear()
    xs.push(1)
    return len(xs)`,
		"a coroutine that may fail": `
fn f() -> int:
    ensure result == 9 or result == 0
    t = spawn square(3)
    match t.result():
        case Ok(n):
            return n
        case Err(why):
            assert why is Exhausted
            return 0`,
		"a coroutine of a list that may fail": `
fn f() -> int:
    ensure result == 9 or result == 0
    mut ts = [spawn square(3)]
    r = ts.pop().result()
    return r.value if r is Ok else 0`,
		"a result that nobody has shown to be there": `
fn f(n: int) -> Result[int, errors.Problem]:
    require 0 <= n <= 9
    ensure result is Err or result.value == n * n
    t = spawn square(n)
    return t.result()`,
		"a coroutine that gives nothing": `
fn quiet(n: int):
    pass
fn f():
    spawn quiet(1)
    t = spawn quiet(2)
    r = t.result()
    assert r is Ok or r.why is Exhausted`,
		"a type named Coroutine": `
type Coroutine(n: int)
fn f(t: Coroutine) -> int:
    ensure result == t.n
    return t.n`,
		"a coroutine without a name that receives": `
fn hears(inbox: Receiver[int]):
    _ = inbox.receive()
fn f():
    _, inbox = Channel[int].new(1)
    spawn hears(inbox)`,
		"a coroutine without a name for each message": `
fn answer(n: int, out: Sender[int]):
    _ = out.send(n)
fn f(asked: Receiver[int], out: Sender[int]):
    for n in asked:
        if n > 3:
            for _ in range(2):
                spawn answer(n, out)`,
		"calls of itself": `
fn count(n: int) -> int:
    require 0 <= n <= 30
    ensure 0 <= result <= n
    decreases n
    if n == 0:
        return 0
    t = spawn count(n - 1)
    return t.wait() + 1`,
		"generic code": `
fn same[T](move x: T) -> T:
    ensure result == x
    return x
fn f[T](move x: T) -> T:
    ensure result == x
    t = spawn same(x)
    return t.wait()
fn g() -> List[int]:
    ensure result == [1, 2]
    return f([1, 2])`,
	} {
		t.Run(name, func(t *testing.T) {
			head := coroutineHead
			if strings.Contains(code, "type Coroutine") {
				head = ""
			}
			for _, d := range check(t, map[string]string{"a.sa": head + code}).Diagnostics {
				t.Errorf("%s\n goal %s", d, d.Goal)
			}
		})
	}
}

// What they cannot do, with the line of the mistake.
func TestWrongCoroutinesAreRejected(t *testing.T) {
	t.Parallel()
	for _, c := range []struct{ name, code, kind, says string }{
		{"another result", `fn f() -> int:
    ensure result == 5
    t = spawn square(2)
    return t.wait()`, "unproved", ""},
		{"a require", `fn f(x: int) -> int:
    _ = spawn square(x)
    return 0`, "unproved", "precondition"},
		{"a circle", `fn f(n: int) -> int:
    t = spawn f(n)
    return t.wait()`, "termination", ""},
		{"a circle that goes on", `fn f(n: int) -> int:
    decreases n
    _ = spawn f(n)
    return 0`, "unproved", "ends"},
		{"a change while it reads", `fn f() -> int:
    mut xs = [1]
    t = spawn total(xs)
    xs.push(2) #!
    return t.wait()`, "lent", "xs was changed while a coroutine in t may still read it"},
		{"an element", `fn f() -> int:
    mut xs = [1]
    _ = spawn total(xs)
    xs[0] = 2 #!
    return 0`, "lent", ""},
		{"another value", `fn f():
    mut xs = [1]
    _ = spawn total(xs)
    xs = [2] #!`, "lent", ""},
		{"a move", `fn f() -> int:
    xs = [1]
    _ = spawn total(xs)
    return eat(xs) #!`, "lent", "was moved"},
		{"a move in a return", `fn f() -> List[int]:
    xs = [1]
    _ = spawn total(xs)
    return xs #!`, "lent", ""},
		{"a call that changes it", `fn grow(mut xs: List[int]):
    xs.push(1)
fn f():
    mut xs = [1]
    _ = spawn total(xs)
    grow(mut xs) #!`, "lent", ""},
		{"through a view", `fn f():
    mut xs = [1, 2]
    v = xs[0:1]
    _ = spawn total(v)
    xs.clear() #!`, "lent", ""},
		{"a field", `fn f():
    mut n = Named("a".clone(), 1)
    _ = spawn sizeOf(n.name)
    n.name = "b".clone() #!
fn sizeOf(b: bytes) -> int:
    return len(b)`, "lent", ""},
		{"a record", `fn f():
    mut n = Named("a".clone(), 1)
    _ = spawn sizeOf(n)
    n.n = 2 #!
fn sizeOf(n: Named) -> int:
    return n.n`, "lent", ""},
		{"what the caller owns", `fn f(mut xs: List[int]):
    _ = spawn total(xs)
    xs.push(1) #!`, "lent", ""},
		{"in one branch", `fn f(b: bool):
    mut xs = [1]
    mut ts: List[Coroutine[int]] = []
    if b:
        ts.push(spawn total(xs))
    xs.push(1) #!`, "lent", "a coroutine in ts"},
		{"in the next round", `fn f(n: int):
    mut xs = [1]
    mut ts: List[Coroutine[int]] = []
    for _ in range(n):
        xs.push(1) #!
        ts.push(spawn total(xs))`, "lent", ""},
		{"after a break", `fn f(n: int):
    mut xs = [1]
    mut ts: List[Coroutine[int]] = []
    for i in range(n):
        ts.push(spawn total(xs))
        if i == 3:
            break
    xs.push(1) #!`, "lent", ""},
		{"what ends before it", `fn f(n: int):
    mut ts: List[Coroutine[int]] = []
    for i in range(n): #!
        xs = [i]
        ts.push(spawn total(xs))`, "lent", "was freed"},
		{"a value without a name", `fn f():
    _ = spawn total([size1(1)]) #!
fn size1(n: int) -> int:
    return n`, "lent", "give it a name"},
		{"through a coroutine that moved", `fn f():
    mut xs = [1]
    t = spawn total(xs)
    u = t
    xs.push(1) #!
    _ = [u]`, "lent", "a coroutine in u"},
		{"through a coroutine that has it", `fn give(move t: Coroutine[int]) -> int:
    return t.wait()
fn f():
    mut xs = [1]
    t = spawn total(xs)
    _ = spawn give(t)
    xs.push(1) #!`, "lent", ""},
		{"in one statement", `fn give(move t: Coroutine[int], move xs: List[int]) -> int:
    return t.wait()
fn f() -> int:
    xs = [1]
    return give(spawn total(xs), xs) #!`, "lent", ""},
		{"a change and a coroutine in one call", `fn give(move t: Coroutine[int], mut xs: List[int]):
    xs.push(1)
fn f():
    mut xs = [1]
    t = spawn total(xs)
    give(t, mut xs) #!`, "aliasing", ""},
		{"an element that stays", `fn f() -> int:
    mut ts = [spawn square(1)]
    return ts[0].wait() #!`, "coroutine", "out of its list first"},
		{"twice", `fn f() -> int:
    t = spawn square(1)
    return t.wait() + t.wait() #!`, "moved", ""},
		{"once in a loop", `fn f():
    t = spawn square(1)
    for _ in range(3):
        _ = t.wait()`, "moved", ""},
		{"a change by the coroutine", `fn grow(mut xs: List[int]):
    xs.push(1)
fn f():
    mut xs = [1]
    _ = spawn grow(mut xs) #!`, "coroutine", "shares nothing that changes"},
		{"a view", `fn part(xs: List[int]) -> view List[int]:
    return xs[0:0]
fn f(xs: List[int]):
    _ = spawn part(xs) #!`, "coroutine", "gives a view"},
		{"no call", `fn f(x: int):
    _ = spawn x + 1`, "coroutine", "before a call"},
		{"a wait that starts", `fn f():
    t = spawn square(1)
    _ = spawn t.wait() #!`, "coroutine", "before a call"},
		{"a result", `fn f() -> Coroutine[int]: #!
    return spawn square(1)`, "coroutine", "cannot return a coroutine"},
		{"a list as a result", `fn f() -> List[Coroutine[int]]: #!
    return [spawn square(1)]`, "coroutine", "cannot return a coroutine"},
		{"a field", `type Box(t: Coroutine[int]) #!`, "coroutine", "nowhere else"},
		{"a type parameter", `type Box[T](t: T)
fn f():
    _ = Box(spawn square(1)) #!`, "coroutine", "nowhere else"},
		{"generic code", `fn len1[T](xs: List[T]) -> int:
    return len(xs)
fn f() -> int:
    ts = [spawn square(1)]
    return len1(ts) #!`, "coroutine", "nowhere else"},
		{"a parameter that is lent", `fn f(t: Coroutine[int]): #!
    pass`, "coroutine", "write move"},
		{"a list that is lent", `fn f(ts: List[Coroutine[int]]): #!
    pass`, "coroutine", "write move"},
		{"a list that changes", `fn f(mut ts: List[Coroutine[int]]): #!
    pass`, "coroutine", "write move"},
		{"compared", `fn f() -> bool:
    t = spawn square(1)
    return t == t #!`, "coroutine", "only be waited for"},
		{"lists compared", `fn f() -> bool:
    ts = [spawn square(1)]
    return ts == ts #!`, "coroutine", "only be waited for"},
		{"cloned", `fn f():
    t = spawn square(1)
    _ = t.clone() #!`, "coroutine", "no method clone"},
		{"a list cloned", `fn f():
    ts = [spawn square(1)]
    _ = ts.clone() #!`, "coroutine", "only be waited for"},
		{"hashed", `fn f() -> int:
    t = spawn square(1)
    return hash(t) #!`, "coroutine", "only be waited for"},
		{"read", `fn f() -> int:
    t = spawn square(1)
    return t + 1 #!`, "type", ""},
		{"a view of coroutines", `fn f():
    ts = [spawn square(1)]
    _ = ts[0:1] #!`, "coroutine", "only be waited for"},
		{"read by a nameless function", `fn f(xs: List[int]) -> List[int]:
    ts = [spawn square(1)]
    return xs.map(fn(x) = len(ts)) #!`, "coroutine", "nowhere else"},
		{"no name", `fn f():
    spawn square(1) #!`, "unused-result", ""},
		{"a change after a coroutine without a name", `fn look(xs: List[int]):
    pass
fn f():
    mut xs = [1]
    spawn look(xs)
    xs.push(2) #!`, "lent", ""},
		{"what ends before a coroutine without a name", `fn look(xs: List[int]):
    pass
fn f():
    for i in range(3): #!
        xs = [i]
        spawn look(xs)`, "lent", ""},
		{"one without a name that sends", `fn feed(out: Sender[int]):
    _ = out.send(1)
fn f():
    out, _ = Channel[int].new(1)
    spawn feed(out) #!`, "coroutine", "name the coroutine"},
		{"one without a name that has an end to send in a value", `type Job(n: int, back: Sender[int])
fn answer(j: Job):
    _ = j.back.send(j.n)
fn f(out: Sender[int]):
    for i in range(3):
        spawn answer(Job(i, out.clone())) #!`, "coroutine", "name the coroutine"},
		{"one that sends after a loop that waits", `fn feed(out: Sender[int]):
    _ = out.send(1)
fn f(inbox: Receiver[int], out: Sender[int]):
    for _ in inbox:
        pass
    spawn feed(out) #!`, "coroutine", "name the coroutine"},
		{"a coroutine that is sure to end well", `fn f() -> int:
    ensure result == 4
    t = spawn square(2)
    r = t.result()
    return r.value if r is Ok else 0`, "unproved", ""},
		{"a Result as if it was the value", `fn f() -> int:
    t = spawn square(2)
    return t.result()`, "type", ""},
		{"in a proof", `lemma f(x: int):
    ensure x == x
    assert spawn square(1) == 1`, "ghost", ""},
	} {
		t.Run(c.name, func(t *testing.T) {
			code := coroutineHead + c.code
			if use, rest, ok := strings.Cut(c.code, "\n"); ok && strings.HasPrefix(use, "use ") {
				code = use + "\n" + coroutineHead + rest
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

// Promises say nothing of coroutines.
func TestNoCoroutinesInPromises(t *testing.T) {
	t.Parallel()
	for name, spec := range map[string]string{
		"a parameter": "fn f(move t: Coroutine[int]):\n    ensure t == t",
		"a type":      "type Box(t: Coroutine[int])",
		"a start":     "fn f(x: int) -> int:\n    return spawn g(x)\nfn g(x: int) -> int:\n    return x",
	} {
		if check(t, map[string]string{"spec.sa": spec + "\n"}).OK {
			t.Errorf("%s: accepted", name)
		}
	}
}

// Nothing may be learned from a coroutine that may never end before it was
// waited for. The extern functions in here promise what is never true, so all
// that is learned too early shows.
func TestEndlessCoroutinesProveNothing(t *testing.T) {
	t.Parallel()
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
    t = spawn stops()
    return t.wait()
fn takes(move t: Coroutine[Never]) -> int:
    ensure 1 == 2
    _ = t.wait()
    return 0
interface Odd:
    fn go(self) -> int:
        ensure 1 == 2
type Real(n: int) implements Odd:
    fn go(self) -> int:
        return stops()
type Same(n: int)
impl Same:
    n: int
    fn receive(self) -> Option[int]:
        return Some(1)
fn listens() -> int:
    ensure 1 == 2
    s = Same(1)
    for _ in s:
        pass
    return 1
`
	nothing := []string{
		"_ = spawn stops()\nassert 1 == 2",
		"_ = spawn rests()\nassert 1 == 2",
		"_ = spawn never()\nassert 1 == 2",
		"t = spawn never()\nassert t.n == t.n and 1 == 2",
		"_ = spawn deep()\nassert 1 == 2",
		"_ = spawn deeper(3)\nassert 1 == 2",
		"_ = spawn waits()\nassert 1 == 2",
		"t = spawn stops()\n_ = t.result()\nassert 1 == 2",
		"t = spawn rests()\n_ = t.result()\nassert 1 == 2",
		"t = spawn never()\n_ = t.result()\nassert 1 == 2",
		"t = spawn stops()\nr = t.result()\nassert r is Ok",
		"_ = spawn listens()\nassert 1 == 2",
		"_ = spawn takes(spawn never())\nassert 1 == 2",
		"_ = spawn Real(1).go()\nassert 1 == 2",
		"r: Odd = Real(1)\n_ = spawn r.go()\nassert 1 == 2",
		"t = spawn stops()\n_ = t\nassert 1 == 2",
		"ts = [spawn never()]\nassert ts[0].n == ts[0].n and 1 == 2",
		"mut ts = [spawn never()]\n_ = ts.pop()\nassert 1 == 2",
		"mut ts = [spawn never()]\nassert len(ts) == 1\nts.push(spawn never())\nassert 1 == 2",
		"mut t = spawn stops()\nfor _ in range(3):\n    t = spawn stops()\nassert 1 == 2\n_ = t.wait()",
		"mut t = spawn never()\nfor _ in range(3):\n    t = spawn never()\nassert 1 == 2\n_ = t.wait()",
		"_ = spawn takes(spawn never())\nassert 1 == 2",
		"mut t = spawn stops()\n_ = t.replace(spawn Real(1).go())\nassert 1 == 2",
		"t = spawn stops()\nif b:\n    _ = t.wait()\n    assert 1 == 2\nelse:\n    assert 1 == 2",
	}
	waited := []string{
		"t = spawn stops()\n_ = t.wait()\nassert 1 == 2",
		"t = spawn rests()\nt.wait()\nassert 1 == 2",
		"t = spawn never()\n_ = t.wait()\nassert 1 == 2",
		"t = spawn stops()\nu = t\n_ = u.wait()\nassert 1 == 2",
		"mut ts = [spawn never()]\n_ = ts.pop().wait()\nassert 1 == 2",
		"t = spawn stops()\nmatch t.result():\n    case Ok(_):\n        assert 1 == 2\n    case Err(_):\n        pass",
		"t = spawn never()\nr = t.result()\nassert r is Err",
	}
	bodies := slices.Concat(nothing, waited)
	for i, proved := range provedAlone(t, head, bodies) {
		if proved && i < len(nothing) {
			t.Errorf("this proves that 1 == 2:\n%s", bodies[i])
		} else if !proved && i >= len(nothing) {
			t.Errorf("waiting tells nothing here:\n%s", bodies[i])
		}
	}
}

// provedAlone puts bodies into one program, each as a function of its own that calls none of the
// others, and says of which all claims are proved. So they share the reading of the library.
func provedAlone(t *testing.T, head string, bodies []string) []bool {
	t.Helper()
	code := head
	for i, body := range bodies {
		code += fmt.Sprintf("fn case%d(b: bool):\n    %s\n", i, strings.ReplaceAll(body, "\n", "\n    "))
	}
	prog, d := frontend.Load(&frontend.Package{Std: true, Path: "std/odd", Files: map[string]string{"a.sa": code}}, std.Module)
	if d != nil {
		t.Fatal(d, "\n", code)
	}
	out, claims := make([]bool, len(bodies)), make([]int, len(bodies))
	for i := range out {
		out[i] = true
	}
	for _, o := range verify.Obligations(prog, true) {
		if i, err := strconv.Atoi(strings.TrimPrefix(o.Fn, "case")); err == nil && strings.HasPrefix(o.Fn, "case") {
			claims[i]++
			out[i] = out[i] && prover.Prove(o.Env, o.Sequent) != nil
		}
	}
	if i := slices.Index(claims, 0); i >= 0 {
		t.Fatalf("nothing is claimed in\n%s", bodies[i])
	}
	return out
}
