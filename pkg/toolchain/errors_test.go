package toolchain

import (
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/std"
)

const problems = `type Problem = Missing | TooBig(by: int)
type Other = Odd
fn small(x: int) -> Result[int, Problem]:
    ensure result is Err or -99 <= result.value <= 9
    return Err(Missing) if x < -99 else Err(TooBig(x - 9)) if x > 9 else Ok(x)
fn head(xs: List[int]) -> Option[int]:
    return Some(xs[0]) if len(xs) > 0 else None
`

// Ways to use a Result, an Option and try.
func TestErrorsAreProved(t *testing.T) {
	t.Parallel()
	for name, code := range map[string]string{
		"a value and both failures": `
fn sum(xs: List[int]) -> r: Result[int, Problem]:
    ensure len(xs) == 0 or xs[0] > 9 or xs[0] < -99 or r == Ok(xs[0] + 1)
    ensure len(xs) > 0 and xs[0] > 9 implies r is Err and r.why is TooBig and r.why.by == xs[0] - 9
    if len(xs) == 0:
        return Err(Missing)
    x = try small(xs[0])
    return Ok(x + 1)`,
		"an Option": `
fn next(xs: List[int]) -> r: Option[int]:
    ensure r == (Some(xs[0] + 1) if len(xs) > 0 and xs[0] < 100 else None)
    x = try head(xs)
    if x >= 100:
        return None
    return Some(x + 1)`,
		"within a larger expression, from left to right": `
fn both(x: int, y: int) -> r: Result[int, Problem]:
    ensure x > 9 and x > y implies r == Err(TooBig(x - 9))
    ensure x > 9 or y > 9 or x < -99 or y < -99 or r == Ok(x - y)
    return Ok(try small(x) - try small(y))`,
		"one try in another": `
fn twice(x: int) -> r: Result[int, Problem]:
    ensure x != 9 or r == Err(TooBig(1))
    return Ok(try small(try small(x) + 1))`,
		"in the parts of an if": `
fn chosen(x: int, y: int) -> r: Result[int, Problem]:
    ensure 0 < x < 9 implies r == Ok(x)
    return Ok(try small(x)) if x > 0 else Ok(try small(y))`,
		"as a condition": `
fn even(x: int) -> r: Result[int, Problem]:
    ensure x != 4 or r == Ok(1)
    if try small(x) == 4:
        return Ok(1)
    elif try small(x + 1) == 4:
        return Ok(2)
    return Ok(3)`,
		"in a loop": `
fn all1(xs: List[int]) -> r: Result[int, Problem]:
    ensure r is Err or all(x <= 9 for x in xs)
    for i in range(len(xs)):
        invariant all(x <= 9 for x in xs[:i])
        assert xs[:i + 1] == xs[:i] + [xs[i]]
        x = try small(xs[i])
        assert x == xs[i]
    assert xs[:len(xs)] == xs
    return Ok(len(xs))`,
		"in the range of a loop": `
fn count(xs: List[int]) -> r: Option[int]:
    ensure len(xs) > 0 and 0 <= xs[0] implies r == Some(xs[0])
    mut n = 0
    for i in range(try head(xs)):
        invariant n == i
        n += 1
    return Some(n)`,
		"what is owned": `
fn parts(xs: List[int]) -> r: Result[List[List[int]], Problem]:
    ensure r is Err or len(r.value) == len(xs)
    mut out: List[List[int]] = []
    for i in range(len(xs)):
        invariant len(out) == i
        out.push([try small(xs[i])])
    return Ok(out)
fn joined(xs: List[int]) -> r: Result[List[int], Problem]:
    ensure r is Err or len(r.value) == 1
    ps = try parts(xs)
    if len(ps) == 0:
        return Err(Missing)
    return Ok([len(ps)])`,
		"a view": `
fn rest(xs: List[int]) -> Option[view List[int]]:
    return Some(xs[1:]) if len(xs) > 0 else None
fn third(xs: List[int]) -> r: Option[int]:
    ensure len(xs) != 3 or r == Some(xs[2])
    ys = try rest(xs)
    zs = try rest(ys)
    return head(zs)`,
		"a success that says nothing": `
fn check(x: int) -> r: Result[Void, Problem]:
    ensure (r is Ok) == (x > 0) and (r == Ok) == (x > 0)
    return Ok if x > 0 else Err(Missing)
fn twice(x: int, y: int) -> r: Result[int, Problem]:
    ensure (r is Ok) == (x > 0 and y > 0)
    try check(x)
    try check(y)
    return Ok(x - y)
fn told(x: int) -> r: int:
    ensure r == (1 if x > 0 else 0)
    all1: List[Result[Void, Problem]] = [check(x), Ok]
    match all1[0]:
        case Ok:
            return 1
        case Err(_):
            return 0
fn first[T: Clone, E](r: Result[T, E], other: T) -> T:
    match r:
        case Ok(value):
            return value.clone()
        case Err(_):
            return other.clone()
fn passed(x: int) -> r: Result[Void, Problem]:
    done = try check(x)
    return Ok(first(check(x), done))`,
		"in lists and records": `
type Row(name: Option[bytes], ages: List[Option[int]])
fn row(n: int) -> r: Row:
    ensure len(r.ages) == 3 and r.name is None and r.ages[1] == Some(n)
    mut ages: List[Option[int]] = [None, Some(n)]
    ages.push(None)
    return Row(None, ages)
fn known(r: Row) -> Option[int]:
    require len(r.ages) == 3
    return Some(5 if try r.ages[2] > try r.ages[0] else 6)`,
		"code of any type": `
fn last[T: Clone](xs: List[T]) -> r: Option[T]:
    ensure r == (Some(xs[len(xs) - 1]) if len(xs) > 0 else None)
    if len(xs) == 0:
        return None
    return Some(xs[len(xs) - 1].clone())
fn also[T, E: Clone](a: Result[T, E], n: int) -> r: Result[int, E]:
    ensure a is Err or r == Ok(n)
    match a:
        case Ok(_):
            return Ok(n)
        case Err(why):
            return Err(why.clone())
fn lastOf(xs: List[int]) -> r: Option[int]:
    ensure len(xs) == 0 or r == Some(xs[len(xs) - 1])
    x = try last(xs)
    return Some(x)`,
		"coroutines": `
fn pair(x: int, y: int) -> r: Result[int, Problem]:
    ensure x > 9 or y > 9 or x < -99 or y < -99 or r == Ok(x + y)
    a = spawn small(x)
    b = spawn small(y)
    return Ok(try a.wait() + try b.wait())`,
		"what is changed by the call": `
fn pop(mut xs: List[int]) -> r: Option[int]:
    ensure r == (Some(old(xs)[len(old(xs)) - 1]) if len(old(xs)) > 0 else None)
    ensure len(old(xs)) == 0 or len(xs) == len(old(xs)) - 1
    ensure len(old(xs)) > 0 or xs == old(xs)
    if len(xs) == 0:
        return None
    x = xs.pop()
    return Some(x)
fn two(mut xs: List[int]) -> r: Option[int]:
    ensure r is None or len(xs) == len(old(xs)) - 2
    a = try pop(mut xs)
    b = try pop(mut xs)
    return Some(a if a < b else b)`,
		"in proofs": `
fn plus(x: int) -> Result[int, Problem]:
    y = try small(x)
    return small(y + 1)
lemma small9(x: int):
    require plus(x) is Ok
    ensure plus(x) == Ok(x + 1)
    match small(x):
        case Ok(y):
            assert y == x
        case Err(_):
            pass
lemma whole(r: Result[int, Problem]):
    require r is Ok
    ensure r == Ok(r.value)
    pass`,
		"where they are made": `
fn least(n: int) -> r: int:
    ensure r == (n if 0 <= n <= 9 else 0)
    if n < 0 or small(n) is Err or small(n) == Err(Missing):
        return 0
    mut i = 0
    while small(i) is Ok and small(i).value < n:
        invariant 0 <= i <= n
        decreases n - i
        i += 1
    if n > 3 and (Ok(7) == small(n) or small(n).value == 8):
        return n
    return i
fn own1(n: int) -> r: Option[List[int]]:
    ensure r == Some([n])
    return Some([n])
fn same(n: int) -> bool:
    ensure result
    return own1(n).value[0] == n`,
		"in an interface": `
interface Source:
    fn read(self, at: int) -> Result[int, Problem]:
        ensure result is Err or -99 <= result.value <= 9
type Fixed(n: int) implements Source:
    fn read(self, at: int) -> Result[int, Problem]:
        return small(self.n) if at == 0 else Err(Missing)
fn sum2[S: Source](s: S) -> Result[int, Problem]:
    ensure result is Err or result.value <= 18
    return Ok(try s.read(0) + try s.read(1))
fn mixed(n: int) -> r: Result[int, Problem]:
    ss: List[Source] = [Fixed(n), Fixed(3)]
    return Ok(try ss[0].read(0) + try ss[1].read(1))
fn chosen1(n: int) -> r: Option[int]:
    s: Option[Source] = Some(Fixed(n))
    match s:
        case Some(x):
            match x.read(1):
                case Ok(v):
                    return Some(v)
                case Err(_):
                    return None
        case None:
            return None`,
	} {
		t.Run(name, func(t *testing.T) {
			for _, d := range check(t, map[string]string{"spec.sa": problems, "a.sa": code[1:] + "\n"}).Diagnostics {
				t.Errorf("%s\n goal %s", d, d.Goal)
			}
		})
	}
}

// What nobody can write, or what would prove something false.
func TestWrongErrorsAreRefused(t *testing.T) {
	t.Parallel()
	const law = "law wrong(n: int):\n    ensure n == n + 1\n"
	for _, c := range []struct{ name, spec, code, id, says string }{
		{"another error", "", `fn f(x: int) -> Result[int, Other]:
    return Ok(try small(x))`, "try", "return Err(...)"},
		{"a Result for an Option", "", `fn f(x: int) -> Option[int]:
    return Some(try small(x))`, "try", "does not say why"},
		{"an Option for a Result", "", `fn f(xs: List[int]) -> Result[int, Problem]:
    return Ok(try head(xs))`, "try", "which says why it fails"},
		{"a function that returns a number", "", `fn f(x: int) -> int:
    return try small(x)`, "try", "has to return a Result"},
		{"a function that returns nothing", "", `fn f(mut xs: List[int]):
    xs.push(try head(xs))`, "try", "returns nothing"},
		{"neither", "", `fn f(x: int) -> Option[int]:
    return Some(try x)`, "try", "found int"},
		{"an own type of the same form", "", `type Mine = Good(value: int) | Bad(why: Problem)
fn mine(x: int) -> Mine:
    return Good(x)
fn f(x: int) -> Result[int, Problem]:
    return Ok(try mine(x))`, "try", "found Mine"},
		{"the right of and", "", `fn f(x: int) -> Result[int, Problem]:
    if x > 0 and try small(x) == 1:
        return Ok(1)
    return Ok(0)`, "try", "a line of its own"},
		{"the condition of a loop", "", `fn f(x: int) -> Result[int, Problem]:
    mut n = 0
    while n < try small(x):
        decreases 9 - n
        n += 1
    return Ok(n)`, "try", "a line of its own"},
		{"a promise", "", `fn f(x: int) -> Result[int, Problem]:
    ensure try small(x) == x
    return Ok(x)`, "try", ""},
		{"a proof", "", `lemma f(x: int):
    ensure x == x
    y = try small(x)
    assert y == y`, "try", ""},
		{"a nameless function", "", `fn f(xs: List[int]) -> Option[List[int]]:
    return Some(xs.map(fn(x) = try small(x)))`, "try", ""},
		{"a value of an Err", "", `fn f(x: int) -> int:
    r = small(x)
    return r.value`, "unproved", "the value is Ok"},
		{"why of an Ok", "", `fn f(x: int) -> int:
    match small(x).why:
        case Missing:
            return 0
        case TooBig(by):
            return by`, "unproved", "the value is Err"},
		{"the value of an Err is no value", law, `lemma same(a: Result[int, Problem], b: Result[int, Problem]):
    require a is Err and b is Err
    ensure a.value == b.value
    pass
proof wrong(n: int):
    pass`, "unproved", ""},
		{"two failures are not the same", law, `proof wrong(n: int):
    a = small(n + 10)
    assert a is Err
    assert a == Err(Missing)`, "unproved", ""},
		{"the value written in a case", "", `fn f(mut r: Result[int, Problem]):
    r.value = 3`, "immutable", "assign a whole value"},
		{"a try is no Ok", "", `fn f(x: int) -> r: Result[int, Problem]:
    ensure r is Ok
    return Ok(try small(x))`, "unproved", "a promise of f"},
		{"what is promised on the way out", "", `fn f(mut n: int, x: int) -> r: Result[int, Problem]:
    ensure n == old(n)
    n = 1 - n
    y = try small(x)
    n = 1 - n
    return Ok(y)`, "unproved", ""},
		{"a require after a try", "", `fn g(x: int) -> int:
    require x == 4
    return x
fn f(x: int) -> Result[int, Problem]:
    return Ok(g(try small(x)))`, "unproved", ""},
		{"a function that rests on itself", law, `fn bad(n: int) -> r: Result[int, Problem]:
    ensure r is Ok and r.value == r.value + 1
    x = try bad(n)
    return Ok(x)
proof wrong(n: int):
    pass`, "termination", ""},
		{"an Ok that is never read", "", `fn f(x: int) -> int:
    small(x)
    return x`, "unused-result", ""},
		{"a try whose value is dropped", "", `fn f(x: int) -> Result[int, Problem]:
    try small(x)
    return Ok(x)`, "unused-result", ""},
		{"a try whose value says nothing but is none of the language", "", `type Done = Done
fn check(x: int) -> Result[Done, Problem]:
    return Ok(Done)
fn f(x: int) -> Result[int, Problem]:
    try check(x)
    return Ok(x)`, "unused-result", "Result[Void, E]"},
		{"Void as a value", "", `fn f(x: int) -> Result[Void, Problem]:
    return Ok(Void)`, "syntax", "Ok alone"},
		{"Void as a case", "", `fn f(r: Result[Void, Problem]) -> bool:
    return r is Ok and r.value is Void`, "syntax", "Ok alone"},
		{"a name for nothing", "", `fn f(r: Result[Void, Problem]) -> bool:
    match r:
        case Ok(_):
            return true
        case Err(_):
            return false`, "type", "write case Ok"},
		{"an Ok without its value", "", `fn f(x: int) -> Result[int, Problem]:
    return Ok`, "type", "write Ok(...)"},
		{"an Ok of any type without its value", "", `fn f[T: Clone](x: T) -> Result[T, Problem]:
    return Ok`, "type", "write Ok(...)"},
		{"a case of Ok without its value", "", `fn f(r: Result[int, Problem]) -> bool:
    match r:
        case Ok:
            return true
        case Err(_):
            return false`, "type", "1 fields"},
		{"a type named Void", "", `type Void(x: int)`, "reserved", "belongs to the language"},
		{"a missing case", "", `fn f(x: int) -> int:
    match small(x):
        case Ok(y):
            return y`, "missing-case", "Err"},
		{"a name of the language", "", `type Result(x: int)`, "reserved", "belongs to the language"},
		{"a case of the language", "", `type Found = Some(x: int) | Void`, "reserved", "belongs to the language"},
		{"a function named Ok", "", `fn Ok(x: int) -> int:
    return x`, "reserved", "belongs to the language"},
		{"a variable named try", "", `fn f(x: int) -> int:
    try = x
    return x`, "syntax", ""},
		{"a type that nothing says", "", `fn f(x: int) -> int:
    _ = None
    return x`, "type", "x: Option[int] = None"},
		{"half a type that nothing says", "", `fn f(x: int) -> int:
    _ = Ok(x)
    return x`, "type", ""},
		{"a view that ends with the function", "", `fn f(x: int) -> Option[view List[int]]:
    xs = [x]
    return Some(xs)`, "ended-view", "freed here"},
		{"a loan of a coroutine", "", `fn long(xs: List[int]) -> Option[int]:
    return head(xs)
fn f(x: int) -> Option[int]:
    mut xs = [x]
    t = spawn long(xs)
    xs.push(1)
    return Some(try t.wait())`, "lent", "wait for the coroutine first"},
		{"moved twice", "", `fn f(move r: Result[List[int], Problem]) -> Result[List[List[int]], Problem]:
    a = try r
    b = try r
    return Ok([a, b])`, "moved", "r was moved"},
	} {
		t.Run(c.name, func(t *testing.T) {
			ds := check(t, map[string]string{"spec.sa": problems + c.spec, "a.sa": c.code + "\n"}).Diagnostics
			if len(ds) == 0 || ds[0].Code != c.id || !strings.Contains(ds[0].Message, c.says) {
				t.Errorf("got %v, not %s: %s", ds, c.id, c.says)
			}
		})
	}
}

// Failures on their way out of code that owns lists and has coroutines, run as
// machine code that counts its memory.
const outcomes = `type Trouble = Negative | Large(by: int)

fn checked(x: int) -> Result[int, Trouble]:
    if x < 0:
        return Err(Negative)
    if x > 1000:
        return Err(Large(x - 1000))
    return Ok(x)

fn doubled(xs: List[int]) -> r: Result[List[int], Trouble]:
    ensure r is Err or len(r.value) == len(xs)
    mut out: List[int] = []
    for i in range(len(xs)):
        invariant len(out) == i and all(0 <= y <= 2000 for y in out)
        x = try checked(xs[i])
        out.push(2 * x)
    return Ok(out)

fn both(xs: List[int]) -> r: Result[List[int], Trouble]:
    ensure r is Err or len(r.value) == 2 * len(xs)
    mut a = try doubled(xs)
    b = try doubled(a)
    a.append(b)
    return Ok(a)

fn first(xs: List[int]) -> Option[int]:
    return Some(xs[0]) if len(xs) > 0 else None

fn named(xs: List[int]) -> Option[List[int]]:
    mut row = [1, 2, 3]
    x = try first(xs)
    if x < 0:
        return None
    row.push(x)
    return Some(row)

fn namedOnes(xs: List[int]) -> List[Option[List[int]]]:
    return [named(xs), None, named(xs[len(xs) // 2:])]

fn crew(xs: List[int]) -> Result[int, Trouble]:
    a = spawn doubled(xs)
    b = spawn doubled(xs[:len(xs) // 2])
    ys = try a.wait()
    _ = try b.wait()
    return Ok(len(ys))

impl failures(xs: List[int]) -> List[int]:
    mut out = [0]
    match both(xs):
        case Ok(ys):
            out.append(ys)
        case Err(why):
            out.push(why.by if why is Large else -1)
    match crew(xs):
        case Ok(n):
            out.push(n)
        case Err(_):
            out.push(-1)
    ks = namedOnes(xs)
    for i in range(len(ks)):
        invariant len(out) >= 0
        match ks[i]:
            case Some(ys):
                out.append(ys)
            case None:
                out.push(-2)
    return out
`

// A Result, an Option and try become the code that types of one's own and
// match written out become.
func TestErrorsCostVoid(t *testing.T) {
	t.Parallel()
	const loop = `impl run(xs: List[int]) -> int:
    mut n = 0
    for i in range(len(xs)):
        invariant 0 <= n <= 9 * i
        match both(xs, i):
`
	const spec = `type Problem = Missing | TooBig(by: int)
fn run(xs: List[int]) -> int:
    require len(xs) < 1000
    ensure 0 <= result <= 9 * len(xs)
`
	short := `fn digit(xs: List[int], i: int) -> Result[int, Problem]:
    ensure result is Err or 0 <= result.value <= 9
    if i >= len(xs) or i < 0 or xs[i] < 0:
        return Err(Missing)
    return Err(TooBig(xs[i] - 9)) if xs[i] > 9 else Ok(xs[i])
fn next(xs: List[int], i: int) -> Option[int]:
    ensure result is None or 0 <= result.value < len(xs)
    return Some(i + 1) if 0 <= i and i < len(xs) - 1 else None
fn both(xs: List[int], i: int) -> Result[int, Problem]:
    ensure result is Err or 0 <= result.value <= 9
    a = try digit(xs, i)
    match next(xs, i):
        case Some(k):
            b = try digit(xs, k)
            return Ok(b if a < b else a)
        case None:
            return Ok(a)
` + loop + `            case Ok(v):
                n += v
            case Err(why):
                n += 1 if why is Missing else 0
    return n
`
	long := `type Digit = Good(value: int) | Bad(why: Problem)
type Place = At(value: int) | Nowhere
fn digit(xs: List[int], i: int) -> Digit:
    ensure result is Bad or 0 <= result.value <= 9
    if i >= len(xs) or i < 0 or xs[i] < 0:
        return Bad(Missing)
    return Bad(TooBig(xs[i] - 9)) if xs[i] > 9 else Good(xs[i])
fn next(xs: List[int], i: int) -> Place:
    ensure result is Nowhere or 0 <= result.value < len(xs)
    return At(i + 1) if 0 <= i and i < len(xs) - 1 else Nowhere
fn both(xs: List[int], i: int) -> Digit:
    ensure result is Bad or 0 <= result.value <= 9
    match digit(xs, i):
        case Good(a):
            match next(xs, i):
                case At(k):
                    match digit(xs, k):
                        case Good(b):
                            return Good(b if a < b else a)
                        case Bad(why):
                            return Bad(why)
                case Nowhere:
                    return Good(a)
        case Bad(why):
            return Bad(why)
` + loop + `            case Good(v):
                n += v
            case Bad(why):
                n += 1 if why is Missing else 0
    return n
`
	var lists []string
	for _, code := range []string{short, long} {
		files := map[string]string{"spec.sa": spec, "a.sa": code}
		for _, d := range check(t, files).Diagnostics {
			t.Errorf("%s\n goal %s", d, d.Goal)
		}
		prog, d := frontend.Load(&frontend.Package{Files: files, Shown: true}, std.Module)
		if d != nil {
			t.Fatal(d)
		}
		list, err := native.Listing(prog, prog.Fn("run"), limits(Host()))
		if err != nil {
			t.Fatal(err)
		}
		lists = append(lists, list)
	}
	if lists[0] != lists[1] {
		t.Errorf("with a Result and an Option:\n%s\nwith types of one's own:\n%s", lists[0], lists[1])
	}
}
