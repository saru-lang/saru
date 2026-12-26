package toolchain

import (
	"bytes"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

const totalSpec = `type Total(proof seen: List[int]):
    fn sum(self) -> int:
        return add(self.seen)

    fn push(mut self, x: int):
        require 0 <= x <= 255 and len(self.seen) < 1000
        ensure self.seen == old(self).seen + [x]

fn add(xs: List[int]) -> int:
    decreases len(xs)
    if len(xs) == 0:
        return 0
    return add(xs[:len(xs) - 1]) + xs[len(xs) - 1]

fn new() -> Total:
    ensure result.seen == []

fn run(n: int) -> int:
    require 0 <= n < 1000
    ensure 0 <= result
`

const totalCode = `struct Total:
    now: int
    proof seen: List[int]
    many: int

    self = Total(self.seen)
    invariant self.now == add(self.seen)
    invariant self.many == len(self.seen)
    invariant 0 <= self.now <= 255 * self.many
    invariant self.many <= 1000

    impl sum(self) -> int:
        return self.now

    impl push(mut self, x: int):
        self.now += x
        self.many += 1
        proof:
            self.seen = self.seen + [x]
            assert self.seen[:len(self.seen) - 1] == old(self).seen

    fn start() -> Total:
        ensure result == Total([])
        return Total(0, [], 0)

impl new() -> Total:
    return Total.start()

fn alike[T](a: T, b: T) -> bool:
    ensure result == (a == b)
    return a == b

impl run(n: int) -> int:
    mut t = new()
    for i in range(n):
        invariant len(t.seen) == i
        t.push(7)
    u = t.clone()
    t.push(1)
    return u.sum() * 10000 + t.sum()
`

func TestFieldsOfProofs(t *testing.T) {
	check := func(t *testing.T, code string) string {
		dir := t.TempDir()
		for name, text := range map[string]string{"spec.sa": totalSpec, "total.sa": code} {
			if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
				t.Fatal(err)
			}
		}
		r, err := Check(dir)
		if err != nil {
			return err.Error()
		}
		var out []string
		for _, d := range r.Diagnostics {
			out = append(out, d.Message)
		}
		return strings.Join(out, "\n")
	}
	if out := check(t, totalCode); out != "" {
		t.Error(out)
	}
	for name, c := range map[string]struct{ old, new, want string }{
		"code reads it":        {"return self.now\n", "return len(self.seen)\n", "seen exists only in proofs"},
		"code changes it":      {"self.many += 1\n", "self.many += 1\n        self.seen = []\n", "seen exists only in proofs"},
		"a proof changes code": {"self.seen = self.seen + [x]\n", "self.now = 3\n", "so a proof cannot change it"},
		"a wrong value":        {"self.seen + [x]\n", "self.seen + [x + 1]\n", "cannot prove"},
		"it is forgotten":      {"self.seen = self.seen + [x]\n", "pass\n", "cannot prove"},
		"another module's":     {"    u = t.clone()\n", "    proof:\n        t.seen = []\n    u = t.clone()\n", "private"},
		"code compares":        {"return u.sum()", "return 1 if u == t else u.sum()", "cannot be compared"},
		"generic code does":    {"return u.sum()", "return 1 if alike(u, t) else u.sum()", "cannot be compared"},
		"a wrong start":        {"Total(0, [], 0)", "Total(0, [1], 0)", "cannot prove"},
	} {
		t.Run(name, func(t *testing.T) {
			code := strings.Replace(totalCode, c.old, c.new, 1)
			if code == totalCode {
				t.Fatal("nothing changed")
			}
			if out := check(t, code); !strings.Contains(out, c.want) {
				t.Errorf("%q, not %q", out, c.want)
			}
		})
	}
	t.Run("they cost nothing", func(t *testing.T) {
		exe := program(t, totalCode, totalSpec, "run")
		if out, err := output(t, exe, "10"); out != "700071\n" || err != nil {
			t.Errorf("%q, %v", out, err)
		}
		bare := strings.NewReplacer("    proof seen: List[int]\n", "", "[], ", "",
			"    self = Total(self.seen)\n", "", "            self.seen = self.seen + [x]\n", "            pass\n",
			"            assert self.seen[:len(self.seen) - 1] == old(self).seen\n", "", "        ensure result == Total([])\n", "",
			"    invariant self.now == add(self.seen)\n", "", "    invariant self.many == len(self.seen)\n", "",
			"for i in range(n):\n        invariant len(t.seen) == i\n", "for _ in range(n):\n").Replace(totalCode)
		spec := strings.NewReplacer("Total(proof seen: List[int])", "Total(now: int, many: int)", "return add(self.seen)", "return self.now",
			" and len(self.seen) < 1000", "", "self.seen == old(self).seen + [x]", "self.many == old(self).many + 1",
			"result.seen == []", "result.many == 0").Replace(totalSpec)
		with, err := os.ReadFile(exe)
		if err != nil {
			t.Fatal(err)
		}
		without, err := os.ReadFile(program(t, bare, spec, "run"))
		if err != nil {
			t.Fatal(err)
		}
		if !bytes.Equal(with, without) {
			t.Errorf("%d bytes with the field, %d without", len(with), len(without))
		}
	})
}

// Promises speak of any value of a type, and its struct may stand for only a
// few of them.
func TestLawsHoldForAllThatIsPromised(t *testing.T) {
	spec := `interface Sized:
    proof count(self) -> int

    law some(self):
        ensure self.count() > 0

fn sizeOf[T: Sized](x: T) -> n: int:
    ensure n == x.count()
    return x.count()

law anySome[T: Sized](x: T):
    ensure sizeOf(x) > 0

type Crowd(n: int) implements Sized:
    fn count(self) -> int:
        return self.n

fn run(x: int) -> int:
    ensure result == sizeOf(Crowd(1))
`
	code := `struct Crowd:
    n: int
    self = Crowd(self.n)
    invariant self.n > 0

    fn one() -> Crowd:
        ensure result == Crowd(1)
        return Crowd(1)

    proof some(self):
        pass

proof anySome[T: Sized](x: T):
    x.some()

fn known[T: Sized](x: T) -> int:
    ensure result == 1
    proof:
        anySome(x)
        assert sizeOf(x) > 0
    return 1

impl run(x: int) -> int:
    return known(Crowd.one())
`
	check := func(spec string) string {
		dir := t.TempDir()
		for name, text := range map[string]string{"spec.sa": spec, "a.sa": code} {
			if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
				t.Fatal(err)
			}
		}
		r, err := Check(dir)
		if err != nil {
			return err.Error()
		}
		var out []string
		for _, d := range r.Diagnostics {
			out = append(out, d.Message+" "+d.Goal)
		}
		return strings.Join(out, "\n")
	}
	if out := check(spec); !strings.Contains(out, "cannot prove") || !strings.Contains(out, "count(self)") {
		t.Errorf("a law that only the values of the struct keep: %q", out)
	}
	if out := check(strings.Replace(spec, "return self.n\n", "return self.n if self.n > 0 else 1\n", 1)); out != "" {
		t.Errorf("a law that all values keep: %q", out)
	}
	if out := check(strings.Replace(spec, " implements Sized:", ":", 1)); !strings.Contains(out, "does not implement Sized") {
		t.Errorf("a type that does not say that it keeps the law: %q", out)
	}
}

// A type holds values that stand for others without a struct of its own.
func TestPartsThatStandForOthers(t *testing.T) {
	spec := `type Tally(proof seen: List[int]):
    fn new() -> Tally:
        ensure result.seen == []

    fn push(mut self, x: int):
        require 0 <= x < 1000 and len(self.seen) < 1000
        ensure self.seen == old(self).seen + [x]

    fn many(self) -> int:
        ensure result == len(self.seen)

interface Named:
    fn name(self) -> int

type State = Idle | Busy(work: Tally, id: int) | Ended(last: Option[Tally]) implements Named:
    fn name(self) -> int:
        return self.id if self is Busy else 0

type Pair[T](one: T, tally: Tally)

type Line(state: State, sent: int):
    invariant 0 <= self.sent
    fn new() -> Line:
        ensure result == Line(Idle, 0)

    fn start(mut self, id: int):
        ensure self == Line(Busy(Tally([]), id), old(self).sent)

    fn add(mut self, x: int):
        require 0 <= x < 1000 and self.sent < 1000
        require self.state is Ended or self.state is Idle or len(self.state.work.seen) < 1000
        ensure self.sent == old(self).sent + 1
        ensure (self.state is Busy) == (old(self).state is Busy)
        ensure not (old(self).state is Busy) or self.state.work.seen == old(self).state.work.seen + [x]

    fn stop(mut self):
        ensure self.sent == old(self).sent
        ensure not (self.state is Busy)
        ensure not (old(self).state is Busy) or self.state == Ended(Some(old(self).state.work))

fn count(s: State) -> int:
    match s:
        case Busy(w, _):
            return len(w.seen)
        case Ended(last):
            return len(last.value.seen) if last is Some else 0
        case Idle:
            return 0

fn nameOf[T: Named](x: T) -> int:
    ensure result == x.name()

fn run(n: int) -> int:
    require 0 <= n < 1000
    ensure result == 90332
`
	code := `struct Tally:
    now: int
    size: int
    proof seen: List[int]
    self = Tally(self.seen)
    invariant 0 <= self.size == len(self.seen) and 0 <= self.now <= self.size * 1000

    impl new() -> Tally:
        return Tally(0, 0, [])

    impl push(mut self, x: int):
        self.now = (self.now + x) % 1000
        self.size += 1
        proof:
            self.seen = self.seen + [x]

    impl many(self) -> int:
        return self.size

struct Line:
    impl new() -> Line:
        return Line(Idle, 0)

    impl start(mut self, id: int):
        self.state = Busy(Tally.new(), id)

    impl add(mut self, x: int):
        self.sent += 1
        state = self.state.replace(Idle)
        match take state:
            case Busy(w, id):
                mut work = w
                work.push(x)
                self.state = Busy(work, id)
            case Ended(w):
                self.state = Ended(w)
            case Idle:
                pass

    impl stop(mut self):
        state = self.state.replace(Idle)
        match take state:
            case Busy(w, _):
                self.state = Ended(Some(w))
            case Ended(w):
                self.state = Ended(w)
            case Idle:
                pass

impl count(s: State) -> int:
    match s:
        case Busy(w, _):
            return w.many()
        case Ended(last):
            match last:
                case Some(w):
                    return w.many()
                case None:
                    return 0
        case Idle:
            return 0

impl nameOf[T: Named](x: T) -> int:
    return x.name()

impl run(n: int) -> int:
    mut l = Line.new()
    a = count(l.state)
    l.start(9)
    name = nameOf(l.state)
    l.add(5)
    l.add(n)
    l.add(n)
    b = count(l.state)
    l.stop()
    c = count(l.state)
    p = Pair(l.state.clone(), Tally.new())
    d = 2 if p.one is Ended and p.tally.many() == 0 else 1
    return a + name * 10000 + b * 100 + c * 10 + d
`
	exe := program(t, code, spec, "run")
	if out, err := output(t, exe, "7"); out != "90332\n" || err != nil {
		t.Errorf("%q, %v", out, err)
	}
	for _, d := range check(t, map[string]string{"spec.sa": spec, "a.sa": code}).Diagnostics {
		t.Error(d)
	}
}

func TestListsOfValuesThatStandForOthers(t *testing.T) {
	spec := `type Tally(proof seen: List[int]):
    fn new() -> Tally:
        ensure result.seen == []

    fn push(mut self, x: int):
        require 0 <= x < 1000 and len(self.seen) < 1000
        ensure self.seen == old(self).seen + [x]

    fn many(self) -> int:
        ensure result == len(self.seen)

type Row(id: int, tally: Tally)

type Table(rows: List[Row], spare: Option[List[Tally]])

fn find(rows: List[Row], id: int) -> Option[int]:
    ensure (0 <= result.value < len(rows) and rows[result.value].id == id) if result is Some else all(r.id != id for r in rows)

fn open(mut rows: List[Row], id: int):
    ensure rows == old(rows) + [Row(id, Tally([]))]

fn add(mut rows: List[Row], at: int, x: int):
    require 0 <= at < len(rows) and 0 <= x < 1000 and len(rows[at].tally.seen) < 1000
    ensure len(rows) == len(old(rows)) and rows[at].id == old(rows)[at].id
    ensure rows[at].tally.seen == old(rows)[at].tally.seen + [x]
    ensure all(i == at or rows[i] == old(rows)[i] for i in range(len(rows)))

fn drop(mut rows: List[Row], at: int):
    require 0 <= at < len(rows)
    ensure len(rows) == len(old(rows)) - 1

fn width(t: Table) -> int:
    ensure result == len(t.rows)

fn run(n: int) -> int:
    require 0 <= n < 1000
    ensure result == 21
`
	code := `struct Tally:
    now: int
    size: int
    proof seen: List[int]
    self = Tally(self.seen)
    invariant 0 <= self.size == len(self.seen) and 0 <= self.now <= self.size * 1000

    impl new() -> Tally:
        return Tally(0, 0, [])

    impl push(mut self, x: int):
        self.now = (self.now + x) % 1000
        self.size += 1
        proof:
            self.seen = self.seen + [x]

    impl many(self) -> int:
        return self.size

impl find(rows: List[Row], id: int) -> Option[int]:
    for i in range(len(rows)):
        invariant all(r.id != id for r in rows[:i])
        if rows[i].id == id:
            return Some(i)
    return None

impl open(mut rows: List[Row], id: int):
    rows.push(Row(id, Tally.new()))

impl add(mut rows: List[Row], at: int, x: int):
    rows[at].tally.push(x)

impl drop(mut rows: List[Row], at: int):
    end = rows.pop()
    if at < len(rows):
        rows[at] = end

impl width(t: Table) -> int:
    return len(t.rows)

impl run(n: int) -> int:
    mut rows: List[Row] = []
    open(mut rows, 5)
    open(mut rows, 7)
    add(mut rows, 1, n)
    add(mut rows, 1, n)
    match find(rows, 7):
        case Some(i):
            many = rows[i].tally.many()
            drop(mut rows, 0)
            left = width(Table(rows, None))
            return many * 10 + left
        case None:
            return 0
`
	exe := program(t, code, spec, "run")
	if out, err := output(t, exe, "7"); out != "21\n" || err != nil {
		t.Errorf("%q, %v", out, err)
	}
	for _, d := range check(t, map[string]string{"spec.sa": spec, "a.sa": code}).Diagnostics {
		t.Error(d)
	}
}

func TestOldIsForTheEnd(t *testing.T) {
	ds := check(t, map[string]string{
		"spec.sa": "fn cut(mut xs: List[int], n: int):\n    require n <= len(old(xs))\n    ensure len(xs) == 0\n",
		"a.sa":    "impl cut(mut xs: List[int], n: int):\n    xs.clear()\n",
	}).Diagnostics
	if len(ds) == 0 || !strings.Contains(ds[0].Message, "leave out old") {
		t.Error(ds)
	}
}

// A list of fixed numbers is part of the program, so it may be compared where
// it is not known whether that happens.
func TestComparedWithFixedNumbers(t *testing.T) {
	spec := `const first = 3

fn has(s: Bytes) -> bool:
    return len(s) >= 3 and s[:2] == [first, 4] or s == [9]

fn run(n: int) -> int:
    require 0 <= n < 65536
    ensure result >= 0
`
	code := `impl has(s: Bytes) -> bool:
    return len(s) >= 3 and s[:2] == [first, 4] or s == [9]

impl run(n: int) -> int:
    long: Bytes = [n // 256, n % 256, 7]
    short: Bytes = [n % 256]
    return (2 if has(long) else 0) + (1 if has(short) else 0)
`
	exe := program(t, code, spec, "run")
	for in, want := range map[string]string{"772": "2\n", "9": "1\n", "773": "0\n"} {
		if out, err := output(t, exe, in); out != want || err != nil {
			t.Errorf("%s: %q, %v", in, out, err)
		}
	}
	for _, d := range check(t, map[string]string{"spec.sa": spec, "a.sa": code}).Diagnostics {
		t.Error(d)
	}
}

// An element that takes long to describe has a def of its own, unless that would
// be part of a circle.
func TestLargeElementsOfLists(t *testing.T) {
	spec := `type Tree = Leaf(n: int) | Node(kids: List[Tree])

fn depths(t: Tree) -> List[int]:
    decreases size(t)
    match t:
        case Leaf(n):
            return [n]
        case Node(kids):
            return [len(depths(k)) * 2 if len(depths(k)) > 3 else 7 + len(depths(k)) * 5 % 11 for k in kids]

fn mixed(xs: List[int], d: int) -> List[int]:
    require 1 <= d
    return [(x * x + d * x) % 3329 if x % (2 * d) < d else (x * d - x * x * x) % 3329 for x in xs]

law shape(xs: List[int], d: int, x: int):
    require 1 <= d
    ensure len(mixed(xs, d)) == len(xs)
    ensure mixed(xs + [x], d)[:len(xs)] == mixed(xs, d)
    ensure len(depths(Node([Leaf(1), Leaf(x)]))) == 2
`
	for _, d := range check(t, map[string]string{"spec.sa": spec, "a.sa": "proof shape(xs: List[int], d: int, x: int):\n    pass\n"}).Diagnostics {
		t.Error(d)
	}
}

// A slice that is known element by element tells of the list it is cut from.
func TestSlicesThatAreSpelledOut(t *testing.T) {
	spec := `law one(s: Bytes, at: int, c: int):
    require 0 <= at < len(s) and s[at:at + 1] == [c]
    ensure s[at] == c

law two(s: Bytes, at: int):
    require 0 <= at <= len(s) - 2 and s[at:at + 2] == "=?"
    ensure s[at] == '=' and s[at + 1] == '?'
`
	code := `proof one(s: Bytes, at: int, c: int):
    pass

proof two(s: Bytes, at: int):
    pass
`
	for _, d := range check(t, map[string]string{"spec.sa": spec, "a.sa": code}).Diagnostics {
		t.Error(d)
	}
}

func TestFunctionsWithoutCodeAreNamed(t *testing.T) {
	spec := `fn twice(xs: List[int]) -> List[int]:
    return xs + xs

fn next(n: int) -> int:
    require n < 100
    return n + 1

private fn inner(xs: List[int]) -> List[int]:
    return xs + xs

fn even(xs: List[int]) -> bool:
    return len(twice(xs)) % 4 == 0

fn made(xs: List[int]) -> List[int]:
    return xs + xs
`
	code := `impl made(xs: List[int]) -> List[int]:
    mut out = xs.own()
    out.append(xs)
    return out
`
	r := check(t, map[string]string{"spec.sa": spec, "a.sa": code})
	if want := []string{"twice", "even"}; !r.OK || !slices.Equal(r.Unmade, want) {
		t.Errorf("got %v and %q", r.Diagnostics, r.Unmade)
	}
}

// Code that calls such a function is told what is missing.
func TestMissingImplIsNamed(t *testing.T) {
	spec := `private fn twice(xs: List[int]) -> List[int]:
    return xs + xs

fn size4(n: int) -> int:
    ensure true
`
	r := check(t, map[string]string{"spec.sa": spec, "a.sa": "impl size4(n: int) -> int:\n    return len(twice([1, 2]))\n"})
	if len(r.Diagnostics) != 1 || !strings.HasPrefix(r.Diagnostics[0].Message, "twice needs an impl") {
		t.Errorf("got %v", r.Diagnostics)
	}
}
