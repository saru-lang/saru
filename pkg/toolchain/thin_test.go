package toolchain

import (
	"path/filepath"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/native"
)

// A Row is a list that many can own. To proofs it is that list.
const (
	rowSpec = `type Row = List[int] implements Clone:
    fn of(xs: List[int]) -> Row:
        ensure result == xs

    fn list(self) -> List[int]:
        ensure result == self

type Cell = No | Yes(row: Row) implements Clone

`
	rowCode = `impl Row:
    s: Shared[List[int]]

    represents self.s.value

    impl of(move xs: List[int]) -> Row:
        return Row(Shared.new(xs))

    impl list(self) -> view List[int]:
        return self.s.value

`
	sameSpec = `fn same(a: Cell, b: Cell) -> bool:
    return a == b

fn found(xs: List[Cell], x: Cell) -> List[Cell]:
    return [y for y in xs if y == x]
`
	sameCode = `impl same(a: Cell, b: Cell) -> bool:
    return a == b

impl found(xs: List[Cell], x: Cell) -> List[Cell]:
    return [y.clone() for y in xs if y == x]
`
	bagSpec = `type Bag[T] = List[T]:
    fn list(self) -> List[T]:
        ensure result == self

type Odd = int:
    fn get(self) -> int:
        ensure result == self

type Rows = NoRows | SomeRows(bag: Bag[Cell])

type Odds = NoOdds | SomeOdds(bag: Bag[Odd])

`
	bagCode = `impl Bag[T]:
    s: Shared[List[T]]

    represents self.s.value

    impl list(self) -> view List[T]:
        return self.s.value

impl Odd:
    n: int
    more: int

    represents self.n

    impl get(self) -> int:
        return self.n

`
	circleSpec = `type A = End | More(b: B, row: Row)

type B(a: Option[A], n: int):
    invariant self.n >= 0

fn size2(a: A) -> int:
    return len(a.row) if a is More else 0

`
	circleCode = `impl size2(a: A) -> int:
    if a is More:
        return len(a.row.list())
    return 0

`
	innerSpecs = "type Value = Null | More(items: Items, inner: Value)\n\ntype Items = List[Value]\n\n"
	alikeSpec  = "fn alike(a: Value, b: Value) -> bool:\n    return a == b\n"
	alikeCode  = "impl alike(a: Value, b: Value) -> bool:\n    return a == b\n"
	fallSpec   = "fn most(row: Items) -> int:\n    ensure result >= 0\n\nfn mostOf(xs: List[Value]) -> int:\n    ensure result >= 0\n"
	fallCode   = `impl most(row: Items) -> int:
    decreases size(row)
    return mostOf(row.list())

impl mostOf(xs: List[Value]) -> int:
    decreases size(xs)
    for x in xs:
        if x is Array and most(x.items) > 3:
            return 3
    return 0
`
)

// stored makes a Row that is stored and read in another way.
func stored(fields, stands, list string) string {
	return "impl Row:\n" + fields + "\n    represents " + stands + "\n\n    impl list(self) -> List[int]:\n        return " + list + "\n\n"
}

func TestTypesThatOnlyWrap(t *testing.T) {
	t.Parallel()
	const some = "type Row = List[int] implements Clone:\n    fn list(self) -> List[int]:\n        ensure result == self\n\ntype Cell = No | Yes(row: Row) implements Clone\n\n"
	const deeper = "fn isDeeper[T](s: Shared[T]) -> bool:\n    return size(s) > size(s.value)\n\n"
	const smaller = "lemma smaller[T](s: Shared[T]):\n    ensure size(s.value) < size(s)\n    pass\n\n"
	for name, c := range map[string]struct{ spec, impl, code, says string }{
		"what is equal": {rowSpec + sameSpec, rowCode + sameCode, "", ""},

		// Each of these stands for less than it stores, or for something else.
		"a second field":     {some + sameSpec, stored("    s: List[int]\n    more: int\n", "self.s", "self.s.clone()") + sameCode, "", ""},
		"for each of a list": {"type Row = List[int] implements Clone:\n    fn list(self) -> List[int]:\n        ensure result == self\n\ntype Cell = No | Few | Yes(row: Row) implements Clone\n\nfn flag(isSo: bool) -> Cell:\n    return Few if isSo else No\n\nfn like(xs: List[Cell], x: Cell) -> List[Cell]:\n    ensure len(result) == len(xs)\n", stored("    s: List[int]\n    more: int\n", "self.s", "self.s.clone()") + "impl like(xs: List[Cell], x: Cell) -> List[Cell]:\n    return [flag(y == x) for y in xs]\n", "", ""},
		"a part of it":       {some + sameSpec, stored("    s: List[int]\n", "self.s[:min(len(self.s), 1)]", "self.s[:min(len(self.s), 1)].clone()") + sameCode, "unproved", "the result equals spec same"},
		"nothing of it":      {some + sameSpec, stored("    s: List[int]\n", "[7]", "[7]") + sameCode, "unproved", "the result equals spec same"},
		"turned round":       {some, stored("    s: List[int]\n", "self.s.reverse()", "self.s.clone()"), "unproved", "a promise of Row"},
		"more than it":       {some, stored("    s: List[int]\n", "self.s + [0]", "self.s.clone()"), "unproved", "a promise of Row"},
		"a wrong element":    {some + "fn first(c: Cell) -> int:\n    return c.row[0] if c is Yes and len(c.row) > 0 else 0\n", stored("    s: List[int]\n", "self.s", "self.s.clone()") + "impl first(c: Cell) -> int:\n    if c is Yes:\n        row = c.row.list()\n        if len(row) > 1:\n            return row[1]\n        if len(row) > 0:\n            return row[0]\n    return 0\n", "unproved", "the result equals spec first"},
		"a broken invariant": {some + "fn keep(xs: List[int]) -> int:\n    ensure result == 1\n", stored("    s: List[int]\n\n    invariant len(self.s) > 2\n", "self.s", "self.s.clone()") + "impl keep(xs: List[int]) -> int:\n    row = Row(xs.clone())\n    return min(1, len(row.list()))\n", "", "private"},

		// The start of a list is not the list, though the same def says what is in it.
		"the start of a list":          {meantSpec + "fn one(xs: List[Value]) -> int:\n    ensure result == 1\n", meantItems + "impl one(xs: List[Value]) -> int:\n    if len(xs) == 2:\n        assert [x for x in xs[:1]] == xs\n        return 2\n    return 1\n", "unproved", "the assertion holds"},
		"and the start of it":          {meantSpec + "fn one(xs: List[Value]) -> int:\n    ensure result == 1\n", meantItems + "impl one(xs: List[Value]) -> int:\n    if len(xs) == 2:\n        assert [x for x in xs[:1]] == xs[:1]\n        return 1\n    return 1\n", "", ""},
		"the start of a list of lists": {meantSpec + "fn one(xs: List[List[Value]]) -> int:\n    ensure result == 1\n", meantItems + "impl one(xs: List[List[Value]]) -> int:\n    if len(xs) == 2:\n        assert [x for x in xs[:1]] == xs\n        return 2\n    return 1\n", "unproved", "the assertion holds"},
		"only the start is meant":      {meantSpec, strings.Replace(meantItems, "represents self.shared.value", "represents [x for x in self.shared.value[:min(1, len(self.shared.value))]]", 1), "unproved", "a promise of Items"},
		"without its first link":       {"type Chain = End | Link(n: int, next: Chain) implements Clone\n\ntype Rest = Chain implements Clone:\n    fn got(self) -> Chain:\n        ensure result == self\n\ntype Hold = No | Yes(rest: Rest)\n", "impl Rest:\n    from: Shared[Chain]\n\n    represents self.from.value.next\n\n    impl got(self) -> Chain:\n        return self.from.value.clone()\n", "unproved", "a promise of Rest"},
		"a part of each is meant":      {"type Value = Null | More(items: Items, inner: Option[Value]) implements Clone\n\ntype Items = List[Value] implements Clone:\n    fn list(self) -> List[Value]:\n        ensure result == self\n", "impl Items:\n    s: Shared[List[Value]]\n\n    represents [x if x is Null else Null for x in self.s.value]\n\n    impl list(self) -> List[Value]:\n        return self.s.value.clone()\n", "unproved", "a promise of Items"},

		"and what is equal there":      {meantSpec + alikeSpec, strings.Replace(meantItems, "represents self.shared.value", "represents [x for x in self.shared.value[:min(1, len(self.shared.value))]]", 1) + alikeCode, "unproved", "the result equals spec alike"},
		"what is within each is meant": {innerSpecs + alikeSpec, "impl Items:\n    s: Shared[List[Value]]\n\n    represents [x.inner for x in self.s.value]\n\n" + alikeCode, "", ""},

		// It has no operator that its list has not, and two of them are two types.
		"an order of its own": {strings.Replace(rowSpec, "List[int] implements Clone:\n", "List[int] implements Clone, Ordered:\n    fn before(self, b: Row) -> bool:\n        ensure result == (len(self) > len(b))\n\n", 1), rowCode, "missing-method", "fn before"},
		"two that are alike":  {rowSpec + strings.ReplaceAll(rowSpec[:strings.Index(rowSpec, "type Cell")], "Row", "Col") + "fn both(r: Row, c: Col) -> bool:\n    return r == c\n", rowCode + strings.ReplaceAll(rowCode, "Row", "Col") + "impl both(r: Row, c: Col) -> bool:\n    return r == c\n", "type", "cannot compare"},
		"one for the other":   {rowSpec + strings.ReplaceAll(rowSpec[:strings.Index(rowSpec, "type Cell")], "Row", "Col") + "fn cell(c: Col) -> Cell:\n    ensure true\n", rowCode + strings.ReplaceAll(rowCode, "Row", "Col") + "impl cell(c: Col) -> Cell:\n    return Yes(c.clone())\n", "type", "expected Row, found Col"},

		// Only size tells it from its list.
		"a step to the list":     {meantSpec + fallSpec, meantItems + fallCode, "unproved", "a Items is as large as what is in it, so that a step from the one to the other needs a number of its own in decreases, as in size(row), 1"},
		"with a number":          {meantSpec + fallSpec, meantItems + strings.NewReplacer("size(row)", "size(row), 1", "size(xs)", "size(xs), 0").Replace(fallCode), "", ""},
		"of all types":           {rowSpec + "fn one() -> int:\n    ensure result == 1\n", rowCode + smaller + "impl one() -> int:\n    s = Shared.new([1])\n    proof:\n        smaller(s)\n        assert 1 == 2\n    return 2\n", "unproved", "the assertion holds"},
		"through a def":          {rowSpec + "fn one() -> int:\n    ensure result == 1\n", rowCode + deeper + "lemma isSo[T](s: Shared[T]):\n    ensure isDeeper(s)\n    pass\n\nimpl one() -> int:\n    s = Shared.new([1])\n    proof:\n        isSo(s)\n        assert 1 == 2\n    return 2\n", "unproved", "the assertion holds"},
		"by what is given":       {rowSpec + "fn one() -> int:\n    ensure result == 1\n", rowCode + deeper + "fn depth[T](s: Shared[T]) -> int:\n    ensure result == (1 if isDeeper(s) else 0)\n    return 1\n\nimpl one() -> int:\n    s = Shared.new([1])\n    n = depth(s)\n    assert n == 0\n    return 2\n", "unproved", "the assertion holds"},
		"in what a def gives":    {rowSpec + "fn one() -> int:\n    ensure result == 1\n", rowCode + deeper + "fn climb[T](s: Shared[T], n: int) -> int:\n    decreases n\n    if isDeeper(s) or n < 0:\n        return 0\n    return climb(s, n) + 1\n\nimpl one() -> int:\n    s = Shared.new([1])\n    proof:\n        assert climb(s, 1) == climb(s, 1) + 1\n    return 2\n", "unproved", "the assertion holds"},
		"in an invariant":        {rowSpec + "fn one() -> int:\n    ensure result == 1\n", rowCode + deeper + "type Deep[T](s: Shared[T], n: int):\n    invariant isDeeper(self.s)\n\nlemma kept[T](deep: Deep[T]):\n    ensure isDeeper(deep.s)\n    pass\n\nimpl one() -> int:\n    s = Shared.new([1])\n    deep = Deep(s, 0)\n    proof:\n        kept(deep)\n        assert 1 == 2\n    return 2\n", "unproved", "the assertion holds"},
		"in an invariant alone":  {rowSpec + "fn one() -> int:\n    ensure result == 1\n", rowCode + "type Flat[T](s: Shared[T], n: int):\n    invariant size(self.s.value) >= size(self.s)\n\nlemma never[T](flat: Flat[T]):\n    ensure flat.n != flat.n\n    pass\n\nimpl one() -> int:\n    flat = Flat(Shared.new([1]), 0)\n    proof:\n        never(flat)\n        assert 1 == 2\n    return 2\n", "unproved", "what always holds of Flat"},
		"of what is within":      {rowSpec + "fn one() -> int:\n    ensure result == 1\n", rowCode + deeper + "type Deep[T](s: Shared[T], n: int)\n\nfn within[T](deep: Deep[T]) -> T:\n    return deep.s.value\n\nlemma far[T](deep: Deep[T]):\n    ensure size(within(deep)) + 1 < size(deep)\n    pass\n\nimpl one() -> int:\n    s = Shared.new([1])\n    deep = Deep(s, 0)\n    proof:\n        far(deep)\n        assert 1 == 2\n    return 2\n", "unproved", "the assertion holds"},
		"a spec of all types":    {rowSpec + "fn depth[T](s: Shared[T]) -> int:\n    return 1 if isDeeper(s) else 0\n\nfn isDeeper[T](s: Shared[T]) -> bool:\n    ensure result == (size(s) > size(s.value))\n\nfn one() -> int:\n    ensure result == 1\n", rowCode + "impl isDeeper[T](s: Shared[T]) -> bool:\n    return true\n\nimpl depth[T](s: Shared[T]) -> int:\n    return 1\n\nimpl one() -> int:\n    s = Shared.new([1])\n    n = depth(s)\n    assert n == 0\n    return 2\n", "type", "isDeeper might tell them apart"},
		"where all types may be": {"fn one() -> int:\n    ensure result == 1\n", smaller + "impl one() -> int:\n    s = Shared.new([1])\n    proof:\n        smaller(s)\n        assert size(s.value) < size(s)\n    return 1\n", "", ""},

		// It may be one for some types and not for others.
		"a bag of cells":           {rowSpec + bagSpec + "fn alike(a: Rows, b: Rows) -> bool:\n    return a == b\n", rowCode + bagCode + "impl alike(a: Rows, b: Rows) -> bool:\n    return a == b\n", "", ""},
		"a bag of odd ones":        {rowSpec + bagSpec + "fn alike(a: Odds, b: Odds) -> bool:\n    return a == b\n", rowCode + bagCode + "impl alike(a: Odds, b: Odds) -> bool:\n    return a == b\n", "unproved", "the result equals spec alike"},
		"with an invariant within": {rowSpec + circleSpec, rowCode + circleCode, "", ""},
		"what is equal there":      {rowSpec + circleSpec + "fn alike(a: A, b: A) -> bool:\n    return a == b\n", rowCode + circleCode + "impl alike(a: A, b: A) -> bool:\n    return a == b\n", "", ""},

		// None of these has a value that comes first, or it is no wrapper.
		"itself":              {"type Loop(next: Loop)\n", "", "type", "always contains another"},
		"itself in a Shared":  {"type Loop(next: Shared[Loop])\n", "", "type", "always contains another"},
		"each other":          {"type A(next: Shared[B])\ntype B(next: Shared[A])\n", "", "type", "always contains another"},
		"itself in proofs":    {"", "type Loop(ghost next: Loop, n: int)\n", "type", "always contains another"},
		"by an interface":     {"", "interface Odd:\n    fn get(self) -> int\n    law isOdd(self):\n        ensure self.get() == 0 and self.get() == 1\n\ntype Loop(ghost next: Odd) implements Odd:\n    fn get(self) -> int:\n        return 0\n\n    proof isOdd(self):\n        decreases size(self)\n        self.next.isOdd()\n\nlemma never(odds: List[Odd]):\n    ensure 0 == 1\n    odds[0].isOdd()\n", "type", "always contains another"},
		"one in an Option":    {"", "interface Zero:\n    fn get(self) -> int\n    law isZero(self):\n        ensure self.get() == 0\n\ntype Loop(ghost next: Option[Zero]) implements Zero:\n    fn get(self) -> int:\n        return 0\n\n    proof isZero(self):\n        decreases size(self)\n        if self.next is Some:\n            self.next.value.isZero()\n\nlemma first(zeros: List[Zero]):\n    ensure zeros[0].get() == 0\n    zeros[0].isZero()\n", "", ""},
		"by generic code":     {"", "interface Odd:\n    fn get(self) -> int\n    law isOdd(self):\n        ensure self.get() == 0 and self.get() == 1\n\ntype Box[T: Odd](of: T) implements Odd:\n    fn get(self) -> int:\n        return self.of.get()\n\n    proof isOdd(self):\n        self.of.isOdd()\n\nlemma boxed[T: Odd](one: T):\n    ensure one.get() == one.get()\n    odd: Odd = Box(one)\n    assert odd.get() == odd.get()\n\nlemma never(odds: List[Odd]):\n    ensure 0 == 1\n    odds[0].isOdd()\n", "type", "such as Box[T: Odd], and these need another one first"},
		"by one that begins":  {"", "interface Zero:\n    fn get(self) -> int\n    law isZero(self):\n        ensure self.get() == 0\n\ntype Box[T: Zero](of: T) implements Zero:\n    fn get(self) -> int:\n        return self.of.get()\n\n    proof isZero(self):\n        self.of.isZero()\n\nlemma boxed[T: Zero](one: T):\n    ensure one.get() == one.get()\n    zero: Zero = Box(one)\n    assert zero.get() == zero.get()\n\ntype Again(of: Zero) implements Zero:\n    fn get(self) -> int:\n        decreases size(self)\n        return self.of.get()\n\n    proof isZero(self):\n        decreases size(self)\n        self.of.isZero()\n\ntype Plain(n: int) implements Zero:\n    fn get(self) -> int:\n        return 0\n\n    proof isZero(self):\n        pass\n\nlemma first(zeros: List[Zero]):\n    ensure zeros[0].get() == 0\n    zeros[0].isZero()\n", "", ""},
		"where nothing binds": {"", "interface Shape:\n    fn get(self) -> int\n\ntype Box[T: Shape](of: T) implements Shape:\n    fn get(self) -> int:\n        return self.of.get()\n\ntype Group(of: Shape) implements Shape:\n    fn get(self) -> int:\n        decreases size(self)\n        return self.of.get()\n\nlemma boxed[T: Shape](one: T):\n    ensure one.get() == one.get()\n    shape: Shape = Box(one)\n    assert shape.get() == shape.get()\n", "", ""},
		"a list of itself":    {"type Row = List[Row] implements Clone:\n    fn list(self) -> List[Row]:\n        ensure result == self\n", "impl Row:\n    s: Shared[List[Row]]\n\n    represents self.s.value\n\n    impl list(self) -> view List[Row]:\n        return self.s.value\n", "", "endless"},
		"itself in an Option": {rowSpec + "type Loop(next: Shared[Option[Loop]])\n\nfn end(a: Loop, c: Cell) -> bool:\n    ensure result\n", rowCode + "impl end(a: Loop, c: Cell) -> bool:\n    decreases size(a)\n    if a.next.value is Some:\n        return end(a.next.value.value, c)\n    return true\n", "", ""},
		"and what is wrong":   {rowSpec + "type Loop(next: Shared[Option[Loop]])\n\nfn end(a: Loop, c: Cell) -> bool:\n    ensure result\n", rowCode + "impl end(a: Loop, c: Cell) -> bool:\n    decreases size(a)\n    return end(a, c)\n", "unproved", "the recursion of end ends"},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			ds := check(t, map[string]string{"spec.sa": c.spec, "a.sa": c.impl}).Diagnostics
			if c.code == "" && c.says == "" {
				for _, d := range ds {
					t.Errorf("%s\n%s", d, d.Goal)
				}
				return
			}
			for _, d := range ds {
				if (c.code == "" || d.Code == c.code) && strings.Contains(d.Error(), c.says) {
					return
				}
			}
			t.Errorf("got %v and not %s: %s", ds, c.code, c.says)
		})
	}
}

// A program does with such values what proofs say, also with two owners of one Shared.
func TestWhatOnlyWrapsRuns(t *testing.T) {
	t.Parallel()
	spec := strings.Replace(rowSpec+`interface Weighed:
    fn weight(self) -> int:
        ensure result >= 0

type Nums = List[f64] implements Clone:
    fn of(xs: List[f64]) -> Nums:
        ensure result == xs

type Held = Nothing | Holds(nums: Nums) implements Clone

fn floats(nan: f64) -> List[bool]:
    return [Holds([nan]) == Holds([nan]), Holds([0.0]) == Holds([-0.0]), Shared.new(nan) == Shared.new(nan), nan == nan]

fn run(n: int) -> bytes:
    ensure true
`, "type Row = List[int] implements Clone:\n", "type Row = List[int] implements Clone, Weighed:\n    fn weight(self) -> int:\n        ensure result == len(self) + 100\n\n", 1)
	code := strings.Replace(rowCode, "    impl list", "    impl weight(self) -> int:\n        return len(self.s.value) + 100\n\n    impl list", 1) + `impl Nums:
    s: Shared[List[f64]]

    represents self.s.value

    impl of(move xs: List[f64]) -> Nums:
        return Nums(Shared.new(xs))

impl floats(nan: f64) -> List[bool]:
    one = Holds(Nums.of([nan]))
    shared = one.clone()
    assert (one == shared) == (one == Holds(Nums.of([nan])))
    share = Shared.new(nan)
    owner = share.clone()
    zero = Holds(Nums.of([0.0]))
    return [one == shared, zero == Holds(Nums.of([-0.0])), share == owner, nan == nan]

fn heaviest[T: Weighed](a: T, b: T) -> int:
    ensure result >= 0
    return max(a.weight(), b.weight())

impl run(n: int) -> bytes:
    a = Row.of([n, 2, 3])
    b = Row.of([1])
    c = a.clone()
    again = Row.of([n, 2, 3])
    mut ages: Map[Row, int] = Map.new()
    ages.put(a.clone(), 5)
    ages.put(b.clone(), 6)
    ages.put(c.clone(), 7)
    members = [a.clone(), again.clone(), b.clone()]
    known = Set.from(members)
    cells = [Yes(a.clone()), No]
    yes = Yes(c.clone())
    no = Yes(b.clone())
    mut out: bytes = f"{a == c} {a == again} {a == b} {ages.has(again)} {ages.has(Row.of([5]))}"
    out.append(f" {len(ages.entries())} {len(known.values())} {heaviest(a, b)} {yes in cells} {no in cells}")
    for each in floats(0.0 / 0.0):
        out.append(f" {each}")
    return out
`
	runsAlike(t, spec, code, "true true false true false 2 2 103 true false true false true true")
	each := code + "impl f(xs: List[int]) -> List[int]:\n    mut out: List[int] = []\n    for x in run(len(xs)):\n        out.push(x)\n    return out\n"
	if wrong, ran := unlikeWith(t, filepath.Join(t.TempDir(), "f"), spec+randomSpec, each, []int64{1, 2}, false, native.Options{CheckMemory: true, Target: tested(t)}); wrong != "" || !ran {
		t.Error("the interpreter: " + wrong)
	}
}

// A proof that was kept for a type is none for what the type becomes: what it says of the
// type is in the claim. Only the library has types with a drop.
func TestWhatNoLongerOnlyWraps(t *testing.T) {
	t.Setenv("SARU_CACHE", t.TempDir())
	spec := strings.Replace(rowSpec, "    fn of(xs: List[int]) -> Row:\n        ensure result == xs\n\n", "", 1) + "fn same(a: Cell, b: Cell) -> bool:\n    return a == b\n"
	try := func(row string) *Result {
		return check(t, map[string]string{"spec.sa": spec, "a.sa": row + "impl same(a: Cell, b: Cell) -> bool:\n    return a == b\n"})
	}
	const field = "    s: List[int]\n"
	whole := stored(field, "self.s", "self.s.clone()")
	if r := try(whole); !r.OK || r.Reused == r.Proved {
		t.Fatalf("%v, %d of %d reused at first", r.Diagnostics, r.Reused, r.Proved)
	}
	if r := try(stored(field+"\n    invariant len(self.s) < 9\n", "self.s", "self.s.clone()")); !r.OK || r.Reused == r.Proved {
		t.Errorf("with an invariant: %v, %d of %d reused", r.Diagnostics, r.Reused, r.Proved)
	}
	if r := try(stored(field+"    more: int\n", "self.s", "self.s.clone()")); !r.OK || r.Reused == r.Proved {
		t.Errorf("with a second field: %v, %d of %d reused", r.Diagnostics, r.Reused, r.Proved)
	}
	if r := try(stored(field, "self.s[:min(len(self.s), 1)]", "self.s[:min(len(self.s), 1)].clone()")); r.OK {
		t.Error("with a part of it: accepted")
	}
	if r := try(whole); !r.OK || r.Reused != r.Proved {
		t.Errorf("%v, %d of %d reused", r.Diagnostics, r.Reused, r.Proved)
	}
}
