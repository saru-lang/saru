package format

import (
	"io/fs"
	"math/rand/v2"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/frontend"
)

// formatted gives the new text of one file of a module and what moved in it.
func formatted(t *testing.T, files map[string]string, name string) *File {
	t.Helper()
	return allFormatted(t, files)[name]
}

// allFormatted does it for every file of a module. Whatever it gives must stay as
// it is when it is formatted again.
func allFormatted(t *testing.T, files map[string]string) map[string]*File {
	t.Helper()
	out, bad := Module(files)
	for _, d := range bad {
		t.Fatal(d)
	}
	again, by := map[string]string{}, map[string]*File{}
	for _, f := range out {
		again[f.Name], by[f.Name] = f.Text, f
	}
	out, _ = Module(again)
	for _, f := range out {
		if f.Changed() || f.Text != again[f.Name] {
			t.Errorf("%s changes again:\n%s\nthen:\n%s", f.Name, again[f.Name], f.Text)
		}
	}
	return by
}

func expect(t *testing.T, got, want string) {
	t.Helper()
	if want = strings.TrimPrefix(want, "\n"); got != want {
		t.Errorf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestLayout(t *testing.T) {
	for name, c := range map[string][2]string{
		"a line that fits is one line": {`
fn f( x:int,y : int )->int :
    return (x+
            y * -2 )
`, `
fn f(x: int, y: int) -> int:
    return x + y * -2
`},
		"maps and sets": {`
fn f(k: int) -> bool:
    return k in { 1,2, } and {"a" : k ,"b":2}.getOr( "a",0 ) == len( { k:{1} } )
`, `
fn f(k: int) -> bool:
    return k in {1, 2} and {"a": k, "b": 2}.getOr("a", 0) == len({k: {1}})
`},
		"numbers, a trailing comma and a bar at the start": {`
type T =
    | A
    | B(x: int,)
const a = 0xFF
const d = 0o644
const b = 007
const c = 0
`, `
const a = 0xff
const d = 0o644
const b = 7
const c = 0

type T = A | B(x: int)
`},
		"brackets that say something stay": {`
fn f(x: int, y: int) -> bool:
    return (x + y) * 2 == 4 and not (x == 1 or y == 1)
`, `
fn f(x: int, y: int) -> bool:
    return (x + y) * 2 == 4 and not (x == 1 or y == 1)
`},
		"a long line breaks at the operators that bind the least": {`
fn f(first: int, second: int, third: int) -> bool:
    return first + second + third == 100000 and first * second * third == 200000 or first == second and second == third
`, `
fn f(first: int, second: int, third: int) -> bool:
    return first + second + third == 100000 and first * second * third == 200000
        or first == second and second == third
`},
		"arguments on one line of their own, or one a line": {`
fn f(first: int, second: int, third: int) -> int:
    return g(first + second + third, first * second * third, first - second - third, first + third * 2)
fn h(first: int, second: int, third: int) -> int:
    return g(first + second + third + 1000000, first * second * third * 1000000, first - second - third - 1000000)
`, `
fn f(first: int, second: int, third: int) -> int:
    return g(
        first + second + third, first * second * third, first - second - third, first + third * 2
    )

fn h(first: int, second: int, third: int) -> int:
    return g(
        first + second + third + 1000000,
        first * second * third * 1000000,
        first - second - third - 1000000
    )
`},
		"if and else each begin a line": {`
fn f(first: int, second: int, third: int) -> int:
    return first + second + third + 1000000 if first > second else first - second - third if second > third else 0
`, `
fn f(first: int, second: int, third: int) -> int:
    return first + second + third + 1000000
        if first > second
        else first - second - third
        if second > third
        else 0
`},
		"the block stands out from the line that opens it": {`
fn f(first: int, second: int, third: int) -> int:
    if first + second + third == 100000 or first * second * third == 200000 or first == second:
        return 1
    return 0
`, `
fn f(first: int, second: int, third: int) -> int:
    if first + second + third == 100000 or first * second * third == 200000 or first == second:
        return 1
    return 0
`},
		"empty lines": {`


use std::log
const a = 1

const b = 2
const c = 3
fn f(x: int) -> int:

    y = x


    if y > 1:

        return y

    else:
        return x
fn g(x: int) -> int:
    return x


`, `
use std::log

const a = 1

const b = 2
const c = 3

fn f(x: int) -> int:
    y = x

    if y > 1:
        return y
    else:
        return x

fn g(x: int) -> int:
    return x
`},
	} {
		t.Run(name, func(t *testing.T) { expect(t, formatted(t, map[string]string{"spec.sa": c[0]}, "spec.sa").Text, c[1]) })
	}
}

func TestLayoutOfCode(t *testing.T) {
	const spec = "type P = Bad | Why(why: Q)\ntype Q = Far\n"
	const code = `
use std::net::url   as   address
const  mask=(1<<8)-1|0b1111_0000
fn f(x: int) -> Result[int, P]:
    a = try small( x )   else   _ :Err(Bad)
    b = try small( x )   else   Err(Bad)
    aLongNameForAValue = try small(x + 1111111 - 1111111 + 222222 - 222222) else whyItFailed: Err(Why(whyItFailed))
    mut n=1_000_000
    for _ in range( 3 ):
        if n is   not  None :
            continue
        n//=2
        n %=  500
    _=area( high=3 , wide = 4 )
    _=match n :
        case 1|2 :  1
        case x  if x>3:
            x
        case _:   3 # why
    match b :
        case -1 : return Ok(1111111111111111111+1111111111111111111+1111111111111111111+111111111111111)
        case _: pass
    return Ok(a+b+aLongNameForAValue)
`
	const want = `
use std::net::url as address

const mask = (1 << 8) - 1 | 0b1111_0000

fn f(x: int) -> Result[int, P]:
    a = try small(x) else _: Err(Bad)
    b = try small(x) else Err(Bad)
    aLongNameForAValue = try small(x + 1111111 - 1111111 + 222222 - 222222)
        else whyItFailed: Err(Why(whyItFailed))
    mut n = 1_000_000
    for _ in range(3):
        if n is not None:
            continue
        n //= 2
        n %= 500
    _ = area(high = 3, wide = 4)
    _ = match n:
        case 1 | 2: 1
        case x if x > 3:
            x
        case _: 3  # why
    match b:
        case -1:
            return Ok(
                1111111111111111111 + 1111111111111111111 + 1111111111111111111 + 111111111111111
            )
        case _: pass
    return Ok(a + b + aLongNameForAValue)
`
	expect(t, formatted(t, map[string]string{"spec.sa": spec, "a.sa": code}, "a.sa").Text, want)
}

func TestNamesBetweenTheClaimsOfALemmaStay(t *testing.T) {
	const code = "lemma f(xs:List[int]):\n    require len(xs)>1\n    rest=xs[1 : ]\n    ensure len(rest)==len(xs)-1\n    last = rest[0]\n    assert last==xs[1]\n"
	const want = "lemma f(xs: List[int]):\n    require len(xs) > 1\n    rest = xs[1:]\n    ensure len(rest) == len(xs) - 1\n    last = rest[0]\n    assert last == xs[1]\n"
	expect(t, formatted(t, map[string]string{"spec.sa": "", "a.sa": code}, "a.sa").Text, want)
}

func TestNamesBetweenTheClaimsOfAFunctionStay(t *testing.T) {
	const code = "fn f(mut xs:List[int])->int:\n    was=old(xs)\n    require len(was)>1\n    rest=was[1 : ]\n    ensure result==len(rest)\n    ensure xs==rest\n    n = len(xs)-1\n    xs = xs[1:].clone()\n    return n\n"
	const want = "fn f(mut xs: List[int]) -> int:\n    was = old(xs)\n    require len(was) > 1\n    rest = was[1:]\n    ensure result == len(rest)\n    ensure xs == rest\n    n = len(xs) - 1\n    xs = xs[1:].clone()\n    return n\n"
	expect(t, formatted(t, map[string]string{"spec.sa": "", "a.sa": code}, "a.sa").Text, want)
}

func TestTablesOfNumbers(t *testing.T) {
	src := "fn f() -> List[int]:\n    return [" + strings.Repeat("0x6a09e667, ", 63) + "0x5be0cd19]\n"
	row := "        " + strings.Repeat("0x6a09e667, ", 3)
	want := "fn f() -> List[int]:\n    return [\n" + strings.Repeat(row+"0x6a09e667,\n", 15) + row + "0x5be0cd19\n    ]\n"
	expect(t, formatted(t, map[string]string{"spec.sa": src}, "spec.sa").Text, want)
}

func TestOrderOfSpec(t *testing.T) {
	src := `# What this is.

law onlyTypes(p: Pair):
    ensure p == p

# Belongs to second.
law both(x: int):
    ensure second(x) == first(x)

fn inner(x: int) -> int:
    return deep(x)

fn deep(x: int) -> int:
    return x

pub fn second(x: int) -> int:
    return inner(x)

law aboutFirst(x: int):
    ensure first(x) == x

pub fn first(x: int) -> int:
    return inner(x)

fn unused(x: int) -> int:
    return x

type Pair(a: int, b: int)
const limit = 3
use std::uuid
use std::log
`
	expect(t, formatted(t, map[string]string{"spec.sa": src}, "spec.sa").Text, `# What this is.

use std::log
use std::uuid

const limit = 3

type Pair(a: int, b: int)

law onlyTypes(p: Pair):
    ensure p == p

pub fn second(x: int) -> int:
    return inner(x)

fn inner(x: int) -> int:
    return deep(x)

fn deep(x: int) -> int:
    return x

pub fn first(x: int) -> int:
    return inner(x)

# Belongs to second.
law both(x: int):
    ensure second(x) == first(x)

law aboutFirst(x: int):
    ensure first(x) == x

fn unused(x: int) -> int:
    return x
`)
}

func TestHelpersThatUseEachOther(t *testing.T) {
	expect(t, formatted(t, map[string]string{"spec.sa": `fn odd(n: int) -> bool:
    return n != 0 and even(n - 1)

fn even(n: int) -> bool:
    return n == 0 or odd(n - 1)

pub fn isEven(n: int) -> bool:
    return even(n)
`}, "spec.sa").Text, `pub fn isEven(n: int) -> bool:
    return even(n)

fn even(n: int) -> bool:
    return n == 0 or odd(n - 1)

fn odd(n: int) -> bool:
    return n != 0 and even(n - 1)
`)
}

// Nothing says which of two lemmas of one name is meant, so what the file has stays in its order.
func TestOrderOfWhatIsThereTwice(t *testing.T) {
	src := `lemma two(n: int):
    ensure n == n
    one(n)

impl twice(n: int) -> int:
    proof:
        two(n)
    return n

lemma one(n: int):
    ensure n == n

lemma three(n: int):
    ensure n == n
    two(n)

lemma two(n: int):
    ensure n == n
    three(n)

lemma one(n: int):
    ensure n  ==  n
    three(n)
`
	spec := "fn twice(n: int) -> int:\n    return n\n"
	expect(t, formatted(t, map[string]string{"spec.sa": spec, "a.sa": src}, "a.sa").Text, strings.ReplaceAll(src, "  ==  ", " == "))
}

func TestOrderOfOtherFilesFollowsSpec(t *testing.T) {
	files := map[string]string{
		"spec.sa": `interface Box:
    fn put(mut self, x: int)
    fn count(self) -> int

fn first(x: int) -> int:
    return x

law firstIsSame(x: int):
    ensure first(x) == x

fn second(x: int) -> int:
    return x
`,
		"code.sa": `lemma alone(x: int):
    ensure x == x
    pass

fn help(x: int) -> int:
    return x

impl second(x: int) -> int:
    return help(x)

lemma more(x: int):
    ensure x == x
    pass

proof firstIsSame(x: int):
    more(x)

impl first(x: int) -> int:
    return help(x)

impl Box:
    fn inner(self) -> int:
        return self.n
    fn count(self) -> int:
        return self.n

    fn put(mut self, x: int):
        self.n += x

    invariant self.n >= 0
    n: int
`,
	}
	f := formatted(t, files, "code.sa")
	expect(t, f.Text, `impl Box:
    n: int

    invariant self.n >= 0

    fn put(mut self, x: int):
        self.n += x

    fn count(self) -> int:
        return self.n

    fn inner(self) -> int:
        return self.n

impl first(x: int) -> int:
    return help(x)

proof firstIsSame(x: int):
    more(x)

lemma more(x: int):
    ensure x == x
    pass

fn help(x: int) -> int:
    return x

impl second(x: int) -> int:
    return help(x)

lemma alone(x: int):
    ensure x == x
    pass
`)
}

func TestMovesSayBothLines(t *testing.T) {
	f := formatted(t, map[string]string{"spec.sa": `law same(x: int):
    ensure first(x) == x

fn first(x: int) -> int:
    return x

fn second(x: int) -> int:
    return x
`}, "spec.sa")
	if want := (Move{"law same", 1, 4, "fn first"}); len(f.Moved) != 1 || f.Moved[0] != want {
		t.Errorf("got %v, want %v", f.Moved, want)
	}
}

func TestComments(t *testing.T) {
	src := `# The head.
#   as it is

use std::log

# A heading.

# Of g.
fn g(x: int) -> int:  # g
    # first
    y = [  # open
        1,  # one
        # above two
        2  # two
        # last
    ]
    if x > 1:
        return 1
        # still in the block
    # before else
    else:
        return y[1]  # else

    # after all

# Of a.
const a = 1  # end of a
type T = A  # why A
    # above B
    | B  # why B
# At the end.
`
	f := formatted(t, map[string]string{"spec.sa": src}, "spec.sa")
	at := func(s string) int {
		if strings.Count(f.Text, s) != 1 {
			t.Errorf("%q is there %d times in\n%s", s, strings.Count(f.Text, s), f.Text)
		}
		return strings.Index(f.Text, s)
	}
	last := -1
	for _, s := range []string{"# The head.\n#   as it is\n\n", "use std::log\n", "# Of a.\nconst a = 1  # end of a\n", "type T = A  # why A\n", "# above B\n", "| B  # why B\n",
		"# A heading.\n\n# Of g.\nfn g(x: int) -> int:  # g\n    # first\n", "[  # open\n", "1,  # one\n", "        # above two\n        2  # two\n", "        # last\n    ]\n",
		"        return 1\n        # still in the block\n", "    # before else\n    else:\n        return y[1]  # else\n", "# after all\n", "\n# At the end.\n"} {
		if i := at(s); i <= last {
			t.Errorf("%q stands too early in\n%s", s, f.Text)
		} else {
			last = i
		}
	}
}

// [spec: formatting/leaves-what-it-cannot-read]
func TestFilesWithErrorsStayAsTheyAre(t *testing.T) {
	good, bad := "fn f(x: int)->int:\n    return x\n", "fn g(:\n"
	out, diags := Module(map[string]string{"spec.sa": good, "code.sa": bad, "more.sa": good})
	if len(out) != 2 || len(diags) != 1 || diags[0].Pos.File != "code.sa" || diags[0].Code != "syntax" {
		t.Errorf("got %d files and %v", len(out), diags)
	}
	// Without spec.sa nobody knows the order of the others.
	out, diags = Module(map[string]string{"spec.sa": bad, "code.sa": good})
	if len(out) != 0 || len(diags) != 1 || diags[0].Pos.File != "spec.sa" {
		t.Errorf("got %d files and %v", len(out), diags)
	}
}

// Names belong to whoever wrote them, also those that the library had before.
// [spec: formatting/changes-nothing-else]
func TestNamesStay(t *testing.T) {
	const src = "use std::math::cmplx\n\nfn f(float2: int, take2: int) -> int:\n    return time.parseRfc3339(cmplx.old(float2)).get(1, take2) + b.split(',')\n"
	if f := formatted(t, map[string]string{"code.sa": src}, "code.sa"); f.Changed() {
		t.Errorf("got:\n%s", f.Text)
	}
	for _, src := range []string{"use std.net.http\n", "fn f(x: float) -> Bytes:\n    return x\n", "fn f(take xs: List[int]):\n    pass\n"} {
		if out, bad := Module(map[string]string{"code.sa": src}); len(out) != 0 || len(bad) != 1 {
			t.Errorf("%q gives %v and %v", src, out, bad)
		}
	}
}

// everyModule gives the files of each directory of the repository that has
// Saru.
func everyModule(t *testing.T) map[string]map[string]string {
	out, n := map[string]map[string]string{}, 0
	for _, root := range []string{"../../std", "../../examples", "../toolchain/testdata"} {
		err := filepath.WalkDir(root, func(name string, _ fs.DirEntry, err error) error {
			if err != nil || filepath.Ext(name) != ".sa" {
				return err
			}
			b, err := os.ReadFile(name)
			dir := filepath.Dir(name)
			if out[dir] == nil {
				out[dir] = map[string]string{}
			}
			out[dir][name] = string(b)
			n++
			return err
		})
		if err != nil {
			t.Fatal(err)
		}
	}
	if n < 100 {
		t.Fatalf("found only %d files", n)
	}
	return out
}

// However a file is written, there is one form of it. The files of the
// repository are written in other ways here: lines are broken where they may
// be, or joined where they are, and spaces are doubled.
func TestEveryFileHasOneForm(t *testing.T) {
	for dir, files := range everyModule(t) {
		t.Run(dir, func(t *testing.T) {
			t.Parallel()
			want := allFormatted(t, files)
			for seed := range uint64(3) {
				r := rand.New(rand.NewPCG(seed, 1))
				other := map[string]string{}
				for name, src := range files {
					other[name] = rewritten(t, r, name, src)
				}
				out, bad := Module(other)
				for _, d := range bad {
					t.Fatalf("seed %d: %v\n%s", seed, d, line(other[d.Pos.File], d.Pos.Line))
				}
				for _, f := range out {
					if want := want[f.Name].Text; f.Text != want {
						n := differs(f.Text, want)
						t.Errorf("seed %d: %s:%d has two forms:\n%s\nand\n%s", seed, f.Name, n, line(f.Text, n), line(want, n))
					}
				}
			}
		})
	}
}

// A file that ends anywhere is read or refused.
func TestFilesThatEndTooEarly(t *testing.T) {
	t.Parallel()
	r := rand.New(rand.NewPCG(1, 1))
	for _, files := range everyModule(t) {
		for name, src := range files {
			for range 20 {
				src := src[:r.IntN(len(src)+1)]
				o, d := frontend.Sketch(name, src)
				if d == nil {
					if o == nil {
						t.Fatalf("%s: neither read nor refused", name)
					}
					o.Tree()
				}
			}
		}
	}
}

// line gives a line of a text with those around it.
func line(text string, n int) string {
	all := strings.Split(text, "\n")
	return strings.Join(all[max(0, n-4):min(len(all), n+3)], "\n")
}

func rewritten(t *testing.T, r *rand.Rand, name, src string) string {
	o, d := frontend.Sketch(name, src)
	if d != nil {
		t.Fatal(d)
	}
	starts := []int{0}
	for i := range len(src) {
		if src[i] == '\n' {
			starts = append(starts, i+1)
		}
	}
	breaks := map[int]bool{}
	for _, b := range o.Brackets {
		for _, at := range b.Breaks {
			breaks[at] = true
		}
	}
	for _, c := range o.Chains {
		for _, at := range c.Breaks {
			breaks[at] = true
		}
	}
	var out strings.Builder
	done := 0
	for i, w := range o.Words {
		at := starts[w.Pos.Line-1] + w.Pos.Col - 1
		gap := src[done:at]
		_, begins := o.Lines[i]
		if !begins && w.Kind != 'e' && !w.Verbatim && strings.Trim(gap, " \n") == "" {
			switch n := r.IntN(6); {
			case n == 0 && breaks[i]:
				gap = "\n" + strings.Repeat(" ", 40+r.IntN(9))
			case n < 3 && strings.Contains(gap, "\n"):
				gap = " "
			case n == 3 && gap == " ":
				gap = "  "
			}
		}
		out.WriteString(gap)
		out.WriteString(w.Text)
		done = at + len(w.Text)
	}
	return out.String() + src[done:]
}
