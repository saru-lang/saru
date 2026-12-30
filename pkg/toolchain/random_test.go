package toolchain

import (
	"errors"
	"fmt"
	"math/rand"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/interp"
	"github.com/saru-lang/saru/pkg/ir"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/std"
)

// The machine code of programs that nobody thought of gives what the interpreter
// gives, with all optimizations and without some of them. PROGRAMS sets how many
// programs are tried and SEED the number of the first one, and with PART=0/4 only
// every fourth of them is. A failure shows the
// program, made as short as it gets, and the optimization it takes. When the
// compiler itself stops, the numbers of the programs at hand are the last ones
// that -v shows.
//
// [spec: building/optimizations-keep-the-meaning]
func TestRandomPrograms(t *testing.T) {
	t.Parallel()
	target := tested(t)
	count, first := 40, 1
	if n, err := strconv.Atoi(os.Getenv("PROGRAMS")); err == nil {
		count = n
	}
	if n, err := strconv.Atoi(os.Getenv("SEED")); err == nil {
		first = n
	}
	of, parts, err := partOf(os.Getenv("PART"))
	if err != nil {
		t.Fatal(err)
	}
	ran, tried := make([]int, count), 0
	t.Run("seed", func(t *testing.T) {
		for i := of; i < count; i += parts {
			tried++
			t.Run(strconv.Itoa(first+i), func(t *testing.T) {
				t.Parallel()
				ran[i] = tryRandom(t, int64(first+i), target)
			})
		}
	})
	total := 0
	for _, n := range ran {
		total += n
	}
	if t.Logf("%d runs of %d programs", total, tried); count >= 40 && total < tried*randomInputs/2 {
		t.Error("most programs leave what the interpreter allows, so the test says little")
	}
}

const (
	randomInputs = 30
	randomSpec   = "fn f(xs: List[int]) -> out: List[int]:\n    ensure len(out) >= 0\n"
	searchedSpec = "fn f(whole: bytes) -> out: List[int]:\n    ensure len(out) >= 0\n"
)

// tryRandom compares one program and says how many inputs it could take.
func tryRandom(t *testing.T, seed int64, target string) (ran int) {
	r := rand.New(rand.NewSource(seed))
	code := randomProgram(r)
	if seed%10 == 0 {
		code = partedProgram(r)
	} else if seed%10 == 5 {
		code = searchedProgram(r)
	} else if seed%5 == 2 {
		code = wideProgram(r)
	} else if seed%10 == 3 {
		code = limitedProgram(r)
	} else if seed%10 == 8 {
		code = rowsProgram(r)
	} else if seed%10 == 4 {
		code = casesProgram(r)
	} else if seed%10 == 6 {
		code = livesProgram(r)
	}
	if r.Intn(2) == 0 {
		code = withGhosts(r, code)
	}
	var some []string
	for _, p := range ir.Passes {
		if r.Intn(2) == 0 {
			some = append(some, p)
		}
	}
	if r.Intn(3) == 0 {
		some = ir.Passes
	}
	var inputs [][]int64
	for range randomInputs {
		xs := make([]int64, []int{r.Intn(4), r.Intn(20), r.Intn(80)}[r.Intn(3)])
		for i := range xs {
			xs[i] = r.Int63n(2*randomMost+1) - randomMost
			switch r.Intn(4) {
			case 0:
				xs[i] = r.Int63n(9) - 2
			case 1:
				xs[i] = pickOf(r, randomLiterals...)
			}
		}
		inputs = append(inputs, xs)
	}
	dir := t.TempDir()
	c, err := compared(code, inputs)
	if err != nil {
		t.Fatalf("seed %d: %v\n%s", seed, err, code)
	}
	c.passes = seed/10%2 == 0 // for half of each kind, since it takes time
	for _, without := range [][]string{nil, some} {
		if without != nil {
			c.spills, c.passes = spilled(seed), false
		}
		n, xs, wrong, err := c.differs(dir, target, without)
		if err != nil {
			t.Fatalf("seed %d: %v\n%s", seed, err, code)
		}
		if ran = max(ran, n); wrong == "" {
			continue
		}
		again := func(code string, without []string) string {
			short, err := compared(code, [][]int64{xs})
			if err != nil {
				return ""
			}
			short.spills = c.spills
			_, _, wrong, err := short.differs(dir, target, without)
			if err != nil {
				return ""
			}
			return wrong
		}
		still := func(code string, without []string) bool { return again(code, without) != "" }
		code = shorter(code, func(code string) bool { return still(code, without) })
		wrong = again(code, without)
		var blamed []string
		for _, p := range ir.Passes {
			if !slices.Contains(without, p) && !still(code, append(slices.Clone(without), p)) {
				blamed = append(blamed, p)
			}
		}
		t.Fatalf("seed %d, spills %d, without %v: %s\nit is right without any one of %v\nf(%v)\n%s", seed, c.spills, without, wrong, blamed, xs, code)
	}
	return ran
}

// comparison is a program with what the interpreter gives for some inputs, or nil for those for
// which the program does what a proof would have ruled out.
type comparison struct {
	prog   *core.Program
	f      *core.Fn
	inputs [][]int64
	wants  []*interp.Value
	file   bool // it takes the bytes of a file, as paged makes it
	spills int  // native.Options.Spills
	// passes says to look after every pass of the compiler too at what each function does.
	passes bool
}

// spilled says for half of the programs that some values get no register. What goes wrong with
// values on the stack otherwise takes a program that needs more registers than there are.
func spilled(seed int64) int { return []int{0, 1, 0, 2, 0, 3}[seed%6] }

func compared(code string, inputs [][]int64) (*comparison, error) {
	spec, file := randomSpec, strings.HasPrefix(code, searchedStart)
	if file {
		spec = searchedSpec
	}
	load := func(code string) (*core.Program, *core.Fn, error) {
		prog, d := frontend.Load(&frontend.Package{Files: map[string]string{"a.sa": code, "spec.sa": spec}, Shown: true}, std.Module)
		if d != nil {
			return nil, nil, fmt.Errorf("%s: %s", d.Pos, d.Message)
		}
		f := prog.Fn("f")
		if f == nil || f.Missing {
			return nil, nil, errors.New("there is no f")
		}
		return prog, f, nil
	}
	prog, f, err := load(haunted.Replace(code))
	if err != nil {
		return nil, err
	}
	told, from := prog, f
	if strings.Contains(code, "«") {
		// The interpreter takes no types with ghosts, and does the same without them.
		if told, from, err = load(ghosts.ReplaceAllString(code, "")); err != nil {
			return nil, err
		}
	}
	// Making the machine code takes what only proofs know out of the program, and the
	// interpreter has to do without that by itself, as it does for constants.
	wants := make([]*interp.Value, len(inputs))
	for i, xs := range inputs {
		in := interp.ListValue(xs...)
		if file {
			in = interp.TextValue(string(paged(xs, 200)))
		}
		if v, err := interp.Run(told, from, []*interp.Value{in}); err == nil {
			wants[i] = v
		}
	}
	return &comparison{prog: prog, f: f, inputs: inputs, wants: wants, file: file}, nil
}

// differs does it for a program that is loaded for it alone.
func differs(dir, code, target string, without []string, inputs [][]int64) (ran int, at []int64, wrong string, err error) {
	c, err := compared(code, inputs)
	if err != nil {
		return 0, nil, "", err
	}
	return c.differs(dir, target, without)
}

// passFault keeps the first thing that a pass of the compiler changed in what a function does.
type passFault struct {
	sync.Mutex
	err error
}

func (p *passFault) found(err error) {
	p.Lock()
	defer p.Unlock()
	if p.err == nil {
		p.err = err
	}
}

// differs runs the program on the inputs and says how the first wrong result differs from what
// the interpreter gives.
func (c *comparison) differs(dir, target string, without []string) (ran int, at []int64, wrong string, err error) {
	opts := native.Options{CheckMemory: true, Target: target, Without: without, Spills: c.spills}
	var pass passFault
	if c.passes {
		opts.Wrong = pass.found
	}
	made, err := executable(c.prog, c.f, opts)
	if err != nil {
		return 0, nil, "", err
	}
	if pass.err != nil {
		return 1, nil, pass.err.Error(), nil
	}
	exe := filepath.Join(dir, "f")
	if err := install(exe, made); err != nil {
		return 0, nil, "", err
	}
	for i, xs := range c.inputs {
		want := c.wants[i]
		if want == nil {
			continue
		}
		ran++
		var args, parts []string
		for _, x := range xs {
			args = append(args, fmt.Sprint(x))
		}
		if c.file {
			args = []string{filepath.Join(dir, "whole")}
			if err := os.WriteFile(args[0], paged(xs, 1<<14), 0o644); err != nil {
				return ran, nil, "", err
			}
		}
		for _, p := range want.Parts {
			parts = append(parts, p.String())
		}
		out, err := starting.run(false, exe, args...)
		got := strings.TrimSpace(out)
		if got != strings.Join(parts, " ") || err != nil {
			return ran, xs, fmt.Sprintf("the machine code gives %q, %v, and the interpreter %q", got, err, strings.Join(parts, " ")), nil
		}
	}
	return ran, nil, "", nil
}

// shorter drops lines, each with those that are indented below it, for as long as
// the program stays wrong. It has half a minute, which is enough on Linux.
func shorter(code string, wrong func(string) bool) string {
	lines := strings.Split(strings.TrimSuffix(code, "\n"), "\n")
	until := time.Now().Add(30 * time.Second)
	depth := func(s string) int { return len(s) - len(strings.TrimLeft(s, " ")) }
	for changed := true; changed && time.Now().Before(until); {
		changed = false
		for i := len(lines) - 1; i >= 0; i-- {
			if time.Now().After(until) {
				break
			}
			end := i + 1
			for end < len(lines) && depth(lines[end]) > depth(lines[i]) {
				end++
			}
			less := slices.Delete(slices.Clone(lines), i, end)
			if wrong(strings.Join(less, "\n") + "\n") {
				lines, changed = less, true
				continue
			}
			// What stands in a block may do without the line above it.
			if end > i+1 {
				var in []string
				for _, l := range lines[i+1 : end] {
					in = append(in, strings.TrimPrefix(l, "    "))
				}
				if less = slices.Replace(slices.Clone(lines), i, end, in...); wrong(strings.Join(less, "\n") + "\n") {
					lines, changed = less, true
				}
			}
		}
	}
	return strings.Join(lines, "\n") + "\n"
}

// The numbers of a random program. An expression knows between which two its value
// is, so that nothing overflows.
const (
	randomMost = 1000
	randomWord = "0x10000000000000000"
)

var randomLiterals = []int64{0, 1, 2, 3, 7, 8, 10, 16, 31, 32, 48, 57, 64, 97, 100, 255, 256, 999}

type number struct {
	text      string
	low, high int64
}

type variable struct {
	name    string
	kind    string // a type of randomKinds
	mutable bool
	// Of numbers, and of the length of the lists that an index is in.
	low, high int64
	in        string
}

type routine struct {
	name   string
	takes  []string
	gives  string
	mutate bool // its first parameter is one that it changes
}

// randomTexts and randomLetters have characters of 1 to 4 bytes.
var (
	randomTexts   = []string{`""`, `"a"`, `"desc"`, `"é"`, `"漢é"`, `"a😀b,漢"`, `"\x7f\xc2\x80"`}
	randomLetters = []string{`'a'`, `','`, `'é'`, `'漢'`, `'😀'`}
)

var randomKinds = []string{"int", "int", "int", "bool", "List[int]", "bytes", "bytes", "string", "string", "Shape", "Shape", "Point", "Turn", "Scene",
	"Item", "Option[int]", "List[Item]", "List[Item]", "List[Cell]", "List[Cell]", "List[Point]", "List[string]"}

// randomRecords has the fields of the types that lists of records have.
var randomRecords = map[string][]variable{
	"Item":  {{name: "n", kind: "int"}, {name: "keys", kind: "List[int]"}, {name: "more", kind: "List[int]"}},
	"Cell":  {{name: "s", kind: "string"}, {name: "of", kind: "Option[bytes]"}, {name: "k", kind: "Option[int]"}},
	"Point": {{name: "x", kind: "int"}, {name: "y", kind: "int"}, {name: "on", kind: "bool"}},
}

// partsAt gives what is behind a name, such as v1 or v2[0], as variables of their
// own, so that everything that is done with a variable is done with them too.
func partsAt(name, kind string, mutable bool) []variable {
	fields, ok := randomRecords[kind]
	if !ok {
		return []variable{{name: name, kind: kind, mutable: mutable, low: -randomMost, high: randomMost}}
	}
	var out []variable
	for _, f := range fields {
		out = append(out, variable{name: name + "." + f.name, kind: f.kind, mutable: mutable, low: -randomMost, high: randomMost})
	}
	return out
}

// ownerOf is the variable that a part belongs to.
func ownerOf(name string) string {
	if at := strings.IndexAny(name, ".["); at >= 0 {
		return name[:at]
	}
	return name
}

// elementOf gives the kind of the elements of a list other than List[int], or "".
func elementOf(kind string) string {
	if of, ok := strings.CutPrefix(kind, "List["); ok && kind != "List[int]" {
		return strings.TrimSuffix(of, "]")
	}
	return ""
}

// without gives the variables where nothing changes what belongs to the owner of
// name, because a loop or a match looks at it.
func (g *random) without(name string) (out []variable) {
	for _, v := range g.vars {
		v.mutable = v.mutable && ownerOf(v.name) != ownerOf(name)
		out = append(out, v)
	}
	return out
}

type random struct {
	*rand.Rand
	strings.Builder
	names    int
	vars     []variable
	routines []routine
	gives    string
	loops    int
	budget   int
	nameless bool // a function without a name is being written, which copies nothing
}

// randomProgram writes small functions, each of which may call those before it.
// They have what the optimizations look for: tests that come again, choices,
// matches, loops over lists and bytes, loops of a few rounds, and words.
func randomProgram(r *rand.Rand) string {
	g := &random{Rand: r}
	g.WriteString(`type Point(x: int, y: int, on: bool) implements Clone
type Size(n: int, m: int) implements Clone, Ordered, Minus, Negative, Plus, Times:
    fn plus(self, b: Size) -> Size:
        return Size((self.n + b.n) % 1001, self.m + b.m)
    fn plus(self, p: Point) -> Point:
        return Point((self.n + p.x) % 1001, (self.m + p.y) % 1001, not p.on)
    fn minus(self, b: Size) -> Size:
        return Size((self.n - b.n) % 1001, self.m - b.m)
    fn times(self, k: int) -> Size:
        return Size((self.n * (k % 1001)) % 1001, self.m)
    fn negative(self) -> Size:
        return Size(-self.n, -self.m)
    fn before(self, b: Size) -> bool:
        return self.n < b.n or self.n == b.n and self.m < b.m
    proof oneWay(self, b: Size):
        pass
    proof leadsOn(self, b: Size, c: Size):
        pass
    proof decides(self, b: Size):
        pass
type Item(n: int, keys: List[int], more: List[int]) implements Clone
type Cell(s: string, of: Option[bytes], k: Option[int]) implements Clone
type Shape = Dot | Line(a: int, b: int) | Box(p: Point, n: int) | Many(of: List[int]) implements Clone
type Turn = fn(int) -> int
const table = [3, 1, 4, 1, 5, 926, 535, -8]
const words: List[bytes] = ["key", "", "desc", "a constant that is a little longer than the others"]
const shapes = [Box(Point(1, 2, true), 3), Many(table), Line(7, -7), Dot, Many([])]
const turns: List[Turn] = [bump, fn(n) = (n * 3) % 1001]
const scenes: List[Scene] = [Leaf(4), Group([Leaf(2), Lit(bump, table)], bump)]
fn moved(n: int, by: int = 3, of: List[int] = table, s: Shape = Line(1, 2)) -> int:
    return (n + by + len(of) + (s.a if s is Line else 0)) % 1001
interface Scene:
    fn seen(self, n: int) -> int
type Leaf(n: int) implements Clone, Scene:
    fn seen(self, n: int) -> int:
        return (self.n - n) % 1001
type Lit(run: Turn, keys: List[int]) implements Scene:
    fn seen(self, n: int) -> int:
        return self.run(at(self.keys, n))
type Group(of: List[Scene], last: Turn) implements Scene:
    fn seen(self, n: int) -> int:
        decreases size(self)
        return self.last(seenIn(self.of, len(self.of), n))

fn at(xs: List[int], i: int) -> int:
    if i < 0 or i >= len(xs):
        return 0
    return xs[i]
fn byteAt(xs: bytes, i: int) -> int:
    return xs[i] if 0 <= i < len(xs) else -1
fn seenIn(ss: List[Scene], k: int, n: int) -> int:
    decreases size(ss), k
    if k <= 0 or k > len(ss):
        return 0
    return (seenIn(ss, k - 1, n) * 3 + ss[k - 1].seen(n)) % 1001
fn seenLast(ss: List[Scene], n: int) -> int:
    mut out = 0
    for s in ss:
        out = s.seen(out - n)
    return out
fn bump(n: int) -> int:
    return (n + 1) % 1001
fn reader(move xs: List[int], move s: bytes, k: int) -> Turn:
    return fn(n) = (at(xs, n % 8) + byteAt(s, n) * k) % 1001
fn then(move f: Turn, move g: Turn) -> Turn:
    return fn(n) = g(f(n))
fn small(w: u64) -> int:
    return w % 1001
fn word(n: int) -> u64:
    return n + 1000
fn turned(w: u64, n: int) -> u64:
    return w >> n | (w << 64 - n) % ` + randomWord + `
fn keyIf(on: bool) -> bytes:
    if on:
        return "key".clone()
    return "desc".clone()
fn ints(move xs: List[int]) -> List[int]:
    return xs
fn raw(move s: bytes) -> bytes:
    return s
fn orElse(o: Option[int], n: int) -> int:
    match o:
        case Some(k): return k
        case None: return n
fn sizeOf(o: Option[bytes]) -> int:
    return len(o.value) if o is Some else -1
fn wide(n: int, k: int) -> int:
    if n > 990:
        return 9223372036854775807
    if n < -990:
        return -9223372036854775807 - 1
    by = [1, 1000, 12345678, 9007199254740993]
    return n * by[k % 4] + k
` + limited() + `fn textOr(s: bytes) -> string:
    match string.from(s.clone()):
        case Some(t): return t
        case None: return "漢!".clone()
fn half(n: int) -> int:
    return (n >> 7 | (n << 25) % 0x100000000) % 0x100000000
`)
	for i := range 2 + g.Intn(4) {
		f := routine{name: fmt.Sprintf("g%d", i), gives: pickOf(g, "int", "bool", "bool", "List[int]", "Shape", "Point", "Turn", "Scene", "(int, List[int])", "string", "(bytes, bool)", "(Shape, int, bytes)", "Item", "List[Item]", "List[Cell]", "Option[int]"), mutate: g.Intn(5) == 0}
		if f.mutate = f.mutate && i > 0; f.mutate {
			f.takes, f.gives = []string{pickOf(g, "List[int]", "List[Item]", "List[Cell]")}, ""
		}
		for range 1 + g.Intn(3) {
			f.takes = append(f.takes, pickOf(g, randomKinds...))
		}
		if i == 0 {
			f.gives = "bool"
			f.takes = append(f.takes, "bytes", "bytes")
		}
		g.vars = nil
		var params []string
		for k, kind := range f.takes {
			v := variable{name: g.named(kind), kind: kind, low: -randomMost, high: randomMost}
			change := ""
			if v.mutable = f.mutate && k == 0; v.mutable {
				change = "mut "
			}
			g.vars = append(g.vars, v)
			params = append(params, change+v.name+": "+kind)
		}
		arrow := " -> " + f.gives
		if f.gives == "" {
			arrow = ""
		}
		fmt.Fprintf(g, "fn %s(%s)%s:\n", f.name, strings.Join(params, ", "), arrow)
		g.gives, g.budget = f.gives, 2+g.Intn(8)
		done := false
		if f.gives != "" && g.Intn(2) == 0 {
			done = g.brief()
		} else {
			g.block(1)
		}
		if f.gives == "" {
			g.line(1, "return")
		} else if !done {
			g.answer(1)
		}
		g.routines = append(g.routines, f)
	}
	g.WriteString("\nimpl f(xs: List[int]) -> List[int]:\n")
	g.vars = []variable{{name: "xs", kind: "List[int]"}}
	g.gives, g.budget = "", 6+g.Intn(14)
	g.line(1, "mut out: List[int] = []")
	for _, kind := range []string{"Shape", "Shape", "bytes", "string", "Point", "Turn", "Scene", "List[Item]", "List[Cell]"} {
		g.declare(1, kind)
	}
	for i := range 3 {
		v := variable{name: g.fresh(), kind: "int", low: -randomMost, high: randomMost}
		g.line(1, fmt.Sprintf("%s = at(xs, %d)", v.name, i))
		g.vars = append(g.vars, v)
	}
	for range 3 {
		g.ask(1)
	}
	g.block(1)
	for _, v := range g.vars {
		g.show(1, v)
	}
	g.line(1, "return out")
	return readAll(g.String())
}

// readAll lets something read every name, as the language asks for.
func readAll(code string) string {
	for {
		_, bad := frontend.Sketch("a.sa", code)
		if bad == nil || bad.Code != "unread" {
			return code
		}
		lines := strings.Split(code, "\n")
		at, col := bad.Pos.Line-1, bad.Pos.Col-1
		line := lines[at]
		name := regexp.MustCompile(`^\w+`).FindString(line[col:])
		start := strings.TrimLeft(line, " ")
		if strings.HasPrefix(start, "for ") || strings.HasPrefix(start, "case ") || strings.HasSuffix(line, ".pop()") {
			// Each side of a | has the name.
			lines[at] = line[:col] + regexp.MustCompile(`\b`+name+`\b`).ReplaceAllString(line[col:], "_")
		} else {
			lines = slices.Insert(lines, at+1, line[:len(line)-len(start)]+"_ = "+readOf(name))
		}
		code = strings.Join(lines, "\n")
	}
}

// readOf reads a variable. Values with functions in them cannot be compared.
func readOf(name string) string {
	switch name[0] {
	case 't':
		return name + "(1)"
	case 's':
		return name + ".seen(1)"
	}
	return name + " == " + name
}

// brief writes the start of a function that is short enough to become a part of
// its callers: some ways out, one of which may look into a value. It says whether
// these are all.
func (g *random) brief() bool {
	g.budget = 0
	if g.Intn(3) > 0 {
		g.line(1, "if "+g.truth(1)+":")
		g.line(2, "return "+g.plain())
	}
	if s, ok := g.some("Shape", false); ok {
		a, b := g.fresh(), g.fresh()
		known := len(g.vars)
		g.vars = append(g.vars, variable{name: a, kind: "int", low: -randomMost, high: randomMost}, variable{name: b, kind: "int", low: -randomMost, high: randomMost})
		g.line(1, "match "+s.name+":")
		g.line(2, "case Line("+a+", "+b+"):")
		g.answer(3)
		g.vars = g.vars[:known]
		g.line(2, "case _:")
		if g.Intn(2) == 0 {
			g.line(3, "return "+g.plain())
			return true
		}
		g.line(3, "pass")
	}
	return false
}

// plain gives a value that takes no time, which for a truth is one that the code
// knows.
func (g *random) plain() string {
	if g.gives == "bool" {
		return pickOf(g, "true", "false")
	}
	return g.value(g.gives, 0)
}

// answer returns a value, often after it has made a text that has to be freed
// between the choice of the value and the end of the function.
func (g *random) answer(depth int) {
	from, ok := g.some("bytes", false)
	if !ok || g.Intn(3) == 0 {
		g.line(depth, "return "+g.value(g.gives, 2))
		return
	}
	known := len(g.vars)
	v := variable{name: g.fresh(), kind: "bytes"}
	g.line(depth, v.name+" = "+from.name+".clone()")
	g.vars = append(g.vars, v)
	if g.gives == "bool" {
		others := []string{`"key"`}
		for _, w := range g.vars {
			if w.kind == "bytes" && w.name != v.name && w.name != from.name {
				others = append(others, w.name)
			}
		}
		other := others[len(others)-1]
		g.line(depth, "return "+v.name+pickOf(g, " == ", " != ")+other)
	} else {
		g.line(depth, "return "+g.value(g.gives, 2))
	}
	g.vars = g.vars[:known]
}

func pickOf[T any](g interface{ Intn(int) int }, xs ...T) T { return xs[g.Intn(len(xs))] }

func (g *random) fresh() string { g.names++; return fmt.Sprintf("v%d", g.names) }

// named gives a new name that tells the kinds apart which readOf does.
func (g *random) named(kind string) string {
	switch name := g.fresh(); kind {
	case "Turn":
		return "t" + name[1:]
	case "Scene":
		return "s" + name[1:]
	default:
		return name
	}
}

func (g *random) line(depth int, s string) {
	g.WriteString(strings.Repeat("    ", depth) + s + "\n")
}

// show adds what a variable holds to the result.
func (g *random) show(depth int, v variable) {
	if of := elementOf(v.kind); of != "" {
		i := g.fresh()
		g.line(depth, "out.push(len("+v.name+"))")
		g.line(depth, "for "+i+" in range(len("+v.name+")):")
		for _, p := range partsAt(v.name+"["+i+"]", of, false) {
			g.show(depth+1, p)
		}
		return
	}
	if v.kind == "Item" {
		for _, p := range partsAt(v.name, v.kind, false) {
			g.show(depth, p)
		}
		return
	}
	switch v.kind {
	case "int":
		g.line(depth, "out.push("+v.name+")")
	case "bool":
		g.line(depth, "out.push(1 if "+v.name+" else 0)")
	case "u64":
		g.line(depth, "out.push(small("+v.name+"))")
	case "List[int]":
		g.line(depth, "out.append("+v.name+")")
	case "bytes":
		i := g.fresh()
		g.line(depth, "for "+i+" in range(len("+v.name+")):")
		g.line(depth+1, "out.push("+v.name+"["+i+"])")
	case "string":
		c := g.fresh()
		g.line(depth, "for "+c+" in "+v.name+":")
		g.line(depth+1, "out.push("+c+".code)")
		g.line(depth, "out.push("+v.name+".countBytes())")
	case "Option[int]":
		g.line(depth, "out.push(orElse("+v.name+", -1001))")
	case "Option[bytes]":
		g.line(depth, "out.push(sizeOf("+v.name+"))")
	case "Turn":
		g.line(depth, "out.push("+v.name+"("+fmt.Sprint(g.Intn(9))+"))")
	case "Scene":
		g.line(depth, "out.push("+v.name+".seen("+fmt.Sprint(g.Intn(9))+"))")
		all := g.fresh()
		g.line(depth, all+": List[Scene] = ["+g.value("Scene", 0)+", "+g.value("Scene", 1)+"]")
		g.line(depth, "out.push(seenLast("+all+", "+fmt.Sprint(g.Intn(9))+"))")
	case "Point":
		g.line(depth, "out.push("+v.name+".x - "+v.name+".y)")
		g.line(depth, "out.push(1 if "+v.name+".on else 0)")
	case "Shape":
		a, b := g.fresh(), g.fresh()
		g.line(depth, "match "+v.name+":")
		g.line(depth+1, "case Dot:")
		g.line(depth+2, "out.push(7)")
		g.line(depth+1, "case Line("+a+", "+b+"):")
		g.line(depth+2, "out.push("+a+" - "+b+")")
		g.line(depth+1, "case Box("+a+", "+b+"):")
		g.line(depth+2, "out.push("+a+".y + "+b+")")
		g.line(depth+1, "case Many("+a+"):")
		g.line(depth+2, "out.append("+a+")")
	}
}

func (g *random) block(depth int) {
	known := len(g.vars)
	for n := 1 + g.Intn(4); n > 0 && g.budget > 0 || depth == 1 && g.budget > 0; n-- {
		g.budget--
		g.statement(depth)
	}
	if depth > 1 {
		g.line(depth, "pass")
		g.vars = g.vars[:known]
	}
}

// some gives a variable of a kind, or false.
func (g *random) some(kind string, mutable bool) (variable, bool) {
	var fit []variable
	for _, v := range g.vars {
		if v.kind == kind && (v.mutable || !mutable) {
			fit = append(fit, v)
		}
	}
	if len(fit) == 0 {
		return variable{}, false
	}
	return pickOf(g, fit...), true
}

func (g *random) statement(depth int) {
	switch k := g.Intn(34); {
	case k == 33 && depth < 5:
		g.beside(depth)
	case k >= 31:
		g.leaves(depth)
	case k >= 28 && g.loops < 2 && depth < 5:
		g.records(depth)
	case k >= 25 && depth < 5:
		g.ranges(depth)
	case k >= 23:
		g.apart(depth)
	case k == 22 && depth < 5:
		g.chosen(depth)
	case k >= 20 && depth < 5:
		g.ask(depth)
	case k < 4:
		g.declare(depth, append([]string{"u64"}, randomKinds...)...)
	case k < 9:
		g.change(depth)
	case k < 13 && depth < 5:
		g.line(depth, "if "+g.truth(2)+":")
		g.block(depth + 1)
		if g.Intn(3) == 0 {
			g.line(depth, "elif "+g.truth(2)+":")
			g.block(depth + 1)
		}
		if g.Intn(2) == 0 {
			g.line(depth, "else:")
			g.block(depth + 1)
		}
	case k < 17 && g.loops < 2:
		g.loops++
		g.loop(depth)
		g.loops--
	case k < 18 && depth < 5:
		if s, ok := g.some("Shape", false); ok {
			g.match(depth, s)
			return
		}
		g.declare(depth, append([]string{"u64"}, randomKinds...)...)
	case k == 18 && depth > 1 && g.loops > 0:
		g.line(depth, "if "+g.truth(1)+":")
		g.line(depth+1, pickOf(g, "break", "continue"))
	case k == 19 && depth > 1 && g.gives != "":
		g.line(depth, "if "+g.truth(1)+":")
		g.line(depth+1, "return "+g.value(g.gives, 1))
	default:
		g.change(depth)
	}
}

// leaves takes a record apart: some of its fields move to variables, one after the
// other, or into a record that is like it, or a pattern names them.
func (g *random) leaves(depth int) {
	if depth < 5 && g.Intn(2) == 0 {
		g.drawn(depth)
		return
	}
	of := variable{name: g.fresh(), kind: pickOf(g, "Item", "Cell"), mutable: true}
	g.line(depth, "mut "+of.name+": "+of.kind+" = "+g.value(of.kind, 1))
	g.touch(depth, partsAt(of.name, of.kind, true))
	fields := randomRecords[of.kind]
	if g.Intn(2) == 0 {
		f := pickOf(g, fields...)
		like := variable{name: g.fresh(), kind: of.kind}
		g.line(depth, like.name+" = "+of.name+".with("+f.name+" = "+g.value(f.kind, 1)+")")
		g.vars = append(g.vars, partsAt(like.name, like.kind, false)...)
		return
	}
	all := g.vars
	for _, i := range g.Perm(len(fields))[:1+g.Intn(len(fields))] {
		f := fields[i]
		v := variable{name: g.fresh(), kind: f.kind, mutable: g.Intn(2) == 0, low: -randomMost, high: randomMost}
		change := ""
		if v.mutable {
			change = "mut "
		}
		g.line(depth, change+v.name+": "+v.kind+" = "+of.name+"."+f.name)
		all = append(all, v)
	}
	g.vars = all
}

// drawn has a pattern name the fields of a record, looking at them or moving them.
func (g *random) drawn(depth int) {
	of := variable{name: g.fresh(), kind: pickOf(g, "Item", "Cell", "Point")}
	g.line(depth, of.name+": "+of.kind+" = "+g.value(of.kind, 1))
	x := variable{name: g.fresh(), kind: "int", high: randomMost, mutable: true}
	g.line(depth, "mut "+x.name+" = 0")
	vars := g.vars
	defer func() { g.vars = append(vars, x) }()
	var names []string
	var made []variable
	for _, f := range randomRecords[of.kind] {
		if names = append(names, "_"); g.Intn(4) > 0 {
			v := variable{name: g.fresh(), kind: f.kind, low: -randomMost, high: randomMost}
			names[len(names)-1], made = v.name, append(made, v)
		}
	}
	g.line(depth, "match "+pickOf(g, "", "move ")+of.name+":")
	g.line(depth+1, "case "+of.kind+"("+strings.Join(names, ", ")+"):")
	for _, v := range made {
		g.line(depth+2, fmt.Sprintf("%s = (%s * 7 + %s) %% 1001", x.name, x.name, g.measure(v)))
	}
	g.vars = append(slices.Clone(vars), made...)
	g.block(depth + 2)
}

// beside matches two values that stand beside each other.
func (g *random) beside(depth int) {
	s, ok := g.some("Shape", false)
	t, more := g.some("Option[int]", false)
	if !ok || !more {
		g.change(depth)
		return
	}
	vars := g.vars
	defer func() { g.vars = vars }()
	a, b := g.fresh(), g.fresh()
	one := func(head string, names ...string) {
		if g.Intn(4) == 0 && head != "_" {
			return
		}
		g.vars = nil
		for _, v := range vars {
			v.mutable = v.mutable && v.name != s.name && v.name != t.name
			g.vars = append(g.vars, v)
		}
		for _, n := range names {
			g.vars = append(g.vars, variable{name: n, kind: "int", low: -randomMost, high: randomMost})
		}
		g.line(depth+1, "case "+head+":")
		g.block(depth + 2)
	}
	g.line(depth, "match ("+s.name+", "+t.name+"):")
	one("(Line("+a+", _), Some("+b+"))", a, b)
	one("(Many(_), None) | (Dot, Some(3))")
	one("(Box(Point("+a+", _, _), _), "+pickOf(g, "None", "_")+")", a)
	one("(_, Some("+b+")) if "+b+" > "+fmt.Sprint(g.Intn(9)), b)
	one("_")
}

// partsOf gives the kinds of several values that stand together, or nil.
func partsOf(kind string) []string {
	if kind == "" || kind[0] != '(' {
		return nil
	}
	return strings.Split(strings.Trim(kind, "()"), ", ")
}

// apart names each of several values that a function gives, or that stand together
// for no more than that. Some go to variables that are there.
func (g *random) apart(depth int) {
	kind := pickOf(g, "(int, List[int])", "(bytes, bool)", "(Shape, int, bytes)", "(int, int)")
	value := g.value(kind, 2)
	var to []string
	var made []variable
	for _, k := range partsOf(kind) {
		old, ok := g.some(k, true)
		if ok = ok && old.in == "" && ownerOf(old.name) == old.name && !slices.Contains(to, old.name) && (k != "int" || old.low == -randomMost && old.high == randomMost); ok && g.Intn(2) == 0 {
			to = append(to, old.name)
			continue
		}
		if g.Intn(6) == 0 {
			to = append(to, "_")
			continue
		}
		v := variable{name: g.named(k), kind: k, mutable: g.Intn(2) == 0, low: -randomMost, high: randomMost}
		made = append(made, v)
		if v.mutable {
			to = append(to, "mut "+v.name)
		} else {
			to = append(to, v.name)
		}
	}
	g.line(depth, strings.Join(to, ", ")+" = "+value)
	g.vars = append(g.vars, made...)
}

// chosen takes a value from a match, where a case may leave the function.
func (g *random) chosen(depth int) {
	s, ok := g.some("Shape", false)
	if !ok {
		g.change(depth)
		return
	}
	v := variable{name: g.fresh(), kind: pickOf(g, "int", "bool", "List[int]", "bytes"), low: -randomMost, high: randomMost}
	leaves := func() string {
		if g.gives != "" && g.Intn(2) == 0 {
			return "return " + g.value(g.gives, 1)
		}
		return g.value(v.kind, 1)
	}
	a := g.fresh()
	g.line(depth, v.name+": "+v.kind+" = match "+s.name+":")
	g.line(depth+1, fmt.Sprintf("case Line(%d | %d, _): %s", g.Intn(3), 3+g.Intn(3), leaves()))
	g.line(depth+1, "case Line("+a+", _) if "+a+pickOf(g, " < ", " == ")+fmt.Sprint(pickOf(g, randomLiterals...))+": "+leaves())
	g.line(depth+1, "case Dot:")
	g.line(depth+2, leaves())
	g.line(depth+1, "case _: "+g.value(v.kind, 1))
	g.line(depth, "_ = "+readOf(v.name))
	g.vars = append(g.vars, v)
}

// ask calls one function several times for different things, as a reader of text
// asks for one word after another.
func (g *random) ask(depth int) {
	var fit []routine
	for _, f := range g.routines {
		if f.gives == "bool" {
			fit = append(fit, f)
		}
	}
	if len(fit) == 0 {
		g.change(depth)
		return
	}
	f := pickOf(g, fit...)
	call := func() string {
		args := g.arguments(f.takes, "")
		if args == nil {
			return g.truth(1)
		}
		return f.name + "(" + strings.Join(args, ", ") + ")"
	}
	join := func() string { return call() + pickOf(g, " and ", " or ") + call() }
	// What it is asked depends on the input.
	all := g.vars
	if slices.Contains(f.takes, "bytes") {
		g.vars = slices.DeleteFunc(slices.Clone(all), func(v variable) bool { return v.kind == "bytes" })
		for range 3 {
			v := variable{name: g.fresh(), kind: "bytes"}
			g.line(depth, v.name+" = keyIf("+g.compare(0)+")")
			g.vars = append(g.vars, v)
		}
	}
	// The result says which way was taken.
	way := variable{name: g.fresh(), kind: "int", high: 9}
	g.line(depth, "mut "+way.name+" = 0")
	g.vars = append(g.vars, way)
	known := len(g.vars)
	g.line(depth, "if "+join()+":")
	g.line(depth+1, way.name+" = 1")
	v := variable{name: g.fresh(), kind: "bool"}
	g.line(depth+1, v.name+" = "+call())
	g.vars = append(g.vars, v)
	g.line(depth+1, "if "+v.name+pickOf(g, " and ", " or ")+call()+":")
	g.line(depth+2, way.name+" = 2")
	g.block(depth + 2)
	g.vars = g.vars[:known]
	g.line(depth, "elif "+call()+":")
	g.line(depth+1, way.name+" = 3")
	g.block(depth + 1)
	g.vars = append(all, way)
}

func (g *random) declare(depth int, kinds ...string) {
	v := variable{kind: pickOf(g, kinds...), mutable: g.Intn(3) > 0, low: -randomMost, high: randomMost}
	v.name = g.named(v.kind)
	of := g.value(v.kind, 3)
	if v.kind == "int" && g.Intn(3) == 0 {
		n := g.number(3)
		of, v.low, v.high = n.text, n.low, n.high
	}
	change := ""
	if v.mutable {
		change = "mut "
	}
	g.line(depth, change+v.name+": "+v.kind+" = "+of)
	g.vars = append(g.vars, v)
}

func (g *random) change(depth int) {
	var fit []variable
	for _, v := range g.vars {
		if v.mutable {
			fit = append(fit, v)
		}
	}
	if len(fit) == 0 {
		g.declare(depth, append([]string{"u64"}, randomKinds...)...)
		return
	}
	g.changeOf(depth, pickOf(g, fit...))
}

func (g *random) changeOf(depth int, v variable) {
	if elementOf(v.kind) != "" {
		g.element(depth, v, true)
		return
	}
	if v.kind == "Item" && g.Intn(3) > 0 {
		g.changeOf(depth, pickOf(g, partsAt(v.name, v.kind, true)...))
		return
	}
	if v.kind == "List[int]" || v.kind == "bytes" {
		kind, room := "int", "120"
		if v.kind == "bytes" {
			kind = "u8"
		}
		if g.changing(depth, v) {
			return
		}
		switch g.Intn(8) {
		case 6:
			g.line(depth, v.name+" = "+g.value(v.kind, 1))
		case 7:
			// It moves here from another place, which may be next to this one.
			from, ok := g.some(v.kind, true)
			if !ok || from.name == v.name || from.kind != v.kind {
				g.line(depth, v.name+".clear()")
				return
			}
			g.line(depth, v.name+" = "+from.name+".replace([])")
		case 0, 1:
			g.line(depth, "if len("+v.name+") < "+room+":")
			g.line(depth+1, v.name+".push("+g.value(kind, 2)+")")
		case 2:
			if n := g.Intn(4); g.Intn(2) == 0 {
				g.line(depth, fmt.Sprintf("if len(%s) >= %d:", v.name, n))
				g.line(depth+1, fmt.Sprintf("%s.truncate(%d)", v.name, n))
				return
			}
			g.line(depth, "if len("+v.name+") > 0:")
			n := g.fresh()
			g.line(depth+1, n+" = "+v.name+".pop()")
		case 3:
			i := g.number(2)
			g.line(depth, "if 0 <= "+i.text+" < len("+v.name+"):")
			g.line(depth+1, v.name+"["+i.text+"] = "+g.value(kind, 2))
		case 4:
			g.line(depth, "if len("+v.name+") > 3:")
			g.line(depth+1, fmt.Sprintf("%s.swap(%d, %d)", v.name, g.Intn(4), g.Intn(4)))
		case 5:
			i := g.fresh()
			g.line(depth, "for "+i+" in range(len("+v.name+")):")
			known := len(g.vars)
			g.vars = append(g.vars, variable{name: i, kind: "int", low: 0, high: 200, in: v.name})
			g.line(depth+1, v.name+"["+i+"] = "+g.value(kind, 3))
			g.vars = g.vars[:known]
		}
		return
	}
	if v.kind == "string" && g.Intn(4) > 0 {
		g.line(depth, "if "+v.name+".countBytes() < 120:")
		switch g.Intn(3) {
		case 0:
			g.line(depth+1, v.name+".append("+pickOf(g, randomTexts...)+")")
		case 1:
			g.line(depth+1, v.name+".push("+pickOf(g, randomLetters...)+")")
		default:
			g.line(depth+1, v.name+".appendInt("+g.value("int", 1)+")")
		}
		return
	}
	if v.kind == "Point" && g.Intn(2) == 0 {
		g.line(depth, v.name+"."+pickOf(g, "x", "y")+" = "+g.value("int", 2))
		return
	}
	if v.kind == "int" {
		g.line(depth, v.name+" = "+g.within(g.number(3), v.low, v.high))
		return
	}
	g.line(depth, v.name+" = "+g.value(v.kind, 2))
}

// partedProgram has nothing but the loops of parted, and shows the list after each. Within a
// larger program too little of what they do reaches the result.
func partedProgram(r *rand.Rand) string {
	g := &random{Rand: r}
	g.line(0, "impl f(xs: List[int]) -> List[int]:")
	g.line(1, "mut out: List[int] = []")
	const loops = 6
	for i := range loops {
		g.line(1, "for first in range(4):")
		g.line(2, "mut ys = xs.clone()")
		g.line(2, fmt.Sprintf("parted%d(mut ys, first)", i))
		g.line(2, "out.append(ys)")
		g.line(2, "mut bs: bytes = []")
		g.line(2, "for x in xs:")
		g.line(3, "bs.push(x & 7)")
		g.line(2, fmt.Sprintf("partedBytes%d(mut bs, first)", i))
		g.line(2, "for b in bs:")
		g.line(3, "out.push(b)")
	}
	g.line(1, "return out")
	for i := range loops {
		g.parted(fmt.Sprintf("parted%d", i), "List[int]")
		g.parted(fmt.Sprintf("partedBytes%d", i), "bytes")
	}
	return g.String()
}

const searchedStart = "impl f(whole: bytes) -> List[int]:"

// paged gives a file of so many bytes with the numbers at its end, and the first byte
// says how many. Few of them end a search but the last. With 1<<14 bytes the file fills
// its pages, so nothing can be read behind the last one. The programs count from there,
// so the interpreter, which takes its time for each byte, gets a shorter file.
func paged(xs []int64, page int) []byte {
	out := make([]byte, page)
	out[0] = byte(len(xs))
	for i, x := range xs {
		if x%8 != 0 {
			x &= 3
		}
		out[page-len(xs)+i] = byte(x)
	}
	if len(xs) > 0 {
		out[page-1] = pickOf(rand.New(rand.NewSource(xs[0])), byte(7), 9, 250, 1)
	}
	return out
}

// searchedProgram searches in lists that end where memory does. Only what the program
// finds ends the loops, and a proof would have to say that this comes ahead of the end of
// the list. The interpreter fails where it does not, and such an input does not count.
func searchedProgram(r *rand.Rand) string {
	g := &random{Rand: r}
	const loops = 6
	g.line(0, searchedStart)
	g.line(1, "mut out: List[int] = []")
	g.line(1, "most: int = whole[0]")
	g.line(1, "for part in range(1, 6):")
	g.line(2, "for from in range(3):")
	g.line(3, "size = most // part")
	for i := range loops {
		g.line(3, fmt.Sprintf("searched%d(mut out, whole, whole[len(whole) - size:], from)", i))
	}
	g.line(1, "return out")
	for i := range loops {
		g.searched(fmt.Sprintf("searched%d", i))
	}
	return g.String()
}

// searched writes a function with one such loop.
func (g *random) searched(name string) {
	ends := pickOf(g, "%s == 7", "%s >= 200", "%s == 7 or %[1]s == 9", "%s > 5 and %[1]s < 10", "%s != xs[from]")
	ended := func(x string) string { return fmt.Sprintf(ends, x) }
	g.line(0, fmt.Sprintf("fn %s(mut out: List[int], whole: bytes, xs: bytes, from: int):", name))
	g.line(1, "if from >= len(xs) or not ("+ended("xs[len(xs) - 1]")+"):")
	g.line(2, "return")
	end := "len(xs)" + pickOf(g, "", " + 1", " + 40", " + 5000")
	loop := func(from string) { g.line(1, fmt.Sprintf("for i in range(%s, %s):", from, end)) }
	leave := func() {
		g.line(2, "if "+ended("xs[i]")+":")
		g.line(3, "out.push(i)")
		g.line(3, "return")
	}
	switch g.Intn(5) {
	case 0:
		loop("from")
		leave()
	case 1: // something is done in a few rounds, and one of them is the last
		loop("from")
		g.line(2, "if "+pickOf(g, "xs[i] == 2", "xs[i] == 0 or xs[i] == 9", "xs[i] > 2")+" or "+ended("xs[i]")+":")
		g.line(3, "out.push(xs[i])")
		g.line(3, "if "+ended("xs[i]")+":")
		g.line(4, "return")
	case 2: // two lists with different places in their pages
		g.line(1, "ys = whole[len(whole) - len(xs) - "+strconv.Itoa(g.Intn(20))+":]")
		loop("from")
		g.line(2, "if "+ended("xs[i]")+" or ys[i] "+pickOf(g, "==", "!=")+" xs[i]:")
		g.line(3, "out.push(i)")
		g.line(3, "return")
	case 3: // the byte behind
		loop("from")
		leave()
		g.line(2, "if xs[i + 1] == "+strconv.Itoa(g.Intn(4))+":")
		g.line(3, "out.push(i + 100)")
		g.line(3, "return")
	default: // another list, which has a byte only where the search goes on, so perhaps none
		g.line(1, "mut size = from")
		g.line(1, "while not ("+ended("xs[size]")+"):")
		g.line(2, "decreases len(xs) - size")
		g.line(2, "size += 1")
		g.line(1, "ys = whole[len(whole) - size:]")
		loop("from")
		leave()
		g.line(2, "if ys[i] == "+strconv.Itoa(g.Intn(4))+":")
		g.line(3, "out.push(i + 100)")
		g.line(3, "return")
	}
}

// parted writes a function that goes through a list, compares with one element in each round and
// writes at counters that begin near it: behind it, so that one read would do, or at it.
func (g *random) parted(name, kind string) {
	behind, turn := pickOf(g, 0, 1, 1, 2), "xs.swap(i, at)"
	g.line(0, fmt.Sprintf("fn %s(mut xs: %s, first: int):", name, kind))
	g.line(1, "if first < 0 or first + 2 >= len(xs):")
	g.line(2, "return")
	g.line(1, fmt.Sprintf("mut at = first + %d", behind))
	g.line(1, fmt.Sprintf("for i in range(first + %d, len(xs)):", behind+g.Intn(2)))
	g.line(2, "less = xs[i] "+pickOf(g, "<", "<=", "!=")+" xs[first]")
	switch g.Intn(4) {
	case 0:
		turn = "xs[at] = " + pickOf(g, "xs[first]", "xs[i]", "7")
	case 1: // what an inner loop writes may be the element too
		g.line(2, fmt.Sprintf("for j in range(first + %d, at):", g.Intn(2)))
		g.line(3, "xs[j] = "+strconv.Itoa(g.Intn(9)))
	}
	g.line(2, turn)
	g.line(2, "if less:")
	g.line(3, "at += 1")
}

// changing calls a function that changes a variable, if there is one.
func (g *random) changing(depth int, v variable) bool {
	for _, f := range g.routines {
		if f.mutate && v.kind == f.takes[0] && g.Intn(2) == 0 {
			if args := g.arguments(f.takes[1:], v.name); args != nil {
				g.line(depth, f.name+"("+strings.Join(append([]string{"mut " + v.name}, args...), ", ")+")")
				return true
			}
		}
	}
	return false
}

// guarded writes a block that runs if a condition holds.
func (g *random) guarded(depth int, condition string, body func(depth int)) {
	known := len(g.vars)
	g.line(depth, "if "+condition+":")
	body(depth + 1)
	g.vars = g.vars[:known]
}

// records fills a list in a loop, takes from it and reads it, most often within
// another loop. When the rounds are few and known, the optimizer writes them out
// and then knows where in memory each one works.
func (g *random) records(depth int) {
	defer func(loops, known int) {
		if g.loops > loops {
			g.loops, g.vars = loops, g.vars[:known]
		}
	}(g.loops, len(g.vars))
	sum := variable{name: g.fresh(), kind: "int", high: randomMost}
	g.line(depth, "mut "+sum.name+" = 0")
	g.vars = append(g.vars, sum)
	defer func(known int) { g.vars = g.vars[:known] }(len(g.vars))
	round := func(rounds string) {
		i := variable{name: g.fresh(), kind: "int", high: 9}
		g.line(depth, "for "+i.name+" in range("+rounds+"):")
		g.vars = append(g.vars, i)
		g.loops++
		depth++
	}
	if g.loops == 0 && g.Intn(4) > 0 {
		round(pickOf(g, "2", "5", g.within(g.number(1), 0, 9)))
	}
	list, ok := g.some(pickOf(g, "List[Item]", "List[Cell]", "List[Point]", "List[string]"), true)
	fresh := !ok || g.Intn(3) > 0
	if fresh {
		list = variable{name: g.fresh(), kind: pickOf(g, "List[Item]", "List[Item]", "List[Cell]", "List[Cell]", "List[Point]", "List[string]"), mutable: true}
		g.line(depth, "mut "+list.name+": "+list.kind+" = "+pickOf(g, "[]", "[]", g.value(list.kind, 1)))
		g.vars = append(g.vars, list)
	}
	outer, known, loops := depth, len(g.vars), g.loops
	if g.Intn(5) > 0 {
		round(pickOf(g, "1", "2", "2", "3", "4", g.within(g.number(1), 0, 9)))
	}
	for range 1 + g.Intn(3) {
		g.element(depth, list, !fresh || g.Intn(4) == 0)
	}
	if g.Intn(2) == 0 {
		depth, g.vars, g.loops = outer, g.vars[:known], loops
	}
	add := func(depth int, at string) {
		for _, p := range partsAt(at, elementOf(list.kind), false) {
			if g.Intn(4) > 0 {
				g.line(depth, fmt.Sprintf("%s = (%s * 3 + %s) %% 1001", sum.name, sum.name, g.measure(p)))
			}
		}
		g.line(depth, sum.name+" = ("+sum.name+" * 3 + 1) % 1001")
	}
	if g.Intn(2) == 0 {
		i := g.fresh()
		g.line(depth, "for "+i+" in range(len("+list.name+")):")
		add(depth+1, list.name+"["+i+"]")
	} else {
		n := g.Intn(3)
		g.guarded(depth, fmt.Sprintf("len(%s) > %d", list.name, n), func(depth int) { add(depth, fmt.Sprintf("%s[%d]", list.name, n)) })
	}
}

// measure gives a small number that says something about a variable.
func (g *random) measure(v variable) string {
	switch v.kind {
	case "bool":
		return "(1 if " + v.name + " else 0)"
	case "List[int]":
		return pickOf(g, fmt.Sprintf("at(%s, %d)", v.name, g.Intn(3)), "len("+v.name+")")
	case "string":
		return v.name + pickOf(g, ".countBytes()", ".countChars()")
	case "Option[int]":
		return "orElse(" + v.name + ", 77)"
	case "Option[bytes]":
		return "sizeOf(" + v.name + ")"
	}
	return v.name
}

// element does something with the elements of a list that own memory or have
// fields. A list that is not fresh may be long already, so it is asked first.
func (g *random) element(depth int, v variable, ask bool) {
	of := elementOf(v.kind)
	at := func(i any) string { return fmt.Sprintf("%s[%v]", v.name, i) }
	longer := func(n int) string { return fmt.Sprintf("len(%s) > %d", v.name, n) }
	if ask && g.changing(depth, v) {
		return
	}
	switch k := g.Intn(18); {
	case k >= 14 && of == "Item":
		n := g.Intn(3)
		m := pickOf(g, n, n, n, g.Intn(3))
		g.guarded(depth, longer(max(n, m)), func(depth int) {
			g.move(depth, partsAt(at(n), of, true), partsAt(at(m), of, true))
		})
	case k < 5:
		push := func(depth int) {
			g.line(depth, v.name+".push("+g.value(of, 1)+")")
			if g.Intn(2) == 0 {
				g.touch(depth, partsAt(at("len("+v.name+") - 1"), of, true))
			}
		}
		if ask {
			g.guarded(depth, "len("+v.name+") < 40", push)
		} else {
			push(depth)
		}
	case k < 7:
		g.guarded(depth, longer(0), func(depth int) {
			p := variable{name: g.fresh(), kind: of, mutable: true}
			g.line(depth, "mut "+p.name+": "+of+" = "+v.name+".pop()")
			g.touch(depth, partsAt(p.name, of, true))
			if g.Intn(2) == 0 {
				g.line(depth, v.name+".push("+p.name+")")
			}
		})
	case k < 9:
		n := g.Intn(3)
		g.guarded(depth, longer(n), func(depth int) { g.touch(depth, partsAt(at(n), of, true)) })
	case k < 11:
		n, m := g.Intn(3), g.Intn(3)
		g.guarded(depth, longer(max(n, m)), func(depth int) {
			g.touch(depth, append(partsAt(at(n), of, true), partsAt(at(m), of, true)...))
		})
	case k == 11:
		n, m := g.Intn(3), g.Intn(3)
		g.guarded(depth, longer(max(n, m)), func(depth int) {
			g.line(depth, fmt.Sprintf("%s.swap(%d, %d)", v.name, n, m))
			g.touch(depth, partsAt(at(n), of, true))
		})
	case k == 12:
		n := g.Intn(3)
		if n == 0 {
			g.line(depth, v.name+".clear()")
			return
		}
		g.guarded(depth, longer(n), func(depth int) { g.line(depth, fmt.Sprintf("%s.truncate(%d)", v.name, n)) })
	default:
		n := g.Intn(3)
		g.guarded(depth, longer(n), func(depth int) {
			if of == "string" || g.Intn(2) == 0 { // whose replace is about text
				g.line(depth, at(n)+" = "+g.value(of, 1))
				g.touch(depth, partsAt(at(n), of, true))
				return
			}
			old := g.fresh()
			g.line(depth, old+": "+of+" = "+at(n)+".replace("+g.value(of, 1)+")")
			g.touch(depth, append(partsAt(old, of, false), partsAt(at(n), of, true)...))
		})
	}
}

// touch reads and changes a few of the parts of an element, one after the other.
func (g *random) touch(depth int, parts []variable) {
	all := g.vars
	first := pickOf(g, parts...)
	for n := range 2 + g.Intn(3) {
		g.vars = append(slices.Clone(all), parts...)
		p := first
		if g.Intn(3) == 0 {
			p = pickOf(g, parts...)
		}
		if n > 0 && p.mutable && g.Intn(2) == 0 {
			g.changeOf(depth, p)
			continue
		}
		x := variable{name: g.fresh(), kind: "int", high: randomMost}
		g.line(depth, fmt.Sprintf("%s = (%s + %s) %% 1001", x.name, g.measure(p), g.value("int", 0)))
		all = append(all, x)
	}
	g.vars = all
}

// move reads and changes a list before it goes to another field, of the same
// element or another one, and after that.
func (g *random) move(depth int, from, to []variable) {
	lists := func(vs []variable) variable {
		return pickOf(g, slices.DeleteFunc(slices.Clone(vs), func(v variable) bool { return v.kind != "List[int]" })...)
	}
	a, b := lists(from), lists(to)
	if a.name == b.name {
		b = from[len(from)-1]
	}
	if a.name == b.name {
		b = from[len(from)-2]
	}
	i := pickOf(g, "0", "1", g.within(g.number(1), 0, 1))
	g.guarded(depth, "len("+a.name+") > 1", func(depth int) {
		all := len(g.vars)
		put := func(v variable, i string) { g.line(depth, v.name+"["+i+"] = "+g.value("int", 0)) }
		get := func(v variable) {
			x := variable{name: g.fresh(), kind: "int", low: -randomMost, high: randomMost}
			g.line(depth, x.name+" = "+v.name+"["+i+"]")
			g.vars = append(g.vars, x)
		}
		// A few of these are left out, so that each may be the first or the last.
		for _, step := range []func(){
			func() { put(a, pickOf(g, "0", "1")) },
			func() { get(a) },
			func() { g.line(depth, a.name+"["+i+"] = ("+a.name+"["+i+"] + 7) % 1001") },
		} {
			if g.Intn(8) > 0 {
				step()
			}
		}
		g.line(depth, b.name+" = "+a.name+".replace([])")
		if g.Intn(4) == 0 {
			put(b, pickOf(g, "0", "1"))
		}
		get(b)
		for _, x := range g.vars[all:] {
			g.line(depth, "if len("+b.name+") < 90:")
			g.line(depth+1, b.name+".push("+x.name+")")
		}
	})
}

// ranges asks one number several times in a row whether it is in a range, with
// and without a sign.
func (g *random) ranges(depth int) {
	x := variable{name: g.fresh(), kind: "int"}
	names := []string{x.name}
	switch g.Intn(4) {
	case 0:
		x.kind = "u64"
		g.line(depth, x.name+": u64 = "+g.word(2))
	case 1:
		// The same difference as a number and as a word that wraps around.
		a, b, y := g.value("int", 0), g.value("int", 0), variable{name: g.fresh(), kind: "u64"}
		g.line(depth, fmt.Sprintf("%s = %s + 1000 - (%s + 1000)", x.name, a, b))
		g.line(depth, fmt.Sprintf("%s: u64 = (word(%s) - word(%s)) %% %s", y.name, a, b, randomWord))
		x.low, x.high = -2*randomMost, 2*randomMost
		names = append(names, y.name)
		g.vars = append(g.vars, y)
	default:
		n := g.number(2)
		g.line(depth, x.name+" = "+n.text)
		x.low, x.high = n.low, n.high
	}
	g.vars = append(g.vars, x)
	way := variable{name: g.fresh(), kind: "int", high: 9}
	g.line(depth, "mut "+way.name+" = 0")
	low, high := int64(0), pickOf(g, randomLiterals...)
	if g.Intn(3) == 0 {
		low = min(high, pickOf(g, randomLiterals...))
	}
	known := len(g.vars)
	for n := range 2 + g.Intn(3) {
		word, test := "if ", g.inRange(pickOf(g, names...), low, high)
		if n == 0 && g.Intn(2) == 0 {
			test = names[0] + " > " + fmt.Sprint(high)
		}
		if n > 0 && g.Intn(2) == 0 {
			word = "elif "
		}
		g.line(depth, word+test+":")
		g.line(depth+1, fmt.Sprintf("%s = %d", way.name, n+1))
		// A block that does more than this stays a choice, and one that leaves
		// tells what is so behind it.
		switch k := g.Intn(4); {
		case k == 0 && g.gives != "":
			g.line(depth+1, "return "+g.value(g.gives, 1))
		case k == 1 && g.loops > 0:
			g.line(depth+1, pickOf(g, "break", "continue"))
		case k < 3:
			g.change(depth + 1)
			g.vars = g.vars[:known]
		}
	}
	g.vars = append(g.vars, way)
}

// inRange asks something about a number and the ends of a range.
func (g *random) inRange(name string, low, high int64) string {
	is := func(sign string, n int64) string { return fmt.Sprintf("%s %s %d", name, sign, n) }
	switch g.Intn(9) {
	case 0, 1:
		return is(pickOf(g, ">", ">="), high)
	case 2:
		return is(pickOf(g, "<", "<="), high)
	case 3:
		return is(pickOf(g, "<", ">=", "=="), low)
	case 4, 5:
		return "(" + is("<", low) + " or " + is(pickOf(g, ">", ">="), high) + ")"
	case 6:
		return "(" + is(">", high) + " or " + is("<", low) + ")"
	}
	return fmt.Sprintf("(%d <= %s %s %d)", low, name, pickOf(g, "<", "<="), high)
}

func (g *random) loop(depth int) {
	i := g.fresh()
	v := variable{name: i, kind: "int", low: 0, high: 200}
	known := len(g.vars)
	switch g.Intn(5) {
	case 4:
		if list, ok := g.some(pickOf(g, "List[Item]", "List[Cell]", "List[Point]"), g.Intn(2) == 0); ok {
			// The number of elements stays, and each of them may change.
			vars := g.vars
			defer func() { g.vars = vars }()
			g.vars = append(slices.DeleteFunc(slices.Clone(vars), func(v variable) bool { return ownerOf(v.name) == ownerOf(list.name) }),
				partsAt(list.name+"["+i+"]", elementOf(list.kind), list.mutable)...)
			known = len(g.vars)
			g.line(depth, "for "+i+" in range(len("+list.name+")):")
			break
		}
		fallthrough
	case 0:
		v.high = int64(1 + g.Intn(9))
		g.line(depth, fmt.Sprintf("for %s in range(%d):", i, v.high))
	case 1:
		// The loop counts by itself, and may leave out some.
		v.high = int64(3 + g.Intn(30))
		g.line(depth, "mut "+i+" = 0")
		g.line(depth, fmt.Sprintf("while %s < %d:", i, v.high))
		g.line(depth+1, fmt.Sprintf("decreases %d - %s", v.high, i))
		g.line(depth+1, fmt.Sprintf("%s += %s", i, pickOf(g, "1", "1", "2", "3")))
		v.high += 3
	case 2:
		if text, ok := g.some("string", false); ok {
			// The string cannot change while a loop goes over it.
			vars := g.vars
			defer func() { g.vars = vars }()
			g.vars = g.without(text.name)
			c, n := g.fresh(), variable{name: g.fresh(), kind: "int", low: 0, high: 0x10ffff}
			if g.Intn(2) == 0 {
				g.line(depth, "for "+i+", "+c+" in "+text.name+":")
			} else {
				g.line(depth, "for "+c+" in "+text.name+":")
				v.name = c + ".countBytes()"
			}
			g.line(depth+1, n.name+" = "+c+".code")
			g.line(depth+1, "if "+c+pickOf(g, " == ", " < ")+pickOf(g, randomLetters...)+":")
			g.line(depth+2, pickOf(g, "break", "continue", "pass"))
			g.vars = append(g.vars, n)
			known++
			break
		}
		fallthrough
	default:
		list, ok := g.some(pickOf(g, "List[int]", "bytes"), false)
		if !ok {
			v.high = 17
			g.line(depth, "for "+i+" in range(17):")
			break
		}
		v.in = list.name
		if g.Intn(2) == 0 {
			g.line(depth, "for "+i+" in range(len("+list.name+")):")
			break
		}
		// The list cannot change while a loop goes over it.
		vars := g.vars
		defer func() { g.vars = vars }()
		g.vars = g.without(list.name)
		x := variable{name: g.fresh(), kind: "int", low: -randomMost, high: randomMost}
		if list.kind == "bytes" {
			x.low, x.high = 0, 255
		}
		g.vars = append(g.vars, x)
		known++
		g.line(depth, "for "+i+", "+x.name+" in "+list.name+":")
	}
	g.vars = append(g.vars, v)
	g.budget++
	g.block(depth + 1)
	g.vars = g.vars[:known]
}

func (g *random) match(depth int, s variable) {
	a, b := g.fresh(), g.fresh()
	number := func(name string) variable {
		return variable{name: name, kind: "int", low: -randomMost, high: randomMost}
	}
	g.line(depth, "match "+s.name+":")
	// What is matched cannot change while its parts have names.
	vars := g.vars
	type one struct {
		head string
		has  []variable
	}
	list := []one{
		{"Dot", nil},
		{fmt.Sprintf("Line(%d | %d, _)", g.Intn(3), 3+g.Intn(3)), nil},
		{"Line(" + a + ", " + b + ") if " + a + " < " + b, []variable{number(a), number(b)}},
		{"Box(Point(" + a + ", _, true), " + b + ")", []variable{number(a), number(b)}},
	}
	if g.Intn(2) == 0 {
		list = append(list, one{"Line(_, " + a + ") | Box(_, " + a + ")", []variable{number(a)}})
	} else {
		list = append(list, one{"Line(" + a + ", " + b + ")", []variable{number(a), number(b)}},
			one{"Box(" + a + ", " + b + ")", []variable{{name: a, kind: "Point"}, number(b)}})
	}
	for _, c := range list {
		if g.Intn(4) == 0 {
			continue
		}
		g.line(depth+1, "case "+c.head+":")
		g.vars = nil
		for _, v := range vars {
			v.mutable = v.mutable && v.name != s.name
			g.vars = append(g.vars, v)
		}
		g.vars = append(g.vars, c.has...)
		g.block(depth + 2)
	}
	g.vars = slices.DeleteFunc(slices.Clone(vars), func(v variable) bool { return v.name == s.name })
	g.line(depth+1, "case _:")
	g.block(depth + 2)
	g.vars = vars
}

func (g *random) several(kinds []string) (out []string) {
	for _, k := range kinds {
		out = append(out, g.value(k, 1))
	}
	return out
}

// arguments gives what a call takes. A value of several parts needs a name to be
// lent, so there may be none, and then the result is nil.
func (g *random) arguments(kinds []string, except string) (out []string) {
	vars := g.vars
	defer func() { g.vars = vars }()
	g.vars = slices.DeleteFunc(slices.Clone(vars), func(v variable) bool { return ownerOf(v.name) == ownerOf(except) })
	for _, k := range kinds {
		switch v, ok := g.some(k, false); {
		case k == "int" || k == "bool":
			out = append(out, g.value(k, 0))
		case ok && (k != "bytes" && k != "string" || g.Intn(4) > 0):
			out = append(out, v.name)
		case k == "string":
			out = append(out, pickOf(g, randomTexts...))
		case k == "bytes":
			out = append(out, pickOf(g, `"key"`, `"desc"`))
		default:
			return nil
		}
	}
	return out
}

// call gives a call of a function that gives a kind of value, or "".
func (g *random) call(kind string) string {
	var fit []routine
	for _, f := range g.routines {
		if f.gives == kind {
			fit = append(fit, f)
		}
	}
	if len(fit) == 0 {
		return ""
	}
	f := pickOf(g, fit...)
	args := g.arguments(f.takes, "")
	if args == nil {
		return ""
	}
	return f.name + "(" + strings.Join(args, ", ") + ")"
}

// value writes an expression of a kind whose numbers are in the usual range.
func (g *random) value(kind string, depth int) string {
	if depth > 0 && g.Intn(4) == 0 {
		if s := g.call(kind); s != "" {
			return s
		}
	}
	if kinds := partsOf(kind); kinds != nil {
		of := g.several(kinds)
		for i, k := range kinds {
			if k == "List[int]" { // and not one of bytes, which its elements may be
				of[i] = "ints(" + of[i] + ")"
			}
			if k == "bytes" { // and no string, which a text is by itself
				of[i] = "raw(" + of[i] + ")"
			}
		}
		return "(" + strings.Join(of, ", ") + ")"
	}
	if !g.nameless && g.Intn(8) == 0 {
		switch kind {
		case "int":
			return pickOf(g, "moved("+g.value(kind, 0)+")", "moved("+g.value(kind, 0)+", s = shapes[1])", fmt.Sprintf("table[%d]", g.Intn(8)))
		case "List[int]":
			return "table.clone()"
		case "bytes":
			return fmt.Sprintf("words[%d].clone()", g.Intn(4))
		case "Shape":
			return fmt.Sprintf("shapes[%d].clone()", g.Intn(5))
		case "Turn":
			return fmt.Sprintf("fn(n) = turns[%d](n)", g.Intn(2))
		case "Scene":
			return fmt.Sprintf("Leaf(scenes[%d].seen(%d))", g.Intn(2), g.Intn(9))
		}
	}
	old, ok := g.some(kind, false)
	ok = ok && g.Intn(2) == 0
	if of := elementOf(kind); of != "" && !ok {
		return "[" + strings.Join(g.several(slices.Repeat([]string{of}, g.Intn(3))), ", ") + "]"
	}
	if fields := randomRecords[kind]; fields != nil && kind != "Point" && !ok {
		var kinds []string
		for _, f := range fields {
			kinds = append(kinds, f.kind)
		}
		return kind + "(" + strings.Join(g.several(kinds), ", ") + ")"
	}
	switch kind {
	case "int":
		return g.within(g.number(depth), -randomMost, randomMost)
	case "u8":
		return g.within(g.number(depth), 0, 255)
	case "bool":
		return g.truth(depth)
	case "u64":
		return g.word(depth)
	case "List[int]":
		if ok {
			return old.name + ".clone()"
		}
		return "[" + strings.Join(g.several(slices.Repeat([]string{"int"}, 1+g.Intn(4))), ", ") + "]"
	case "bytes":
		if ok {
			return old.name + ".clone()"
		}
		if g.Intn(3) == 0 {
			return "keyIf(" + g.truth(1) + ")"
		}
		return pickOf(g, `"a1 b,c".clone()`, `"key".clone()`, `"desc".clone()`, `"".clone()`, `"the quick brown fox, 0123456789 and ABC".clone()`)
	case "string":
		if ok && g.Intn(3) > 0 {
			return old.name + ".clone()"
		}
		if ok && depth > 0 && g.loops == 0 {
			return pickOf(g, old.name+" + "+pickOf(g, randomTexts...), "f\"{"+old.name+"}{"+g.value("int", 0)+"}é\"")
		}
		if depth > 0 && g.Intn(3) == 0 {
			if b, ok := g.some("bytes", false); ok && g.Intn(2) == 0 {
				return "textOr(" + b.name + ")"
			}
			return "f\"{wide(" + g.value("int", 0) + ", " + g.value("int", 0) + ")}\""
		}
		return pickOf(g, randomTexts...) + ".clone()"
	case "Point":
		if ok {
			return old.name
		}
		return "Point(" + strings.Join(g.several([]string{"int", "int", "bool"}), ", ") + ")"
	}
	if ok && kind != "Turn" && kind != "Scene" {
		return old.name + ".clone()"
	}
	switch kind {
	case "Option[int]":
		return pickOf(g, "None", "Some("+g.value("int", 0)+")", "Some("+g.value("int", 0)+")")
	case "Option[bytes]":
		return pickOf(g, "None", "Some("+g.value("bytes", 0)+")", "Some("+g.value("bytes", 0)+")")
	case "Turn":
		switch g.Intn(5) {
		case 0:
			return "bump"
		case 1:
			return "reader(" + g.value("List[int]", 0) + ", " + g.value("bytes", 0) + ", " + g.value("int", 0) + ")"
		case 2:
			if depth > 0 {
				return "then(" + g.value(kind, depth-1) + ", " + g.value(kind, depth-1) + ")"
			}
		}
		return g.function()
	case "Scene":
		switch g.Intn(4) {
		case 0:
			return "Leaf(" + g.value("int", 0) + ")"
		case 1:
			return "Lit(" + g.value("Turn", 0) + ", " + g.value("List[int]", 0) + ")"
		}
		if depth <= 0 {
			return "Group([], " + g.value("Turn", 0) + ")"
		}
		var of []string
		for range 1 + g.Intn(3) {
			of = append(of, g.value(kind, depth-1))
		}
		return "Group([" + strings.Join(of, ", ") + "], " + g.value("Turn", 0) + ")"
	}
	switch g.Intn(4) {
	case 0:
		return "Line(" + strings.Join(g.several([]string{"int", "int"}), ", ") + ")"
	case 1:
		return "Box(" + strings.Join(g.several([]string{"Point", "int"}), ", ") + ")"
	case 2:
		return "Many(" + g.value("List[int]", 0) + ")"
	}
	return "Dot"
}

// function writes a nameless function, which keeps copies of numbers from around
// it.
func (g *random) function() string {
	vars, routines := g.vars, g.routines
	defer func(was bool) { g.vars, g.routines, g.nameless = vars, routines, was }(g.nameless)
	g.vars, g.routines, g.nameless = nil, nil, true
	for _, v := range vars {
		if ownerOf(v.name) == v.name && (v.kind == "int" || v.kind == "bool" || v.kind == "u64" || v.kind == "Point") {
			v.in = ""
			g.vars = append(g.vars, v)
		}
	}
	x := variable{name: g.fresh(), kind: "int", low: -randomMost, high: randomMost}
	g.vars = append(g.vars, x)
	n := g.number(2)
	return "fn(" + x.name + ") = " + g.within(number{"(" + x.name + " + " + n.text + ")", x.low + n.low, x.high + n.high}, -randomMost, randomMost)
}

// within brings a number between two others.
func (g *random) within(n number, low, high int64) string {
	if n.low >= low && n.high <= high {
		return n.text
	}
	if n.low >= 0 && low <= 0 {
		return fmt.Sprintf("%s %% %d", n.text, high+1)
	}
	return fmt.Sprintf("(%s - %d) %% %d + %d", n.text, n.low, high-low+1, low)
}

func (g *random) number(depth int) number {
	if depth <= 0 || g.Intn(4) == 0 {
		if v, ok := g.some("int", false); ok && g.Intn(8) > 0 {
			return number{v.name, v.low, v.high}
		}
		n := pickOf(g, randomLiterals...)
		return number{fmt.Sprint(n), n, n}
	}
	const most = 1 << 61
	x, y := g.number(depth-1), g.number(depth-1)
	switch g.Intn(18) {
	case 0, 1:
		if x.low+y.low > -most && x.high+y.high < most {
			return number{"(" + x.text + " + " + y.text + ")", x.low + y.low, x.high + y.high}
		}
	case 2, 3:
		if x.low-y.high > -most && x.high-y.low < most {
			return number{"(" + x.text + " - " + y.text + ")", x.low - y.high, x.high - y.low}
		}
	case 4:
		if a, b := max(-x.low, x.high), max(-y.low, y.high); a < 1<<30 && b < 1<<30 {
			return number{"(" + x.text + " * " + y.text + ")", -a * b, a * b}
		}
	case 5, 6:
		by := pickOf[int64](g, 2, 3, 5, 7, 8, 10, 64, 100, 1000)
		if g.Intn(2) == 0 {
			return number{fmt.Sprintf("(%s // %d)", x.text, by), min(x.low, 0), max(x.high, 0)}
		}
		return number{fmt.Sprintf("(%s %% %d)", x.text, by), 0, by - 1}
	case 7:
		if y.low >= 0 && y.high < most {
			return number{"(" + x.text + pickOf(g, " // ", " % ") + "(" + y.text + " + 1))", min(x.low, 0), max(x.high, y.high)}
		}
	case 8:
		if x.low >= 0 && y.low >= 0 {
			high := int64(1)
			for high <= x.high || high <= y.high {
				high *= 2
			}
			return number{"(" + x.text + pickOf(g, " & ", " | ", " ^ ") + y.text + ")", 0, high}
		}
	case 9:
		if by := g.Intn(12); x.low > -1<<40 && x.high < 1<<40 {
			if g.Intn(2) == 0 {
				return number{fmt.Sprintf("(%s << %d)", x.text, by), x.low << by, x.high << by}
			}
			return number{fmt.Sprintf("(%s >> %d)", x.text, by), x.low >> by, x.high >> by}
		}
	case 10, 11:
		return number{"(" + x.text + " if " + g.truth(depth-1) + " else " + y.text + ")", min(x.low, y.low), max(x.high, y.high)}
	case 12, 13:
		// A list that an index goes through is read there without a test.
		for _, v := range g.vars {
			if v.in != "" && g.Intn(2) == 0 {
				return number{v.in + "[" + v.name + "]", -randomMost, randomMost}
			}
		}
		if l, ok := g.some("List[int]", false); ok {
			return number{"at(" + l.name + ", " + x.text + ")", -randomMost, randomMost}
		}
		if l, ok := g.some("bytes", false); ok {
			return number{"byteAt(" + l.name + ", " + x.text + ")", -1, 255}
		}
	case 14:
		if l, ok := g.some("string", false); ok && g.Intn(3) == 0 {
			return number{pickOf(g, l.name+".countBytes()", l.name+".countChars()", "byteAt("+l.name+", 1)"), -1, 1 << 40}
		}
		if p, ok := g.some("Point", false); ok {
			return number{p.name + pickOf(g, ".x", ".y"), -randomMost, randomMost}
		}
		if l, ok := g.some(pickOf(g, "List[int]", "bytes"), false); ok {
			return number{"len(" + l.name + ")", 0, 200}
		}
	case 17:
		if x.low > -1<<40 && x.high < 1<<40 && y.low > -1<<40 && y.high < 1<<40 {
			return number{"(" + g.size(x, y) + ")" + pickOf(g, ".n", ".n", ".m"), -1 << 45, 1 << 45}
		}
	case 15:
		if g.Intn(2) == 0 {
			return number{"small(" + g.word(depth-1) + ")", 0, 1000}
		}
		if x.low >= 0 && x.high < 1<<32 {
			return number{"half(" + x.text + ")", 0, 1<<32 - 1}
		}
	case 16:
		if v, ok := g.some(pickOf(g, "Turn", "Scene"), false); ok {
			at := g.within(y, -randomMost, randomMost)
			if v.kind == "Turn" {
				return number{v.name + "(" + at + ")", -randomMost, randomMost}
			}
			return number{v.name + ".seen(" + at + ")", -randomMost, randomMost}
		}
		if s := g.call("int"); s != "" {
			return number{s, -randomMost, randomMost}
		}
	}
	return x
}

// size gives a value of a type with operators of its own.
func (g *random) size(x, y number) string {
	one, two := "Size("+x.text+", "+y.text+")", "Size("+y.text+", 1)"
	switch g.Intn(6) {
	case 0:
		return one + " + " + two
	case 1:
		return one + " - " + two + " * 3"
	case 2:
		return pickOf(g, "7", "-2") + " * " + one
	case 3:
		return "-" + one + " + " + two
	case 4:
		if p, ok := g.some("Point", false); ok {
			return "Size((" + one + " + " + p.name + ").x, 2)"
		}
	}
	return one
}

// word writes an expression modulo 2^64.
func (g *random) word(depth int) string {
	if v, ok := g.some("u64", false); ok && (depth <= 0 || g.Intn(3) == 0) {
		return v.name
	}
	if depth <= 0 {
		if g.Intn(3) == 0 {
			return g.limit("u64")
		}
		return "word(" + g.value("int", 0) + ")"
	}
	x, y := g.word(depth-1), g.word(depth-1)
	switch g.Intn(6) {
	case 0:
		return "((" + x + pickOf(g, " + ", " * ", " - ") + y + ") % " + randomWord + ")"
	case 1:
		return "(" + x + pickOf(g, " & ", " | ", " ^ ") + y + ")"
	case 2:
		return fmt.Sprintf("(%s >> %d)", x, g.Intn(63))
	case 3:
		return fmt.Sprintf("((%s << %d) %% %s)", x, g.Intn(63), randomWord)
	case 4:
		return fmt.Sprintf("turned(%s, %d)", x, 2+g.Intn(61))
	}
	return "(" + x + " * " + y + " >> 64)"
}

// limited has a function for each type of numbers that gives one of its limits.
func limited() string {
	var out strings.Builder
	for _, t := range numberTypes {
		ns := limitsOf(t)
		fmt.Fprintf(&out, "fn %sLimit(k: int) -> %s:\n    match k %% %d:\n", t, t, len(ns))
		for i, n := range ns[1:] {
			fmt.Fprintf(&out, "        case %d: return %s\n", i, spelled(n))
		}
		fmt.Fprintf(&out, "        case _: return %s\n", spelled(ns[0]))
	}
	return out.String()
}

// limit writes one of the limits of a type, which the compiler may know or not.
func (g *random) limit(of string) string {
	if v, ok := g.some("int", false); ok && g.Intn(3) > 0 {
		return of + "Limit(" + v.name + ")"
	}
	return fmt.Sprintf("%sLimit(%d)", of, g.Intn(60))
}

func (g *random) truth(depth int) string {
	if depth <= 0 || g.Intn(6) == 0 {
		if v, ok := g.some("bool", false); ok && g.Intn(3) > 0 {
			return v.name
		}
		return g.compare(0)
	}
	switch g.Intn(10) {
	case 0, 1:
		return "(" + g.truth(depth-1) + pickOf(g, " and ", " or ") + g.truth(depth-1) + ")"
	case 2:
		return "(not " + g.truth(depth-1) + ")"
	case 3:
		if s := g.call("bool"); s != "" {
			return s
		}
	case 4:
		if v, ok := g.some("Shape", false); ok {
			return "(" + v.name + " is " + pickOf(g, "Dot", "Line", "Box") + ")"
		}
	case 9:
		if v, ok := g.some("int", false); ok {
			high := pickOf(g, randomLiterals...)
			return "(" + g.inRange(v.name, 0, high) + ")"
		}
	case 5:
		// Tests of one byte, as readers of text have them.
		x := g.number(1).text
		return "(" + x + " == " + fmt.Sprint(32+g.Intn(32)) + " or " + x + " == " + fmt.Sprint(32+g.Intn(90)) + " or 48 <= " + x + " <= 57)"
	case 8:
		if x, y, z := g.number(depth-1), g.number(0), g.number(0); x.low > -1<<40 && x.high < 1<<40 {
			return "(" + g.size(x, y) + pickOf(g, " < ", " <= ", " > ", " >= ", " == ") + g.size(z, y) + ")"
		}
	case 6, 7:
		kind := pickOf(g, "List[int]", "bytes", "bytes", "string", "Shape", "Point", "Item", "List[Item]", "List[Cell]", "Option[int]")
		x, _ := g.some(kind, false)
		if y, ok := g.some(kind, false); ok && (x.name != y.name || kind == "bytes" || kind == "string") {
			other := y.name
			if x.name == y.name {
				other = pickOf(g, `"key"`, `"desc"`)
			}
			signs := []string{" == ", " != "}
			if kind == "string" {
				signs = append(signs, " < ", " >= ")
			}
			return "(" + x.name + pickOf(g, signs...) + other + ")"
		}
	}
	return g.compare(depth - 1)
}

// compare avoids to compare a number with itself, which is no question.
func (g *random) compare(depth int) string {
	if g.Intn(6) == 0 {
		// No int stands beside a u64, since it may be negative.
		a, b := pickOf(g, numberTypes[1:]...), pickOf(g, numberTypes...)
		if a == "u64" && b == "int" {
			b = "u8"
		}
		x, y := g.limit(a), g.limit(b)
		if g.Intn(2) == 0 {
			x, y = y, x
		}
		return "(" + x + pickOf(g, " < ", " <= ", " == ", " != ", " > ", " >= ") + y + ")"
	}
	x, y := g.number(depth).text, g.number(depth).text
	if x == y || g.Intn(3) == 0 {
		y = fmt.Sprint(pickOf(g, randomLiterals...))
	}
	return "(" + x + pickOf(g, " < ", " <= ", " == ", " != ", " > ") + y + ")"
}
