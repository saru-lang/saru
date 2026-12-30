package toolchain

import (
	"fmt"
	"math/rand"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/ir"
	"github.com/saru-lang/saru/pkg/native"
)

const ownersHead = `type Room(names: List[bytes], n: int, next: List[Shared[Room]]) implements Clone
type Pair(a: Shared[Room], b: Shared[Room], n: int) implements Clone
type Tree = Empty | One(a: Shared[Room], n: int) | Two(p: Pair, rooms: List[Shared[Room]]) implements Clone
type Side = Left | Right | Both(n: int)

fn sideOf(n: int) -> Side:
    return Left if n % 4 == 0 else Right if n % 4 == 1 else Both(n % 4)

fn text(n: int) -> bytes:
    mut out: bytes = []
    for i in range(1 + n % 5 if n > 0 else 0):
        out.push('a' + i)
    return out

fn newRoom(n: int) -> Shared[Room]:
    return Shared.new(Room([text(n)], n, []))

fn newPair(n: int) -> Pair:
    return Pair(newRoom(n), newRoom(n + 1), n)

fn newRooms(n: int) -> List[Shared[Room]]:
    mut out: List[Shared[Room]] = []
    for i in range(n % 4):
        out.push(newRoom(n + i))
    return out

fn newTree(n: int) -> Tree:
    if n % 3 == 0:
        return Empty
    if n % 3 == 1:
        return One(newRoom(n), n)
    return Two(newPair(n), newRooms(n))

fn seeRoom(r: Shared[Room]) -> int:
    return seeDeep(r, 3)

fn seeDeep(r: Shared[Room], deep: int) -> int:
    decreases deep
    mut out = r.value.n % 1009
    for name in r.value.names:
        out = (out * 31 + len(name)) % 100003
    if deep > 0:
        for other in r.value.next:
            out = (out * 37 + seeDeep(other, deep - 1)) % 100003
    return out

fn seePair(p: Pair) -> int:
    return ((seeRoom(p.a) * 3 + seeRoom(p.b)) * 5 + p.n % 1009) % 100003

fn seeRooms(rs: List[Shared[Room]]) -> int:
    mut out = len(rs)
    for r in rs:
        out = (out * 41 + seeRoom(r)) % 100003
    return out

fn seeTree(t: Tree) -> int:
    match t:
        case Empty: return 1
        case One(a, n): return (seeRoom(a) * 2 + n % 1009) % 100003
        case Two(p, rooms): return (seePair(p) * 7 + seeRooms(rooms)) % 100003

fn kept(r: Shared[Room]) -> Shared[Room]:
    return r.clone()

fn renamed(r: Shared[Room], n: int) -> Shared[Room]:
    mut out = r.clone()
    out.value.names.push(text(n))
    out.value.n = n
    return out

fn grown(move r: Shared[Room], n: int) -> Shared[Room]:
    mut out = r
    out.value.names.push(text(n))
    return out

fn hang(mut r: Shared[Room], move other: Shared[Room]):
    if len(r.value.next) < 3:
        r.value.next.push(other)

fn anyOf(rs: List[Shared[Room]], n: int) -> Shared[Room]:
    for i, r in rs:
        if i == n:
            return r.clone()
    return newRoom(n)

`

// ownerWriter writes programs in which many values own the same Shared, with clones wherever one can
// stand. What it knows of each variable is whether the program may still use or change it.
type ownerWriter struct {
	*rand.Rand
	b     strings.Builder
	vars  []*owned
	fns   []writtenFn
	count int
	loops int // that the statement at hand is in
	gives string
	left  int // how many statements are still to come
	talks bool
}

type owned struct {
	name, kind string
	loops      int
	isLent     bool // for reading alone
	isMut      bool
	isParam    bool
	gone       bool
}

type writtenFn struct {
	name   string
	kinds  []string
	modes  []string
	result string
}

var ownedKinds = map[string]string{"Room": "Shared[Room]", "Pair": "Pair", "Rooms": "List[Shared[Room]]", "Tree": "Tree"}
var kindNames = []string{"Room", "Room", "Pair", "Rooms", "Tree"}

func (o *ownerWriter) kind() string { return kindNames[o.Intn(len(kindNames))] }
func (o *ownerWriter) number() int  { return o.Intn(50) }

func (o *ownerWriter) line(in int, format string, args ...any) {
	o.b.WriteString(strings.Repeat("    ", in) + fmt.Sprintf(format, args...) + "\n")
}

func (o *ownerWriter) name() string {
	o.count++
	return fmt.Sprintf("v%d", o.count)
}

func (o *ownerWriter) pick(kind string, fits func(*owned) bool) *owned {
	var all []*owned
	for _, v := range o.vars {
		if v.kind == kind && !v.gone && fits(v) {
			all = append(all, v)
		}
	}
	if len(all) == 0 {
		return nil
	}
	return all[o.Intn(len(all))]
}

func (o *ownerWriter) any(kind string) *owned { return o.pick(kind, func(*owned) bool { return true }) }

// value writes an expression that gives a value of its own.
func (o *ownerWriter) value(kind string, deep int) string {
	mine := func(v *owned) bool { return !v.isLent && !v.isParam && v.loops == o.loops }
	for range 4 {
		switch o.Intn(9) {
		case 0, 1, 2:
			if v := o.any(kind); v != nil {
				return v.name + ".clone()"
			}
		case 3:
			if v := o.pick(kind, mine); v != nil && deep == 0 {
				v.gone = true
				return v.name
			}
		case 4, 5:
			if len(o.fns) > 0 && deep < 2 {
				if f := o.fns[o.Intn(len(o.fns))]; f.result == kind && f.modes[0] != "mut " {
					if s, ok := o.call(f, deep+1); ok {
						return s
					}
				}
			}
		case 6, 7:
			switch kind {
			case "Room":
				if v := o.any("Pair"); v != nil && o.Intn(2) == 0 {
					return v.name + "." + []string{"a", "b"}[o.Intn(2)] + ".clone()"
				}
				if v := o.any("Rooms"); v != nil && o.Intn(2) == 0 {
					return fmt.Sprintf("anyOf(%s, %d)", v.name, o.Intn(3))
				}
				if v := o.any("Room"); v != nil {
					return []string{fmt.Sprintf("kept(%s)", v.name), fmt.Sprintf("renamed(%s, %d)", v.name, o.number()), fmt.Sprintf("grown(%s.clone(), %d)", v.name, o.number()), fmt.Sprintf("Shared.new(%s.value.clone())", v.name), fmt.Sprintf("renamed(%s.clone(), %d)", v.name, o.number())}[o.Intn(5)]
				}
			case "Pair":
				if deep < 2 {
					return fmt.Sprintf("Pair(%s, %s, %d)", o.value("Room", deep+1), o.value("Room", deep+1), o.number())
				}
				if v := o.any("Pair"); v != nil {
					return fmt.Sprintf("%s.clone().with(n = %d)", v.name, o.number())
				}
			case "Rooms":
				if deep < 2 {
					return fmt.Sprintf("[%s, %s]", o.value("Room", deep+1), o.value("Room", deep+1))
				}
				if v := o.any("Room"); v != nil {
					return v.name + ".value.next.clone()"
				}
				if v := o.any("Rooms"); v != nil {
					return fmt.Sprintf("[r.clone() for r in %s]", v.name)
				}
			case "Tree":
				if deep < 2 {
					return []string{fmt.Sprintf("One(%s, %d)", o.value("Room", deep+1), o.number()), fmt.Sprintf("Two(%s, %s)", o.value("Pair", deep+1), o.value("Rooms", deep+1))}[o.Intn(2)]
				}
			}
		}
	}
	return fmt.Sprintf("new%s(%d)", kind, o.number())
}

// call writes a call of a function of its own. What it changes is in no other argument.
func (o *ownerWriter) call(f writtenFn, deep int) (string, bool) {
	var args []string
	busy := map[*owned]bool{}
	for i, k := range f.kinds {
		switch f.modes[i] {
		case "mut ":
			v := o.pick(k, func(v *owned) bool { return v.isMut && !busy[v] })
			if v == nil || i > 0 {
				return "", false
			}
			busy[v] = true
			args = append(args, "mut "+v.name)
		case "":
			if v := o.pick(k, func(v *owned) bool { return !busy[v] }); v != nil && o.Intn(3) > 0 && len(busy) == 0 {
				args = append(args, v.name)
				continue
			}
			fallthrough
		default:
			if len(busy) > 0 {
				args = append(args, fmt.Sprintf("new%s(%d)", k, o.number()))
			} else {
				args = append(args, o.value(k, deep))
			}
		}
	}
	return f.name + "(" + strings.Join(args, ", ") + ")", true
}

func (o *ownerWriter) see(in int, v *owned) {
	if o.Intn(4) == 0 {
		o.line(in, "_ = see%s(%s)", v.kind, v.name)
	} else {
		o.line(in, "out.push(see%s(%s))", v.kind, v.name)
	}
}

func (o *ownerWriter) let(in int, kind, value string, isMut bool) *owned {
	v := &owned{name: o.name(), kind: kind, loops: o.loops, isMut: isMut}
	mut := ""
	if isMut {
		mut = "mut "
	}
	o.line(in, "%s%s = %s", mut, v.name, value)
	o.vars = append(o.vars, v)
	return v
}

// block writes statements. What is declared in it is read at its end, if it is there still.
func (o *ownerWriter) block(in, n int) {
	from := len(o.vars)
	for range n {
		if o.left--; o.left < 0 {
			break
		}
		o.statement(in)
	}
	for _, v := range o.vars[from:] {
		if !v.gone && v.name != "" {
			o.see(in, v)
		}
	}
	o.vars = o.vars[:from]
	o.line(in, "out.push(%d)", in)
}

// ways writes several blocks of which one runs. What one of them moves is gone after all.
func (o *ownerWriter) ways(bodies ...func()) {
	was := map[*owned]bool{}
	for _, v := range o.vars {
		was[v] = v.gone
	}
	gone := map[*owned]bool{}
	for _, body := range bodies {
		for v, g := range was {
			v.gone = g
		}
		body()
		for v := range was {
			gone[v] = gone[v] || v.gone
		}
	}
	for v := range was {
		v.gone = gone[v]
	}
}

func (o *ownerWriter) statement(in int) {
	changes := func(v *owned) bool { return v.isMut }
	switch o.Intn(21) {
	case 0, 1, 2:
		k := o.kind()
		o.let(in, k, o.value(k, 0), o.Intn(2) == 0)
	case 3, 4:
		k := o.kind()
		if v := o.pick(k, changes); v != nil {
			o.line(in, "%s = %s", v.name, o.value(k, 1))
		}
	case 5, 6:
		if v := o.pick("Room", changes); v != nil {
			o.line(in, []string{"%s.value.n = %d", "%s.value.names.push(text(%d))", "hang(mut %s, newRoom(%d))"}[o.Intn(3)], v.name, o.number())
		}
	case 7:
		if v := o.pick("Pair", changes); v != nil {
			o.line(in, "%s.a = %s", v.name, o.value("Room", 1))
			o.line(in, "%s.a.value.n = %d", v.name, o.number())
		}
	case 8:
		if v := o.pick("Rooms", changes); v != nil {
			o.line(in, "if len(%s) < 5:", v.name)
			o.line(in+1, "%s.push(%s)", v.name, o.value("Room", 1))
			o.line(in, "if len(%s) > 1:", v.name)
			o.line(in+1, "%s[%d].value.names.push(text(%d))", v.name, o.Intn(2), o.number())
			if o.Intn(2) == 0 {
				one := &owned{name: o.name(), kind: "Room"}
				o.line(in+1, "%s = %s[%d].clone()", one.name, v.name, o.Intn(2))
				o.see(in+1, one)
			}
		}
	case 9:
		if v := o.any(o.kind()); v != nil {
			o.see(in, v)
		}
	case 10, 11:
		o.line(in, "if n %% %d == %d:", 2+o.Intn(3), o.Intn(2))
		o.ways(func() {
			o.block(in+1, 1+o.Intn(3))
			if o.Intn(4) == 0 {
				o.finish(in + 1)
			}
		}, func() {
			if o.Intn(2) == 0 {
				o.line(in, "else:")
				o.block(in+1, 1+o.Intn(3))
			}
		})
	case 12, 13:
		o.loop(in)
	case 14:
		v := o.pick("Tree", func(v *owned) bool { return true })
		if v == nil {
			return
		}
		moves := !v.isLent && !v.isParam && v.loops == o.loops && o.Intn(3) == 0
		a, p, r := o.name(), o.name(), o.name()
		if moves {
			v.gone = true
			o.line(in, "match move %s:", v.name)
		} else {
			o.line(in, "match %s:", v.name)
		}
		is := v.gone
		v.gone = true // while a match looks into it, it cannot change
		o.line(in+1, "case Empty: out.push(0)")
		part := func(names, kinds []string) func() {
			return func() {
				from := len(o.vars)
				for i, n := range names {
					o.vars = append(o.vars, &owned{name: n, kind: kinds[i], loops: o.loops, isLent: !moves})
				}
				o.block(in+2, 1+o.Intn(3))
				for _, x := range o.vars[from:] {
					if !x.gone {
						o.see(in+2, x)
					}
				}
				o.vars = o.vars[:from]
			}
		}
		o.ways(func() {
			o.line(in+1, "case One(%s, _):", a)
			part([]string{a}, []string{"Room"})()
		}, func() {
			o.line(in+1, "case Two(%s, %s):", p, r)
			part([]string{p, r}, []string{"Pair", "Rooms"})()
		})
		v.gone = is
	case 15:
		if v := o.any(o.kind()); v != nil && o.talks {
			c, x := o.name(), o.name()
			o.line(in, "%s = spawn see%s(%s)", c, v.kind, v.name)
			o.line(in, "%s = %s.clone()", x, v.name)
			o.line(in, "out.push(see%s(%s))", v.kind, x)
			o.line(in, "out.push(%s.wait())", c)
		}
	case 16: // a call that changes something stands alone
		if len(o.fns) > 0 {
			if f := o.fns[o.Intn(len(o.fns))]; f.modes[0] == "mut " {
				if s, ok := o.call(f, 1); ok {
					o.let(in, f.result, s, false)
				}
			}
		}
	case 17: // what is in a Some that nobody needs any more
		k, w := o.kind(), o.name()
		if o.Intn(2) == 0 {
			o.line(in, "%s: Option[%s] = Some(%s)", w, ownedKinds[k], o.value(k, 1))
			o.line(in, "if %s is Some:", w)
		} else {
			o.line(in, "%s: Result[%s, int] = Ok(%s)", w, ownedKinds[k], o.value(k, 1))
			o.line(in, "if %s is Ok:", w)
		}
		x := &owned{name: o.name(), kind: k}
		o.line(in+1, "mut %s = %s.value.clone()", x.name, w)
		if k == "Room" {
			o.line(in+1, "%s.value.n = %d", x.name, o.number())
		}
		o.see(in+1, x)
		if o.Intn(2) == 0 {
			o.line(in+1, "out.push(1 if %s.value == %s else 0)", w, x.name)
		}
	case 19, 20: // several ways lead to the last case, which is there once if it has a match
		x := o.name()
		o.line(in, "match (sideOf(n), sideOf(n // %d)):", 2+o.Intn(3))
		body := func(most int) func() {
			return func() {
				o.block(in+2, 1+o.Intn(most))
				if o.Intn(5) == 0 {
					o.finish(in + 2)
				}
			}
		}
		o.ways(func() {
			o.line(in+1, "case (Left, Right):")
			body(2)()
		}, func() {
			o.line(in+1, "case (Both(%s), Left):", x)
			o.line(in+2, "out.push(%s)", x)
			body(2)()
		}, func() {
			o.line(in+1, "case _:")
			if o.Intn(4) > 0 {
				o.line(in+2, "match sideOf(n + %d):", o.Intn(3))
				o.line(in+3, "case Right: out.push(n)")
				o.line(in+3, "case _: out.push(7)")
			}
			body(4)()
		})
	case 18:
		if v := o.any("Pair"); v != nil {
			w := o.name()
			o.line(in, "%s: view Shared[Room] = %s.b", w, v.name)
			o.let(in, "Room", w+".clone()", true)
		}
	}
}

func (o *ownerWriter) loop(in int) {
	over := o.any("Rooms")
	if o.Intn(4) == 0 {
		turns := o.name()
		o.line(in, "mut %s = 0", turns)
		o.line(in, "while true:")
		o.line(in+1, "decreases 9 - %s", turns)
		o.line(in+1, "%s += 1", turns)
		o.loops++
		o.block(in+1, 1+o.Intn(3))
		o.line(in+1, "if %s > %d:", turns, o.Intn(3))
		o.block(in+2, 1+o.Intn(2))
		o.line(in+2, "break")
		o.block(in+1, 1+o.Intn(2))
		o.loops--
		return
	}
	if over == nil || o.Intn(3) == 0 {
		o.line(in, "for _ in range(%d):", 1+o.Intn(3))
		o.loops++
		o.inLoop(in+1, nil)
		o.loops--
		return
	}
	x := &owned{name: o.name(), kind: "Room", isLent: true}
	was, takes := over.gone, !over.isLent && !over.isParam && over.loops == o.loops && o.Intn(3) == 0
	over.gone = true
	if takes {
		x.isLent = false
		o.line(in, "for %s in move %s:", x.name, over.name)
	} else {
		o.line(in, "for %s in %s:", x.name, over.name)
	}
	o.loops++
	x.loops = o.loops
	o.vars = append(o.vars, x)
	o.inLoop(in+1, x)
	o.vars = o.vars[:len(o.vars)-1]
	o.loops--
	over.gone = was || takes
}

func (o *ownerWriter) inLoop(in int, x *owned) {
	o.block(in, 1+o.Intn(4))
	if x != nil && !x.gone {
		o.see(in, x)
	}
	if o.Intn(3) == 0 {
		o.line(in, "if len(out) > %d:", 5+o.Intn(30))
		if o.Intn(3) == 0 {
			o.ways(func() { o.finish(in + 1) }, func() {})
		} else {
			o.line(in+1, "%s", []string{"break", "continue"}[o.Intn(2)])
			o.line(in, "out.push(3)")
		}
	}
}

// finish writes a return.
func (o *ownerWriter) finish(in int) {
	if o.gives == "" {
		o.line(in, "return out")
		return
	}
	o.line(in, "return %s", o.value(o.gives, 0))
}

func (o *ownerWriter) function(i int) {
	f := writtenFn{name: fmt.Sprintf("g%d", i), result: o.kind()}
	o.vars, o.loops, o.gives, o.left = nil, 0, f.result, 5+o.Intn(6)
	var ps []string
	for k := range 1 + o.Intn(3) {
		mode, kind := []string{"", "", "move ", "mut "}[o.Intn(4)], o.kind()
		if mode == "mut " && k > 0 {
			mode = ""
		}
		v := &owned{name: o.name(), kind: kind, isLent: mode == "", isMut: mode == "mut ", isParam: mode == "mut "}
		o.vars = append(o.vars, v)
		f.kinds, f.modes = append(f.kinds, kind), append(f.modes, mode)
		ps = append(ps, mode+v.name+": "+ownedKinds[kind])
	}
	params := o.vars
	o.line(0, "fn %s(%s) -> %s:", f.name, strings.Join(ps, ", "), ownedKinds[f.result])
	o.line(1, "mut out: List[int] = []")
	o.line(1, "n = %d", o.number())
	for _, v := range params {
		o.line(1, "out.push(see%s(%s))", v.kind, v.name)
	}
	o.line(1, "if len(out) > 1000 or n > 1000:")
	o.line(2, "return new%s(1)", f.result)
	for range 2 + o.Intn(5) {
		if o.left--; o.left >= 0 {
			o.statement(1)
		}
	}
	for _, v := range o.vars[len(params):] {
		if !v.gone {
			o.see(1, v)
		}
	}
	o.finish(1)
	o.line(0, "")
	o.fns = append(o.fns, f)
}

func ownersProgram(r *rand.Rand) string {
	o := &ownerWriter{Rand: r, talks: r.Intn(3) == 0}
	o.b.WriteString(ownersHead)
	for i := range r.Intn(5) {
		o.function(i)
	}
	o.vars, o.loops, o.gives, o.left = nil, 0, "", 40
	o.line(0, "impl f(xs: List[int]) -> List[int]:")
	o.line(1, "mut out: List[int] = []")
	o.line(1, "n = len(xs)")
	for _, k := range []string{"Room", "Pair", "Rooms", "Tree"} {
		o.let(1, k, fmt.Sprintf("new%s(%d)", k, 5+o.number()), true)
	}
	for range 4 + r.Intn(12) {
		o.statement(1)
	}
	for _, v := range o.vars {
		if !v.gone {
			o.line(1, "out.push(see%s(%s))", v.kind, v.name)
		}
	}
	o.line(1, "out.push(n)")
	o.line(1, "return out")
	return o.b.String()
}

// Programs whose values have several owners give what the interpreter gives, which copies all
// that they say, and give up all that they have, also if any of their allocations fails. PROGRAMS
// and SEED are as for TestRandomPrograms.
func TestRandomOwners(t *testing.T) {
	t.Parallel()
	count, first := 60, 0
	if n, err := strconv.Atoi(os.Getenv("PROGRAMS")); err == nil {
		count = n
	}
	if n, err := strconv.Atoi(os.Getenv("SEED")); err == nil {
		first = n
	}
	target, ran := tested(t), make(chan bool, count)
	t.Run("all", func(t *testing.T) {
		for i := range count {
			seed := first + i
			t.Run(strconv.Itoa(seed), func(t *testing.T) {
				t.Parallel()
				ran <- ownersAgree(t, int64(seed), target)
			})
		}
	})
	close(ran)
	good := 0
	for is := range ran {
		if is {
			good++
		}
	}
	if good < count*2/3 {
		t.Errorf("only %d of %d programs ran, so this says little", good, count)
	}
}

func ownersAgree(t *testing.T, seed int64, target string) bool {
	r := rand.New(rand.NewSource(seed))
	var without []string
	for _, p := range ir.Passes {
		if r.Intn(4) == 0 {
			without = append(without, p)
		}
	}
	code := ownersProgram(r)
	xs := make([]int64, r.Intn(5))
	exe, starves := filepath.Join(t.TempDir(), "f"), r.Intn(3) == 0
	wrong := func(code string) (says string, ran bool) {
		defer func() {
			if why := recover(); why != nil {
				says, ran = fmt.Sprint(why), true
			}
		}()
		return unlike(t, exe, code, xs, starves, native.Options{CheckMemory: true, Target: target, Without: without, Starve: starves, Spills: spilled(seed)})
	}
	says, ran := wrong(code)
	if !ran {
		t.Skip(says)
	} else if says != "" {
		code = shorter(code, func(code string) bool { says, ran := wrong(code); return ran && says != "" })
		says, _ = wrong(code)
		t.Errorf("seed %d, without %v, with memory that ends %v: %s\nf(%v)\n%s", seed, without, starves, says, xs, code)
	}
	return ran
}
