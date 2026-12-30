package toolchain

import (
	"fmt"
	"maps"
	"math/rand"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/ir"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/std"
)

const (
	partChain = "type Chain = End | Link(part: Rec, n: int) implements Clone\n"
	partRec   = "type Rec(note: bytes, sub: Sub, chain: Chain, more: Option[bytes], n: int) implements Clone\n"
)

const randomParts = `type Sub(a: bytes, b: List[bytes], k: int) implements Clone
fn text(n: int) -> bytes:
    mut out: bytes = []
    for i in range(n % 7 + 1 if n > 0 else 1):
        out.push('a' + i)
    return out
fn sub(n: int) -> Sub:
    return Sub(text(n), [text(n + 1), text(2)], n)
fn chain(n: int) -> Chain:
    return Link(Rec(text(n), sub(1), End, None, n), n) if n % 3 == 0 else End
fn rec(n: int) -> Rec:
    return Rec(text(n), sub(n), chain(n), more(n), n)
fn more(n: int) -> Option[bytes]:
    return Some(text(n)) if n % 2 == 0 else None
fn count(c: Chain) -> int:
    match c:
        case End: return 0
        case Link(part, n): return len(part.note) + n
fn eatBytes(move x: bytes) -> int:
    mut mine = x
    mine.push('z')
    return len(mine)
fn eatSub(move x: Sub) -> int:
    b = x.b
    return len(b) + len(x.a) + x.k
fn eatChain(move x: Chain) -> int:
    match move x:
        case End: return 1
        case Link(part, n):
            note = part.note
            return len(note) + n + part.sub.k
fn eatMore(move x: Option[bytes]) -> int:
    return len(x.value) if x is Some else 9
fn eatList(move x: List[bytes]) -> int:
    mut mine = x
    mine.push(text(3))
    return len(mine)
fn eatRec(move x: Rec) -> int:
    y = x.with(note = text(5), n = min(x.n, 1000))
    return len(y.note) + len(y.sub.b) + y.n
fn tookBytes(move x: bytes) -> int:
    return len(x)
fn tookSub(move x: Sub) -> int:
    return tookBytes(x.a) + len(x.b) + x.k
fn tookChain(move x: Chain) -> int:
    match move x:
        case End: return 1
        case Link(part, n): return tookSub(part.sub) + len(part.note) + n
fn tookMore(move x: Option[bytes]) -> int:
    return len(x.value) if x is Some else 9
fn tookList(move x: List[bytes]) -> int:
    return len(x)
fn tookRec(move x: Rec) -> int:
    return tookSub(x.sub) + len(x.note)
fn given[T](move x: T, by: fn(move T) -> int) -> int:
    return by(x)
fn givenLate[T](move x: T, by: fn(move T) -> int, n: int) -> int:
    mut before = text(n)
    if n % 5 == 0:
        return len(before)
    got = by(x)
    before.append(text(n))
    return got + len(before)
fn givenTwo[T](move x: T, move y: Rec, by: fn(move T, move Rec) -> int) -> int:
    mut before = text(3)
    before.push('a')
    return by(x, y) + len(before)
fn grow(mut xs: List[bytes], n: int):
    xs.push(text(n))
    xs.push(text(n + 1))
fn both(a: Option[bytes], b: Chain, n: int) -> int:
    match (a, b, n):
        case (Some(x), Link(part, k), _): return len(x) + len(part.note) + k
        case (None, End, 0 | 1): return 100
        case (Some(x), _, k) if k > 2: return len(x)
        case (_, End, _): return 200
        case _: return 300
`

const partedTypes = `type Sub(a: bytes, b: List[bytes]) implements Clone
type Pair(one: bytes, two: bytes, sub: Sub, n: int)
type Deep(next: Hole, note: bytes)
type Hole = Empty | Full(of: Deep)
type Holder(deep: Deep, n: int)
type Small(n: int, note: bytes):
    invariant self.n > 0
type Way = Left(x: bytes) | Right
fn pair() -> Pair:
    return Pair("a".clone(), "b".clone(), Sub("c".clone(), []), 1)
fn eat(move x: bytes) -> int:
    mut mine = x
    mine.push('z')
    return min(len(mine), 100)
fn eatPair(move x: Pair) -> int:
    return x.n
fn eatTwo(move x: bytes, move y: bytes) -> int:
    return min(len(x), 100) + min(len(y), 100)
fn seen(p: Pair) -> int:
    return p.n
fn say(n: int) -> int:
    ensure result == n
    mut k = 0
    k = n
    return k
fn read(x: view bytes, move y: bytes) -> int:
    return min(len(x), 100) + min(len(y), 100)
`

// What was moved is never read or given up again, whatever way leads there.
func TestPartsThatCannotMove(t *testing.T) {
	t.Parallel()
	in := func(body string) string {
		return partedTypes + "fn f(n: int) -> int:\n    ensure true\n    mut p = pair()\n" + body
	}
	with := func(params, body string) string {
		return partedTypes + "fn f(" + params + ") -> int:\n    ensure true\n    mut of = 0\n    of += 1\n    _ = say(of)\n" + body
	}
	refusals(t, []refusal{
		{"moved: p.one was moved", in("    x = eat(p.one)\n    return eat(p.one) + x\n")},
		{"moved: p.one was moved", in("    x = eat(p.one)\n    return min(len(p.one), 9) + x\n")},
		{"moved: p.one was moved", in("    x = p.one\n    p.one.push('a')\n    return eat(x)\n")},
		{"moved: p.one was moved", in("    return eatTwo(p.one, p.one)\n")},
		{"moved: a part of p was moved, so only its other fields can be used", in("    x = eat(p.one)\n    return seen(p) + x\n")},
		{"moved: a part of p was moved", in("    x = eat(p.one)\n    return eatPair(p) + x\n")},
		{"moved: a part of p was moved", in("    x = eat(p.one)\n    q = p.clone()\n    return q.n + x\n")},
		{"moved: a part of p was moved", in("    x = eat(p.sub.a)\n    q = p\n    return q.n + x\n")},
		{"moved: a part of p.sub was moved", in("    x = eat(p.sub.a)\n    q = p.sub\n    return eat(q.a) + x\n")},
		{"moved: p.sub was moved", in("    q = p.sub\n    return eat(p.sub.a) + eat(q.a)\n")},
		{"moved: p was moved", in("    q = p\n    return eat(p.one) + q.n\n")},
		{"moved: a part of p was moved", in("    x = eat(p.one)\n    match p:\n        case Pair(_, two, _, _): return min(len(two), 9) + x\n")},
		{"moved: a part of p was moved", in("    x = eat(p.one)\n    match move p:\n        case Pair(_, two, _, _): return eat(two) + x\n")},
		{"moved: a part of p is moved inside the loop", in("    mut x = 0\n    for _ in range(3):\n        x = eat(p.one)\n    return x\n")},
		{"moved: p.two is moved inside the loop", in("    mut x = eat(p.one)\n    for _ in range(3):\n        x = eat(p.two)\n    return x\n")},
		{"moved: a part of p was moved, and the code after the loop may need it", in("    mut x = 0\n    for i in range(3):\n        x = eat(p.one)\n        if i == n:\n            break\n        return x\n    return x + p.n\n")},
		{"moved: a part of p was moved, and the code of the next round may need it", in("    mut x = 0\n    for i in range(3):\n        x = eat(p.one)\n        if i == n:\n            continue\n        return x\n    return x\n")},
		{"moved: p.one was moved", in("    mut x = 0\n    if n > 3:\n        x = eat(p.one)\n    else:\n        x = eat(p.sub.a)\n        x = eat(p.one)\n    return x + eat(p.one)\n")},
		{"moved: p was moved", in("    mut x = 0\n    if n > 3:\n        x = eat(p.one)\n    return x + eat(p.two)\n")},
		{"moved: p was moved", in("    mut x = 0\n    if n > 3:\n        x = eat(p.one)\n    return x + p.n\n")},
		{"moved: the right side of and/or may not run", in("    return 1 if n > 3 and eat(p.one) > 2 else 0\n")},
		{"moved: a loop condition cannot move a value", in("    mut x = 0\n    while x < 3 + eat(p.one):\n        decreases 9 - x\n        x += 1\n    return x\n")},
		{"moved: p.one was moved", in("    x = eat(p.one)\n    p.one = \"new\".clone()\n    return x\n")},
		{"p.one is moved by the same statement", in("    p.one = p.one\n    return p.n\n")},
		{"moved: a part cannot be moved out of p, which is only lent here; x: view bytes = p.one looks at it, and to own it clone it", with("p: Pair", "    x = p.one\n    return eat(x)\n")},
		{"moved: a part cannot be moved out of p, which is only lent here; clone it", with("p: Pair", "    return eat(p.one)\n")},
		{"moved: a part cannot be moved out of p, which is only lent here; clone it", with("p: Pair", "    mut x = p.one\n    x.push('a')\n    return eat(x)\n")},
		{"moved: a part cannot be moved out of p; use replace, pop or clone", with("mut p: Pair", "    return eat(p.one)\n")},
		{"moved: a part cannot be moved out of xs; use replace, pop or clone", with("move xs: List[Pair]", "    return eat(xs[0].one) if len(xs) > 0 else 0\n")},
		{"moved: a part cannot be moved out of w; match move w: gives it away in case Left(x), and w.x.clone() copies it", with("move w: Way", "    return eat(w.x) if w is Left else 0\n")},
		{"borrowed: p.two cannot move while a match looks inside p", in("    match p:\n        case Pair(one, _, _, _): return eat(p.two) + min(len(one), 9)\n")},
		{"ended-view: v looks into memory that was moved away", in("    v = p.one[0:1]\n    x = eat(p.one)\n    return min(len(v), 9) + x\n")},
		{"ended-view: v looks into memory that was moved away", in("    v: view Pair = p\n    x = eat(p.one)\n    return v.n + x\n")},
		{"moved: p.one is moved by the same statement", in("    return min(len([p.one[0:1]]), 9) + n if n < 9 else read(p.one[0:1], p.one)\n")},
		{"lies in memory of its own", with("move h: Holder", "    match move h:\n        case Holder(deep, n): return eat(deep.note) + n\n") + "fn g(move h: Deep) -> int:\n    ensure true\n    match move h:\n        case Deep(Full(of), _):\n            return eat(of.note)\n        case Deep(Empty, _): return 0\nfn k(move h: Far) -> int:\n    ensure true\n    return eat(h.near.note)\ntype Far(near: Near, note: bytes)\ntype Near(way: Back, note: bytes)\ntype Back = Nowhere | There(far: Far)\n"},
		{"moved: with moves the other fields, and p does not belong to this function, so its field two cannot move; write p.clone().with(...)", with("p: Pair", "    q = p.with(one = \"x\".clone())\n    return q.n\n")},
		{"p is lent to change it, so its field one cannot move into another value; give the field a new value instead, as in p.n = ...", with("mut p: Pair", "    q = p.with(n = 3)\n    return q.n\n")},
		{"moved: a part of p was moved", in("    q = p.with(n = 3)\n    return seen(p) + q.n\n")},
		{"moved: p.two was moved", in("    x = eat(p.two)\n    q = p.with(n = 3)\n    return q.n + x\n")},
		{"moved: p.one was moved", in("    q = p.with(two = p.one)\n    return q.n\n")},
		{"type: Pair has no field three", in("    q = p.with(three = 3)\n    return q.n\n")},
		{"unproved: ", partedTypes + "fn f(move s: Small, k: int) -> Small:\n    ensure true\n    return s.with(n = k)\n"},
		{"borrowed: a cannot move while a match looks inside it", with("move a: Way, b: Way", "    match (a, b):\n        case (Left(x), Left(_)):\n            c = a\n            return min(len(x), 9) + (1 if c is Left else 0)\n        case _: return 0\n")},
		{"moved: x is borrowed", with("move a: Way, b: Way", "    match (a, b):\n        case (Left(x), Left(_)): return eat(x)\n        case _: return 0\n")},
		{"missing-case: the match does not cover (Right, Right)", with("a: Way, b: Way", "    match (a, b):\n        case (Left(_), _) | (_, Left(_)): return 0\n")},
		{"type: 2 values stand behind match, and this pattern is for 3", with("a: Way, b: Way", "    match (a, b):\n        case (Left(_), _, _): return 0\n        case _: return 1\n")},
		{"type: 2 values stand behind match, so this needs a pattern for each", with("a: Way, b: Way", "    match (a, b):\n        case Left(_): return 0\n        case _: return 1\n")},
	})
}

// A value that something else in the same expression still looks at cannot move, in
// whatever order the program text has them.
func TestMovesBesideReads(t *testing.T) {
	t.Parallel()
	const start = partedTypes + `type Look(part: view bytes, whole: bytes)
fn longer(move x: bytes) -> bytes:
    mut mine = x
    mine.push('z')
    return mine
fn cut(x: bytes) -> view bytes:
    return x[0:1]
fn f(n: int) -> int:
    ensure true
    s: bytes = "abc".clone()
`
	refusals(t, []refusal{
		{"moved: s is read and moved by one expression", start + "    p = Look(s[0:1], s)\n    return min(len(p.part), 9) + n % 9\n"},
		{"moved: s is read and moved by one expression", start + "    p = Look(cut(s), s)\n    return min(len(p.part), 9) + n % 9\n"},
		{"moved: s was moved away at line 38 before this reads it", start + "    return 1 if s == longer(s) else n\n"},
		{"moved", start + "    return 1 if longer(s) == s else n\n"},
	})
}

const partedRuns = partedTypes + `type Options(names: List[bytes], out: bytes, size: int, isOn: bool) implements Clone:
    invariant 0 <= self.size <= 1000
type Numbers(a: int, isOn: bool)
type Two(left: Way, n: int)
fn options(n: int) -> Options:
    return Options([n.decimal()], "out".clone(), 3, n > 3)
fn parted(n: int) -> (List[bytes], int):
    o = options(n)
    return (o.names, o.size)
fn direct(n: int) -> bytes:
    return options(n).out
fn sized(move o: Options, n: int) -> Options:
    return o.with(size = min(max(n, 0), 1000))
fn joined(move o: Options, n: int) -> Options:
    p = o.with(out = longest(o.names), size = min(len(o.names), 1000))
    return p.with(isOn = n == 7, names = [p.out.clone(), "new".clone()])
fn longest(names: List[bytes]) -> bytes:
    return names[0].clone() if len(names) > 0 else []
fn lentNumbers(p: Numbers) -> Numbers:
    return p.with(a = 5)
fn way(n: int) -> Way:
    return Left(n.decimal()) if n > 3 else Right
fn beside(a: Way, b: Way, n: int) -> int:
    match (a, b, n):
        case (Left(x), Left(y), _) if x == y: return 1
        case (Left(x), Left(y), _): return min(len(x), 10) + 10 * min(len(y), 10)
        case (Right, Left(_), 7 | 8): return 2
        case (Right, _, k): return k % 100
        case _: return 3
fn ofParts(t: Two, move b: Way) -> int:
    r = match (t.left, b):
        case (Left(x), Right): min(len(x), 10)
        case (_, other): 4 if other is Left else 5
    match move b:
        case Left(x): return min(eat(x), 100) + min(r, 10)
        case Right: return r
fn made(n: int) -> bytes:
    match (way(n), way(n // 2)):
        case (Left(x), Right): return x
        case (x, Left(y)): return y if x is Right else "both".clone()
        case (Right, Right): return "none".clone()
fn taken(move a: Way, move b: Way) -> bytes:
    match move (a, b):
        case (Left(x), Left(y)):
            mut out = x
            out.append(y)
            return out
        case (rest, Right): return "r".clone() if rest is Right else "l".clone()
        case (Right, Left(y)): return y
impl run(n: int) -> bytes:
    mut out: bytes = []
    names, size = parted(n)
    out.append(names[0] if len(names) > 0 else "")
    out.append(f" {size} {direct(n)}")
    mut o = sized(options(n), n * 5 if 0 <= n < 1000 else 0)
    out.append(f" {o.size} {min(len(o.names), 9)}")
    o = joined(o, n)
    out.append(f" {o.out} {o.size} {o.isOn} {min(len(o.names), 9)}")
    o = o.clone().with(size = o.size)
    out.append(f" {lentNumbers(Numbers(1, true)).a}")
    out.append(f" {beside(way(7), way(7), 1)} {beside(way(7), way(12), 1)} {beside(Right, way(7), n)} {beside(Right, Right, 55)} {beside(way(4), Right, 1)}")
    out.append(f" {ofParts(Two(way(9), 1), Right)} {ofParts(Two(Right, 1), way(77))}")
    out.append(f" {made(n)} {made(9)} {made(1)} {taken(way(5), way(6))} {taken(way(5), Right)} {taken(Right, way(8))}")
    return out
`

func TestPartsMove(t *testing.T) {
	t.Parallel()
	runsAlike(t, "fn run(n: int) -> bytes:\n    ensure true\n", partedRuns, "7 3 out 35 1 7 1 true 2 5 1 21 2 55 3 1 7 7 both none 56 l 8")
}

// A type that does something when it is given up keeps its fields until then.
func TestPartsOfWhatCloses(t *testing.T) {
	t.Parallel()
	files := map[string]string{"spec.sa": "fn run(n: int) -> int:\n    ensure true\n", "a.sa": guardedStart + `
fn work(n: int) -> int:
    door = Door.new(n % 3)
    note = door.note
    return len(note)
`}
	if _, d := frontend.Load(&frontend.Package{Files: files, Std: true, Shown: true}, std.Module); d == nil || !strings.Contains(d.Message, "door.note cannot leave door, because a Door does something when it is given up") {
		t.Error(d)
	}
}

// What each way of an if has moved is gone behind it, also where one push stands for
// that of each way.
func TestMovesBeforeOnePush(t *testing.T) {
	t.Parallel()
	const code = `
fn eat(move x: bytes) -> int:
    mut mine = x
    mine.push('z')
    return len(mine)
fn made(n: int) -> bytes:
    mut out: bytes = []
    out.push(n % 9)
    return out
impl f(xs: List[int]) -> List[int]:
    mut out: List[int] = []
    b = made(3)
    if len(xs) % 3 == 0:
        out.push(eat(b))
    else:
        out.push(eat(b) + 1)
    c = made(4)
    out.push(eat(c))
    return out
`
	if wrong, ran := unlike(t, filepath.Join(t.TempDir(), "f"), code, []int64{0}, true, native.Options{CheckMemory: true, Target: tested(t), Starve: true}); wrong != "" || !ran {
		t.Error(wrong)
	}
}

// parting writes programs that take records apart. What a variable has left is
// kept as the checker does it, so that nearly every program is accepted.
type parting struct {
	*rand.Rand
	strings.Builder
	live  map[string]bool
	names int
	loops int
}

var partsOfRec = map[string][]string{"": {"note", "sub", "chain", "more"}, "sub": {"a", "b"}}

var kindOfPart = map[string]string{"": "Rec", "note": "Bytes", "sub": "Sub", "chain": "Chain", "more": "More", "sub/a": "Bytes", "sub/b": "List"}

func (p *parting) line(depth int, form string, args ...any) {
	fmt.Fprintf(p, strings.Repeat("    ", depth)+form+"\n", args...)
}

func splitPart(path string) (root, part string) {
	root, part, _ = strings.Cut(path, "/")
	return root, part
}

// whole lists what can move: that of which nothing has.
func (p *parting) whole() (out []string) {
	for _, n := range slices.Sorted(maps.Keys(p.live)) {
		if strings.HasSuffix(n, "/") {
			continue
		}
		out = append(out, n)
		root, part := splitPart(n)
		for _, f := range partsOfRec[part] {
			if part != "" {
				f = part + "/" + f
			}
			out = append(out, root+"/"+f)
			for _, g := range partsOfRec[f] {
				out = append(out, root+"/"+f+"/"+g)
			}
		}
	}
	slices.Sort(out)
	return slices.Compact(out)
}

func (p *parting) take(path string) {
	root, part := splitPart(path)
	for at := ""; at != part; {
		of, next := root, part
		if at != "" {
			of += "/" + at
		}
		if p.live[of] {
			delete(p.live, of)
			p.live[of+"/"] = true
			for _, f := range partsOfRec[at] {
				p.live[of+"/"+f] = true
			}
		}
		if at == "" {
			next, _, _ = strings.Cut(part, "/")
		}
		at = next
	}
	delete(p.live, path)
}

func (p *parting) forget(root string) {
	maps.DeleteFunc(p.live, func(n string, _ bool) bool { r, _ := splitPart(n); return r == root })
}

func (p *parting) statement(depth int) {
	have := p.whole()
	if len(have) == 0 {
		p.renew(depth, "a")
		return
	}
	path := have[p.Intn(len(have))]
	root, part := splitPart(path)
	kind, text := kindOfPart[part], strings.ReplaceAll(path, "/", ".")
	switch k := p.Intn(20); {
	case k < 4:
		p.line(depth, "out.push(eat%s(%s))", kind, text)
		p.take(path)
	case k == 4:
		p.names++
		p.line(depth, "x%d = %s", p.names, text)
		p.line(depth, "out.push(eat%s(x%d.clone()))", kind, p.names)
		p.take(path)
	case k == 5 && kind == "List":
		p.line(depth, "grow(mut %s, %d)", text, p.Intn(9))
	case k == 5 && kind == "Bytes":
		p.line(depth, "%s = text(%d)", text, p.Intn(9))
	case k == 6 && kind == "Rec":
		p.line(depth, "%s = %s.with(sub = Sub(%s.note.clone(), %s.sub.b, 4), n = %d)", root, root, root, root, p.Intn(9))
	case k == 6 && kind == "Sub" && p.live[root]:
		p.line(depth, "%s = %s.with(sub = %s.with(a = text(%d)))", root, root, text, p.Intn(9))
	case k == 7:
		p.renew(depth, string(rune('a'+p.Intn(3))))
	case k == 8 && depth < 4:
		p.either(depth)
	case k == 9 && depth < 4:
		taken := p.Intn(2) == 0 // from a list that the loop has for its own
		if taken {
			p.line(depth, "for at%d, w%d in move [rec(%d), rec(%d), rec(%d)]:", p.names, p.names+1, p.Intn(9), p.Intn(9), p.Intn(9))
			if p.Intn(3) == 0 {
				p.line(depth+1, "if len(xs) %% 3 == at%d:", p.names)
				p.line(depth+2, []string{"break", "continue", "return out"}[p.Intn(3)])
			}
		} else {
			p.line(depth, "for at%d in range(%d):", p.names, 1+p.Intn(3))
		}
		p.names++
		v := fmt.Sprintf("v%d", p.names)
		outer := p.live
		p.live = map[string]bool{v: true}
		if taken {
			p.line(depth+1, "mut %s = w%d", v, p.names)
		} else {
			p.line(depth+1, "mut %s = rec(at%d + %d)", v, p.names-1, p.Intn(5))
		}
		p.loops++
		for range 1 + p.Intn(4) {
			if p.live[v] || p.live[v+"/"] {
				p.statement(depth + 1)
			}
		}
		p.loops--
		p.line(depth+1, "%s = rec(3)", v)
		p.line(depth+1, "out.push(%s.n)", v)
		p.live = outer
	case k == 10 && kind == "More":
		p.line(depth, "out.push(both(%s, chain(%d), %d))", text, p.Intn(9), p.Intn(4))
	case k == 11 && p.loops > 0:
		p.line(depth, "if len(xs) > %d:", p.Intn(9))
		p.line(depth+1, []string{"break", "continue"}[p.Intn(2)])
	case k == 12:
		by := []string{"took" + kind, "fn(v) = took" + kind + "(v)", fmt.Sprintf("fn(v) = %d", p.Intn(9)), "fn(v) = took" + kind + "(v.clone())"}[p.Intn(4)]
		if p.Intn(2) == 0 {
			p.line(depth, "out.push(given(%s, %s))", text, by)
		} else {
			p.line(depth, "out.push(givenLate(%s, %s, %d))", text, by, p.Intn(9))
		}
		p.take(path)
	case k == 13:
		by := []string{"tookRec(w)", "took" + kind + "(v)", "took" + kind + "(v) + tookRec(w)", "given(v, fn(u) = 1) + w.n", "given(w, fn(u) = tookRec(u))"}[p.Intn(5)]
		p.line(depth, "out.push(givenTwo(%s, rec(%d), fn(v, w) = %s))", text, p.Intn(9), by)
		p.take(path)
	case k == 14:
		p.line(depth, "out.push(given(%s, fn(v) = given(v, took%s)))", text, kind)
		p.take(path)
	case k == 15 && kind == "List":
		p.names++
		p.line(depth, "x%d = [%s for v in move %s%s]", p.names, []string{"v", "[v.clone(), v]", "tookBytes(v)", "v.clone()"}[p.Intn(4)], text, []string{"", " if len(v) > 3", " if len(v) % 2 == 0"}[p.Intn(3)])
		p.line(depth, "out.push(len(x%d))", p.names)
		p.take(path)
	case k == 16:
		p.names++
		p.line(depth, "x%d = [%s for v in move [rec(%d), rec(%d), rec(%d)]%s]", p.names, []string{"v", "tookRec(v)", "v.sub", "Some(v.note)", "tookSub(v.sub)"}[p.Intn(5)], p.Intn(9), p.Intn(9), p.Intn(9), []string{"", " if v.n > 3", " if v.more is Some"}[p.Intn(3)])
		p.line(depth, "out.push(len(x%d))", p.names)
	case k >= 18:
		p.takes(depth)
	case k == 17:
		p.line(depth, "if len(xs) == %d:", p.Intn(9))
		p.line(depth+1, "return out")
	default:
		p.line(depth, "out.push(eat%s(%s.clone()))", kind, text)
	}
}

// takes makes a list and takes its elements in a loop right behind that. They differ from round to
// round of a loop around it, so that one which is given twice or never shows in the result.
func (p *parting) takes(depth int) {
	p.names++
	list, at := fmt.Sprintf("m%d", p.names), fmt.Sprintf("n%d", p.names)
	kind := []string{"rec(%s)", "text(%s)", "sub(%s)", "more(%s)", "[text(%s)]"}[p.Intn(5)]
	size := map[string]string{"rec(%s)": "tookRec", "text(%s)": "tookBytes", "sub(%s)": "tookSub", "more(%s)": "tookMore", "[text(%s)]": "tookList"}[kind]
	one := func() string { return fmt.Sprintf(kind, fmt.Sprintf("%s + %d", at, p.Intn(9))) }
	p.line(depth, "%s = len(out)", at)
	first := []string{one(), one(), one()}[:1+p.Intn(3)]
	p.line(depth, "mut %s = [%s]", list, strings.Join(first, ", "))
	for range p.Intn(3) {
		p.line(depth, "%s.push(%s)", list, one())
	}
	if p.Intn(2) == 0 {
		p.line(depth, "for v in move %s:", list)
		p.line(depth+1, "out.push(%s(v))", size)
		return
	}
	p.line(depth, "for v in [%s(v) for v in move %s]:", size, list)
	p.line(depth+1, "out.push(v)")
}

func (p *parting) renew(depth int, name string) {
	if p.loops > 0 { // the names around a loop are not there
		for _, n := range slices.Sorted(maps.Keys(p.live)) {
			name, _ = splitPart(n)
			break
		}
		if len(p.live) == 0 {
			p.line(depth, "out.push(1)")
			return
		}
	}
	p.line(depth, "%s = rec(%d)", name, p.Intn(12))
	p.forget(name)
	p.live[name] = true
}

func (p *parting) either(depth int) {
	start := maps.Clone(p.live)
	p.line(depth, "if len(xs) %% %d == 0:", 2+p.Intn(3))
	block := func() {
		for range 1 + p.Intn(3) {
			p.statement(depth + 1)
		}
	}
	block()
	first := p.live
	p.live = maps.Clone(start)
	if p.Intn(2) == 0 {
		p.line(depth, "else:")
		block()
	}
	maps.DeleteFunc(p.live, func(n string, _ bool) bool { return !first[n] })
}

// Records of which parts move away, in any order and on some of several ways, are
// freed once, also when a coroutine runs out of memory on the way.
func TestRandomPartsOfRecords(t *testing.T) {
	t.Parallel()
	target := tested(t)
	count, first := 20, 0
	if n, err := strconv.Atoi(os.Getenv("PROGRAMS")); err == nil {
		count = n / 2 // each is made twice, and runs until no allocation is left to fail
	}
	if n, err := strconv.Atoi(os.Getenv("SEED")); err == nil {
		first = n
	}
	long := allowTooLong(t, 2*count)
	for seed := first; seed < first+count; seed++ {
		t.Run(fmt.Sprint(seed), func(t *testing.T) {
			t.Parallel()
			r := rand.New(rand.NewSource(int64(seed)))
			p := &parting{Rand: r, live: map[string]bool{"a": true, "b": true, "c": true}}
			// The one that stands first has the other in memory of its own.
			types := partRec + partChain
			if seed%2 == 0 {
				types = partChain + partRec
			}
			p.WriteString(types + randomParts + "\nimpl f(xs: List[int]) -> List[int]:\n    mut out: List[int] = []\n    mut a = rec(3)\n    mut b = rec(4)\n    mut c = rec(6)\n")
			for range 4 + r.Intn(14) {
				p.statement(1)
			}
			p.WriteString("    return out\n")
			xs := make([]int64, r.Intn(9))
			var without []string
			for _, pass := range ir.Passes {
				if r.Intn(4) == 0 {
					without = append(without, pass)
				}
			}
			exe := filepath.Join(t.TempDir(), "f")
			code := readAll(p.String())
			for _, starves := range []bool{false, true} {
				if wrong, ran := unlike(t, exe, code, xs, starves, native.Options{CheckMemory: true, Target: target, Starve: starves, Without: without, Spills: spilled(int64(seed))}); !long.is(wrong, ran) && (wrong != "" || !ran) {
					t.Errorf("seed %d, starves %v, without %v: %s\nf(%v)\n%s", seed, starves, without, wrong, xs, code)
				}
			}
		})
	}
}
