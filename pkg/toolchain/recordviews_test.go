package toolchain

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

const recordViewSpec = `type Tree = Leaf(n: int) | Fork(name: bytes, kids: List[Tree]) implements Clone
type Pair[T](key: bytes, value: T)

fn f(s: bytes) -> bytes:
    ensure true

fn named(t: Tree, name: bytes) -> Option[Tree]:
    ensure result is None or (t is Fork and result.value in t.kids)

fn first(t: Tree) -> Tree:
    return t.kids[0] if t is Fork and len(t.kids) > 0 else Leaf(7)

fn depth(t: Tree) -> int:
    ensure result >= 0

fn found[T](ps: List[Pair[T]], key: bytes) -> Option[T]:
    ensure result is None or any(p.key == key and p.value == result.value for p in ps)
`

const recordViews = `impl named(t: Tree, name: bytes) -> Option[view Tree] from t:
    match t:
        case Fork(_, kids):
            for i in range(len(kids)):
                match kids[i]:
                    case Fork(n, _):
                        if n == name:
                            return Some(kids[i])
                    case Leaf(_):
                        pass
        case Leaf(_):
            pass
    return None

impl first(t: Tree) -> view Tree:
    match t:
        case Fork(_, kids):
            if len(kids) > 0:
                return kids[0]
        case Leaf(_):
            pass
    return Leaf(7)

impl depth(t: Tree) -> int:
    kid = first(t)
    if kid is Leaf:
        return 1
    return 2

impl found[T](ps: List[Pair[T]], key: bytes) -> Option[view T] from ps:
    for i in range(len(ps)):
        if ps[i].key == key:
            return Some(ps[i].value)
    return None

fn shown(mut out: bytes, t: Tree):
    ensure true
    match t:
        case Fork(name, _):
            out.append(name)
        case Leaf(n):
            if 0 <= n <= 9:
                out.push('0' + n)

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    t = Fork("top", [Leaf(3), Fork(s.clone(), [Leaf(1)]), Fork("c", [])])
    match named(t, s):
        case Some(kid):
            shown(mut out, kid)
            inner = first(kid)
            shown(mut out, inner)
            shown(mut out, first(inner))
            mut many: List[view Tree] = [kid, inner]
            many.push(first(t))
            for i in range(len(many)):
                shown(mut out, many[i])
            again = kid.clone()
            if again == kid and again != inner:
                out.append(" same")
        case None:
            out.append("none")
    match first(t):
        case Leaf(n):
            if n == 3:
                out.append(" three")
        case _:
            pass
    ps = [Pair("a", 5), Pair("b", 6)]
    match found(ps, "b"):
        case Some(n):
            if n == 6:
                out.append(" six")
        case None:
            pass
    qs = [Pair("a", "xyz")]
    match found(qs, "a"):
        case Some(n):
            out.append(n)
            kept = n.clone()
            out.append(kept)
        case None:
            pass
    ts = [Pair("a", Fork("deep", []))]
    match found(ts, "a"):
        case Some(n):
            shown(mut out, n)
        case None:
            pass
    return out
`

// A view of a value of a declared type copies nothing and frees nothing.
func TestViewsOfRecords(t *testing.T) {
	t.Parallel()
	exe := program(t, recordViews, recordViewSpec, "f")
	in := filepath.Join(t.TempDir(), "in")
	if err := os.WriteFile(in, []byte("hello"), 0o644); err != nil {
		t.Fatal(err)
	}
	if out, err := output(t, exe, in); err != nil || out != "hello17hello13 same three sixxyzxyzdeep" {
		t.Fatal(out, err)
	}
}

func TestViewsOfRecordsEnd(t *testing.T) {
	t.Parallel()
	head := recordViews[:strings.Index(recordViews, "impl f(")]
	for _, x := range []struct{ code, says string }{
		{"mut ts: List[Tree] = [Leaf(1)]\n    kid: view Tree = ts[0]\n    ts.push(Leaf(2))\n    if kid is Leaf:\n        return []", "was changed"},
		{"mut t = Fork(\"x\", [Leaf(1)])\n    kid = first(t)\n    t = Leaf(2)\n    if kid is Leaf:\n        return []", "was changed"},
		{"t = Fork(\"x\", [Leaf(1)])\n    ts: List[Tree] = [first(t)]\n    if len(ts) > 0:\n        return []", "write .clone() behind it"},
		{"t = Fork(\"x\", [Leaf(1)])\n    mut kid = first(t)\n    kid = Fork(\"y\", [])\n    if kid is Leaf:\n        return []", "expected view"},
		{"mut t = Box(\"x\", 1)\n    mut b: view Box = t\n    b.n = 5\n    if b.n == 5:\n        return []", "only for reading"},
	} {
		r := check(t, map[string]string{"spec.sa": recordViewSpec + "\ntype Box(key: bytes, n: int)\n", "a.sa": head + "impl f(s: bytes) -> bytes:\n    " + x.code + "\n    return []\n"})
		if len(r.Diagnostics) == 0 || !strings.Contains(r.Diagnostics[0].Message, x.says) {
			t.Errorf("%s\ngives %v", x.code, r.Diagnostics)
		}
	}
	r := check(t, map[string]string{"spec.sa": "type Box(key: bytes, n: int)\n\nfn g(s: bytes) -> Box:\n    ensure true\n", "a.sa": "impl g(s: bytes) -> view Box from s:\n    b = Box(s.clone(), 1)\n    return b\n"})
	if len(r.Diagnostics) == 0 || !strings.Contains(r.Diagnostics[0].Message, "freed here") {
		t.Error(r.Diagnostics)
	}
}
