package toolchain

import "testing"

// Each program has a promise that says all that it prints. So it is proved to print that, and it
// prints it in the interpreter and as a program too.
var asProved = map[string]struct{ code, want string }{
	"a part of a case behind the test for it": {`type Tree = Leaf(n: int) | Node(left: Tree, right: Tree)

type Link(n: int, next: Option[Link])

type Shown = Plain(n: int) | Kept(of: Shared[List[int]])

fn isDeep(t: Tree) -> bool:
    return t is Node and t.left is Leaf

fn isFlat(t: Tree) -> bool:
    return t is not Node or t.left is Leaf and t.left.n == 3

fn isLast(at: Link) -> bool:
    return at.next is Some and at.next.value.next is None

fn isLong(t: Shown) -> bool:
    return t is Kept and len(t.of.value) > 1

fn letter(yes: bool) -> int:
    return 121 if yes else 110

impl run(n: int) -> bytes:
    leaf = Leaf(n)
    node = Node(Leaf(3), Leaf(n))
    deep = Node(Node(Leaf(n), Leaf(n)), Leaf(n))
    end = Link(n, None)
    link = Link(n, Some(Link(n, None)))
    plain = Plain(n)
    kept = Kept(Shared.new([n, n]))
    return [
        letter(isDeep(leaf)), letter(isDeep(node)), letter(isDeep(deep)),
        letter(isFlat(leaf)), letter(isFlat(node)), letter(isFlat(deep)),
        letter(isLast(end)), letter(isLast(link)),
        letter(isLong(plain)), letter(isLong(kept)),
    ]
`, "nynyynnyny"},
}

func TestProgramsDoWhatIsProved(t *testing.T) {
	t.Parallel()
	for name, c := range asProved {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			runsEverywhere(t, "fn run(n: int) -> bytes:\n    require n == 7\n    ensure result == \""+c.want+"\"\n", c.code, c.want)
		})
	}
}
