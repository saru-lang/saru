package toolchain

import "testing"

// A method that moves self is the owner of the value from then on, as a function with
// such a parameter is. So the caller neither gives it up again nor has it any longer, and
// a value that is only lent cannot be given away in this manner.
func TestMethodsThatMoveSelf(t *testing.T) {
	t.Parallel()
	runsAlike(t, `
fn run(n: int) -> bytes:
    ensure true
`, `
type Held(data: bytes) implements Clone:
    fn into(move self) -> bytes:
        ensure result == self.data
        match move self:
            case Held(b): return b

fn copied(h: Held) -> bytes:
    ensure result == h.data
    c = h.clone()
    return c.into()

fn text(s: string) -> bytes:
    ensure result == s.bytes
    c = s.clone()
    return c.toBytes()

impl run(n: int) -> bytes:
    h = Held(f"number {n}")
    mut out = copied(h)
    more = text("and a text")
    other = copied(h)
    out.push(' ')
    out.append(more)
    out.push(' ')
    out.append(other)
    return out
`, "number 7 and a text number 7")
	const held = `type Held(data: bytes) implements Clone:
    fn into(move self) -> bytes:
        ensure true
        match move self:
            case Held(b): return b
type Pair(one: Held)
`
	refusals(t, []refusal{
		{"moved: h is borrowed, so it cannot be moved; write h.clone()", held + `fn f(h: Held) -> bytes:
    ensure true
    return h.into()
`},
		{"moved: a part cannot be moved out of p, which is only lent here; clone it", held + `fn f(p: Pair) -> bytes:
    ensure true
    return p.one.into()
`},
		{"moved: h was moved", held + `fn f(move h: Held) -> int:
    ensure true
    b = h.into()
    return len(b) + len(h.data)
`},
	})
}
