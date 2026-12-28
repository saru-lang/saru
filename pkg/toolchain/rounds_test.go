package toolchain

import (
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/interp"
	"github.com/saru-lang/saru/std"
)

const roundsPromised = `fn above(xs: List[int], least: int) -> int:
    ensure result == -1 and all(x <= least for x in xs) or result in xs and result > least

fn run(n: int) -> bytes:
    require n == 7
    ensure true
`

// Loops that go on to the next round by continue alone, and those that never do.
const rounds = `impl above(xs: List[int], least: int) -> int:
    for i, x in xs:
        invariant all(y <= least for y in xs[:i])
        if x <= least:
            continue
        return x
    return -1

fn again(from: int, to: int) -> int:
    require 0 <= from <= 100 and 0 <= to <= 100
    ensure result == -1 or result == from + 5
    for i in range(from, to):
        if i < from + 5:
            continue
        elif i == from + 5:
            return i
        else:
            break
    return -1

fn times(n: int) -> int:
    require 0 <= n <= 100
    mut left = 3
    for _ in range(n):
        invariant 0 < left <= 3
        left -= 1
        if left > 0:
            continue
        return 100
    return left

fn head(xs: List[int]) -> int:
    ensure result == (xs[0] if len(xs) > 0 else -1)
    for x in xs:
        return x
    return -1

fn once(xs: List[int]) -> int:
    mut seen = 0
    for i in range(len(xs)):
        seen = i + 1
        break
    return seen

fn letter(s: string) -> int:
    for i, c in s:
        if c == 'é' or c == ' ':
            continue
        return i
    return -1

fn wide(s: string) -> int:
    for c in s:
        if c.code < 128:
            continue
        return c.code
    return -1

fn key(m: Map[string, int]) -> string:
    for k, v in m:
        if v < 2:
            continue
        return k.clone()
    return "none"

fn member(s: Set[int]) -> int:
    for x in s:
        if x < 2:
            continue
        return x
    return -1

fn some(xs: List[Option[int]]) -> int:
    for x in xs:
        match x:
            case Some(n) if n > 5: return n
            case Some(_) | None: continue
    return -1

fn number(xs: List[Option[int]]) -> Option[int]:
    for x in xs:
        n = try x
        if n < 5:
            continue
        return Some(n)
    return None

fn given(x: Option[int]) -> int:
    match x:
        case Some(n): return n
        case None: return 0

fn name(words: List[string]) -> string:
    for w in words:
        mine = f"{w}!"
        if w.countBytes() < 3:
            continue
        return mine
    return "none"

fn first[T: Clone](xs: List[T], skip: int, other: T) -> T:
    for i, x in xs:
        if i < skip:
            continue
        return x.clone()
    return other.clone()

fn pair(n: int) -> int:
    require 0 <= n <= 100
    ensure result == -1 or 0 <= result <= 10000
    for a in range(n):
        for b in range(n):
            if a * b != 12:
                continue
            return a * 100 + b
        if a < 50:
            continue
        return 0
    return -1

fn inner(n: int) -> int:
    require 0 <= n <= 100
    mut sum = 0
    for a in range(n):
        invariant 0 <= sum <= a * 100
        for b in range(n):
            if b < 3:
                continue
            sum += b
            break
    return sum

fn falls(n: int) -> int:
    require 0 <= n <= 100
    mut i = n
    while i > 0:
        invariant 0 <= i <= n
        decreases i
        i -= 1
        if i % 4 != 0:
            continue
        return i
    return -1

fn forever(n: int) -> int:
    require 0 <= n <= 100
    ensure result == 1
    mut i = 0
    while true:
        invariant 0 <= i <= 100
        decreases 100 - i
        if i < n:
            i += 1
            continue
        return 1

impl run(n: int) -> bytes:
    xs = [1, 2, n, 9]
    mut m = Map[string, int].new()
    m.put("a", 1)
    m.put("b", 2)
    mut s = Set[int].new()
    _ = s.add(1)
    _ = s.add(5)
    words: List[string] = ["a", "bc", "def"]
    maybe: List[Option[int]] = [Some(3), Some(n), None]
    mut out: bytes = []
    out.append(f"{above(xs, 2)} {above(xs, 9)} {again(1, 9)} {again(1, 5)} {times(2)} {times(3)}\n")
    out.append(f"{head(xs)} {head([])} {once(xs)} {once([])}\n")
    out.append(f"{letter("é a")} {letter("é ")} {wide("aé")} {wide("a")}\n")
    out.append(f"{key(m)} {member(s)} {some(maybe)} {given(number(maybe))} {given(number([None]))}\n")
    out.append(f"{name(words)} {name([])} {first(words, 1, "none")} {first(words, 3, "none")}\n")
    out.append(f"{pair(n)} {pair(3)} {inner(n)} {inner(2)} {falls(n)} {falls(0)} {forever(n)}\n")
    return out
`

const roundsWritten = `7 -1 6 -1 1 100
1 -1 1 0
2 -1 233 -1
b 5 7 7 0
def! none bc none
206 -1 21 0 4 -1 1
`

func TestRoundsEndEarly(t *testing.T) {
	t.Parallel()
	t.Run("compiled", func(t *testing.T) {
		t.Parallel()
		runsAlike(t, roundsPromised, rounds, roundsWritten)
	})
	t.Run("interpreted", func(t *testing.T) {
		t.Parallel()
		prog, d := frontend.Load(&frontend.Package{Files: map[string]string{"spec.sa": roundsPromised, "a.sa": rounds}, Shown: true}, std.Module)
		if d != nil {
			t.Fatal(d)
		}
		out, err := interp.Run(prog, prog.Fn("run"), []*interp.Value{interp.IntValue(7)})
		if err != nil {
			t.Fatal(err)
		}
		if got, _ := out.Bytes(); got != roundsWritten {
			t.Errorf("%s\nnot\n%s", got, roundsWritten)
		}
	})
}

// What stands behind such a loop is reached, and each way to the next round keeps what the
// loop says. The line that is refused ends in #!.
func TestRoundsThatEndEarlyAreHeldToTheirPromises(t *testing.T) {
	t.Parallel()
	for _, c := range []struct{ name, code, kind string }{
		{"behind return", `fn f(n: int) -> int:
    for i in range(10):
        if i == n:
            continue
        return i
        assert true #!
    return 0`, "unreachable"},
		{"behind continue", `fn f(xs: List[int]) -> int:
    for x in xs:
        if x == 1:
            continue
            return 2 #!
        return x
    return 0`, "unreachable"},
		{"continue behind return", `fn f(s: string) -> int:
    for _ in s:
        return 1
        continue #!
    return 0`, "unreachable"},
		{"behind choices that all leave", `fn f(xs: List[Option[int]]) -> int:
    for x in xs:
        match x:
            case Some(n): return n
            case None: continue
        assert true #!
    return 0`, "unreachable"},
		{"behind a loop without an end", `fn f(n: int) -> int:
    mut i = 0
    while true:
        invariant 0 <= i <= 100
        decreases 100 - i
        if i < 100 and i != n:
            i += 1
            continue
        return i
    return 0 #!`, "unreachable"},
		{"nothing behind the loop", `fn f(n: int) -> int: #!
    for i in range(10):
        if i == n:
            continue
        return i`, "missing-return"},
		{"nothing behind a loop that never goes on", `fn f(xs: List[int]) -> int: #!
    for x in xs:
        return x`, "missing-return"},
		{"a promise behind the loop", `fn f(n: int) -> int:
    ensure result == 1
    for i in range(10):
        if i == n:
            continue
        return 1
    return 0 #!`, "unproved"},
		{"a promise behind a loop that never goes on", `fn f(xs: List[int]) -> int:
    ensure result == 1
    for _ in xs:
        return 1
    return 0 #!`, "unproved"},
		{"what is false behind the loop", `fn f(n: int) -> int:
    for i in range(10):
        if i == n:
            continue
        return 1
    assert false #!
    return 0`, "unproved"},
		{"an invariant at continue", `fn f(n: int) -> int:
    mut k = 0
    for i in range(10):
        invariant k == 0 #!
        if i == n:
            k = 1
            continue
        return i
    return k`, "unproved"},
		{"an invariant of the elements so far", `fn f(xs: List[int]) -> int:
    ensure result == 1 or all(x == 0 for x in xs)
    for i, x in xs:
        invariant all(y == 0 for y in xs[:i]) #!
        if x < 5:
            continue
        return 1
    return 0`, "unproved"},
		{"an invariant at an inner continue", `fn f(n: int) -> int:
    mut k = 0
    for i in range(10):
        invariant k == 0
        for j in range(10):
            invariant k == 0 #!
            if j == n:
                k = 1
                continue
            return j
        if i == n:
            continue
        return i
    return k`, "unproved"},
		{"a loop that does not end at continue", `fn f(n: int) -> int:
    mut i = 0
    while i < 10:
        invariant 0 <= i <= 10
        decreases 10 - i #!
        if n == 3:
            continue
        i += 1
        return i
    return 0`, "unproved"},
		{"a value that is gone at continue", `fn take(xs: List[int]) -> List[int]:
    return xs.clone()
fn f(n: int) -> List[int]:
    xs = [1, 2]
    mut kept: List[List[int]] = []
    for i in range(10):
        if i == n:
            kept.push(xs)
            continue #!
        return []
    return take(kept[0]) if len(kept) > 0 else []`, "moved"},
	} {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			line := 0
			for i, l := range strings.Split(c.code, "\n") {
				if strings.HasSuffix(l, "#!") {
					line = i + 1
				}
			}
			ds := check(t, map[string]string{"a.sa": c.code + "\n"}).Diagnostics
			if len(ds) != 1 || ds[0].Code != c.kind || ds[0].Pos.Line != line {
				t.Errorf("got %v, not %s at line %d", ds, c.kind, line)
			}
		})
	}
}
