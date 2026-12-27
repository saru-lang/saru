package toolchain

import (
	"fmt"
	"strings"
	"testing"
)

// choices is a function with n choices one after the other, and then what rest
// says of what they left.
func choices(n int, promise, rest string) map[string]string {
	var b strings.Builder
	b.WriteString(`fn f(xs: List[int], most: int) -> int:
    require 0 <= most <= 1000
    ` + strings.ReplaceAll(promise, "MANY", fmt.Sprint(n)) + `
    mut sum = 0
    mut big = false
    mut out: List[int] = []
`)
	for i := range n {
		fmt.Fprintf(&b, "    if len(xs) > %d and xs[%d] > %d:\n        sum += 1\n        big = true\n        out.push(sum)\n", i, i, i)
	}
	b.WriteString("    assert len(out) >= 0 and (big or not big)\n" + strings.ReplaceAll(rest, "MANY", fmt.Sprint(n)))
	return map[string]string{"a.sa": b.String()}
}

// What follows many choices is proved for all ways through them at once. It
// must lose nothing that is true, and take nothing for true that is wrong in
// a single way.
func TestManyWays(t *testing.T) {
	t.Parallel()
	for _, c := range []struct {
		name, promise, rest string
		right               bool
	}{
		{"a number", "ensure 0 <= result <= MANY", "    return sum\n", true},
		{"a number that is one too large", "ensure 0 <= result < MANY", "    return sum\n", false},
		{"a truth", "ensure result >= 0", "    if big:\n        assert sum > 0\n    else:\n        assert sum == 0\n    return sum\n", true},
		{"a wrong truth", "ensure result >= 0", "    if big:\n        assert sum > 1\n    return sum\n", false},
		{"a truth turned around", "ensure result >= 0", "    if not big:\n        assert sum > 0\n    return sum\n", false},
		{"a list", "ensure 0 <= result", "    assert len(out) == sum\n    return len(out)\n", true},
		{"a wrong list", "ensure 0 <= result", "    assert len(out) < MANY\n    return len(out)\n", false},
		{"a loop after them", "ensure result == most", `    for i in range(most):
        invariant 0 <= sum <= MANY + i
        sum += 1
    assert sum <= 1000 + MANY
    return most
`, true},
		{"a loop that is left in two ways", "ensure 0 <= result", `    mut i = 0
    while i < most:
        invariant 0 <= i <= most
        decreases most - i
        if i == sum:
            break
        i += 1
    assert i == sum
    return i
`, false},
		{"a use beyond the end", "ensure true", "    return out[sum]\n", false},
	} {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			for _, n := range []int{9, 20} {
				r := check(t, choices(n, c.promise, c.rest))
				if r.OK != c.right {
					t.Errorf("%d choices, proved is %v: %v", n, r.OK, r.Diagnostics)
				}
			}
		})
	}
}

// inARow has functions with n choices one after the other, all of which are right.
var inARow = map[string]func(n int) map[string]string{
	"one counter": func(n int) map[string]string {
		return rowOf(n, "0 <= n <= MANY", "    mut n = 0\n", "    if COND:\n        n += 1\n", "    return n\n")
	},
	"several variables": func(n int) map[string]string {
		return rowOf(n, "0 <= n", "    mut a = 0\n    mut b = 0\n", "    if COND:\n        a += 1\n    if not (COND):\n        b += 2\n", "    return a + b\n")
	},
	"both sides change something": func(n int) map[string]string {
		return rowOf(n, "MANY <= n <= 2 * MANY", "    mut a = 0\n    mut b = 0\n", "    if COND:\n        a += 1\n    else:\n        b += 2\n", "    return a + b\n")
	},
	"values of a list": func(n int) map[string]string {
		return rowOf(n, "0 <= n", "    mut n = 0\n", "    if COND:\n        n = xs[@]\n", "    return n\n")
	},
	"a truth": func(n int) map[string]string {
		return rowOf(n, "0 <= n", "    mut n = 0\n    mut some = false\n", "    if COND:\n        n += 1\n        some = true\n",
			"    if some:\n        assert n > 0\n    else:\n        assert n == 0\n    return n\n")
	},
	"match": func(n int) map[string]string {
		return map[string]string{
			"spec.sa": "type T = A | B(k: int) | C\n\nfn go(xs: List[T]) -> n: int:\n    ensure 0 <= n\n",
			"a.sa": fmt.Sprintf("impl go(xs: List[T]) -> int:\n    if len(xs) < %d:\n        return 0\n    mut n = 0\n", n) +
				ofParts(n, "    match xs[@]:\n        case A: n += 1\n        case B(k): n += 2 if k > 3 else 0\n        case C: n += 3\n") + "    return n\n",
		}
	},
	"appends": func(n int) map[string]string {
		return rowOf(n, "0 <= n <= MANY", "    mut out: List[int] = []\n    mut n = 0\n", "    if COND:\n        out.push(xs[@])\n        n += 1\n",
			"    assert len(out) == n and all(x >= 0 for x in out)\n    return n\n")
	},
	"a promise of each element": func(n int) map[string]string {
		many := strings.NewReplacer("-> n: int:\n    ensure 0 <= n\n", "-> out: List[int]:\n    ensure all(x >= 0 for x in out)\n", "-> int:", "-> List[int]:")
		files := rowOf(n, "0 <= n", "    mut out: List[int] = []\n", "    if COND:\n        out.push(xs[@])\n", "    return out\n")
		return map[string]string{"spec.sa": many.Replace(files["spec.sa"]), "a.sa": many.Replace(files["a.sa"])}
	},
	"what a call promises": func(n int) map[string]string {
		files := rowOf(n, "0 <= n", "    mut n = 0\n", "    if COND:\n        n = even(xs[@])\n", "    assert isEven(n)\n    return n\n")
		files["a.sa"] += "\nfn isEven(n: int) -> bool:\n    return n % 2 == 0\n\nfn even(n: int) -> int:\n    require 0 <= n\n    ensure isEven(result) and 0 <= result\n    return n // 2 * 2\n"
		return files
	},
	"in a loop": func(n int) map[string]string {
		return map[string]string{
			"spec.sa": "fn go(xs: List[int]) -> n: int:\n    require len(xs) <= 1000\n    ensure 0 <= n\n",
			"a.sa":    "impl go(xs: List[int]) -> int:\n    mut n = 0\n    for x in xs:\n        invariant 0 <= n\n" + ofParts(n, "        if x > @:\n            n += 1\n") + "    return n\n",
		}
	},
}

// rowOf is a function with a part for each number below n. In it, COND is a condition of
// its own, and MANY is n in all texts.
func rowOf(n int, promise, first, part, last string) map[string]string {
	text := strings.NewReplacer("MANY", fmt.Sprint(n), "COND", "len(xs) > @ and xs[@] > @")
	return map[string]string{
		"spec.sa": "fn go(xs: List[int]) -> n: int:\n    ensure " + text.Replace(promise) + "\n",
		"a.sa":    "impl go(xs: List[int]) -> int:\n" + first + ofParts(n, text.Replace(part)) + text.Replace(last),
	}
}

// Each choice more adds claims, and does not double them: as many as a function can pay
// for are looked at way by way, and then all grows with the number of choices.
//
// [spec: proving/choices-in-a-row]
func TestClaimsGrowSlowly(t *testing.T) {
	t.Parallel()
	for name, make := range inARow {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			var claims []int
			for _, n := range []int{10, 20, 40} {
				r := check(t, make(n))
				for _, d := range r.Diagnostics {
					t.Errorf("%d choices: %v", n, d)
				}
				claims = append(claims, r.Proved)
			}
			if claims[1] > 2*claims[0] || claims[2] > 2*claims[1] || claims[2] > 40*20 {
				t.Errorf("10, 20 and 40 choices have %v claims", claims)
			}
		})
	}
}

// joinedWays are functions in which ways meet, after so many choices that each of what
// follows is proved for all of them at once.
var joinedWays = []struct {
	name, code string
	right      bool
}{
	{"a variable that one way changes", `    mut a = 1
    if len(xs) > 0:
        a = 2
    assert 1 <= a <= 2`, true},
	{"and the way that does not is forgotten", `    mut a = 1
    if len(xs) > 0:
        a = 2
    assert a == 2`, false},
	{"and the way that does is", `    mut a = 1
    if len(xs) > 0:
        a = 2
    assert a == 1`, false},
	{"two variables that change together", `    mut a = 1
    mut b = 5
    if len(xs) > 0:
        a = 2
        b = 8
    assert b == 3 * a + 2`, true},
	{"and not so", `    mut a = 1
    mut b = 5
    if len(xs) > 0:
        a = 2
        b = 8
    assert b == 3 * a + 1`, false},
	{"three ways that are in no line", `    mut a = 0
    mut b = 0
    if len(xs) == 1:
        a = 1
        b = 1
    elif len(xs) == 2:
        a = 2
        b = 7
    assert b <= 7 and (a != 1 or b == 1) and (a != 2 or b == 7)`, true},
	{"and taken for a line", `    mut a = 0
    mut b = 0
    if len(xs) == 1:
        a = 1
        b = 1
    elif len(xs) == 2:
        a = 2
        b = 7
    assert a == b or a == 0`, false},
	{"two ways with the same number", `    mut a = 0
    mut b = 0
    if len(xs) == 1:
        a = 1
        b = 1
    elif len(xs) == 2:
        a = 1
        b = 2
    assert a != 1 or b == 1`, false},
	{"what a condition says", `    mut a = 0
    if len(xs) > 3:
        a = 1
    assert a == 0 or len(xs) > 3`, true},
	{"and says of the other way", `    mut a = 0
    if len(xs) > 3:
        a = 1
    assert a == 1 or len(xs) > 3`, false},
	{"what is only checked in one way", `    mut a = 0
    if len(xs) > 3:
        a = xs[3]
    assert a <= 9223372036854775807 and len(xs) > 3`, false},
	{"a size that is known in one way", `    mut a = 5
    if len(xs) > 0 and xs[0] > 7:
        a = xs[0]
    assert a >= 5`, true},
	{"and is not in the other", `    mut a = 5
    if len(xs) > 0 and xs[0] > 7:
        a = xs[0]
    assert a > 5`, false},
	{"a number that falls", `    mut a = most
    if len(xs) > 0:
        a -= 3
    assert a >= most`, false},
	{"a truth that stays", `    mut long = len(xs) > 5
    if len(xs) > 9:
        long = true
    assert not long or len(xs) > 5`, true},
	{"a truth that does not", `    mut long = len(xs) > 5
    if len(xs) > 9:
        long = false
    assert long or len(xs) <= 5`, false},
	{"a truth that another way brings", `    mut long = len(xs) > 5
    if len(xs) < 3:
        long = true
    assert not long or len(xs) > 5`, false},
	{"a list that shrinks in one way", `    mut list = [1, 2, 3]
    if len(xs) > 0:
        _ = list.pop()
    assert 2 <= len(list) <= 3`, true},
	{"and is read behind its end", `    mut list = [1, 2, 3]
    if len(xs) > 0:
        _ = list.pop()
    assert list[2] == 3`, false},
	{"a list that is cleared", `    mut list = [1, 2, 3]
    if len(xs) > 0:
        list.clear()
    assert len(list) >= 1`, false},
	{"an element that is replaced", `    mut list = [1, 2, 3]
    if len(xs) > 0:
        list[1] = 0 - 5
    assert len(list) == 3 and all(x > 0 for x in list)`, false},
	{"what all elements have in one way", `    mut list: List[int] = []
    if len(xs) > 0:
        list.push(xs[0])
    assert all(x >= 0 for x in list)`, false},
	{"what a call promised in one way", `    mut a = 1
    if len(xs) > 0:
        a = even(most)
    assert isEven(a)`, false},
	{"a parameter that another function changes", `    mut list = [1, 2, 3]
    if len(xs) > 0:
        less(mut list)
    assert len(list) == 3`, false},
	{"and what it promises", `    mut list = [1, 2, 3]
    if len(xs) > 0:
        less(mut list)
    assert 2 <= len(list)`, true},
	{"a field of a struct", `    mut p = Pair(1, 2)
    if len(xs) > 0:
        p.a = 7
    assert p.b == 2 and 1 <= p.a <= 7`, true},
	{"and the other one", `    mut p = Pair(1, 2)
    if len(xs) > 0:
        p.a = 7
    assert p.a == 1`, false},
	{"a value that is moved in one way", `    mut from = [1, 2, 3]
    mut to = [4]
    if len(xs) > 0:
        to = from
        from = []
    assert len(from) + len(to) == 4`, false},
	{"and both together", `    mut from = [1, 2, 3]
    mut to = [4]
    if len(xs) > 0:
        to = from
        from = []
    assert len(to) != 3 or len(from) == 0`, true},
	{"a coroutine that was started in one way", `    mut t = spawn answer(1)
    if len(xs) > 0:
        t = spawn answer(2)
    n = t.wait()
    assert 1 <= n <= 2`, true},
	{"and is taken for the other", `    mut t = spawn answer(1)
    if len(xs) > 0:
        t = spawn answer(2)
    n = t.wait()
    assert n == 2`, false},
}

const besideWays = `
type Pair(a: int, b: int)

fn isEven(n: int) -> bool:
    return n % 2 == 0

fn even(n: int) -> int:
    require 0 <= n
    ensure isEven(result) and 0 <= result
    return n // 2 * 2

fn less(mut xs: List[int]):
    require len(xs) > 0
    ensure len(xs) == len(old(xs)) - 1
    _ = xs.pop()

fn answer(n: int) -> int:
    ensure result == n
    return n
`

// What meets says nothing that is wrong in one of the ways, and loses little.
//
// [spec: proving/ways-that-meet]
func TestWaysThatMeet(t *testing.T) {
	t.Parallel()
	for _, c := range joinedWays {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			files := choices(14, "ensure true", c.code+"\n    return sum\n")
			files["a.sa"] += besideWays
			r := check(t, files)
			if r.OK != c.right {
				t.Fatalf("proved is %v: %v", r.OK, r.Diagnostics)
			}
			for _, d := range r.Diagnostics {
				if d.Code != "unproved" || d.Function != "f" {
					t.Errorf("it is refused for another reason: %v", d)
				}
			}
		})
	}
}
