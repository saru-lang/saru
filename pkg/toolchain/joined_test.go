package toolchain

import (
	"fmt"
	"strings"
	"testing"
)

// Two lists that are put together from the same parts are the same list, wherever they stand in
// a claim. These programs say nothing of that, and need no lemma for it.
func TestListsOfTheSamePartsAreTheSame(t *testing.T) {
	t.Parallel()
	for name, source := range map[string]string{
		"the same list put together in another way": `type Slot(from: int, to: int) implements Clone

fn isBusy(xs: List[Slot], m: int) -> bool:
    return any(x.from <= m < x.to for x in xs)

fn digitsEnd(s: bytes, at: int) -> int:
    decreases len(s) - at
    if at < 0 or at >= len(s) or not bytes.isDigit(s[at]):
        return at
    return digitsEnd(s, at + 1)

lemma digitsEndOfDigits(before: bytes, text: bytes, after: bytes):
    require all(bytes.isDigit(c) for c in text)
    require after == "" or not bytes.isDigit(after[0])
    ensure digitsEnd(before + text + after, len(before)) == len(before) + len(text)
    decreases len(text)
    if len(text) > 0:
        digitsEndOfDigits(before + [text[0]], text[1:], after)

lemma lastBack(out: List[Slot], m: int):
    require len(out) > 0
    ensure isBusy(out[:len(out) - 1] + [out[len(out) - 1]], m) == isBusy(out, m)
    pass

fn count(xs: List[Slot], m: int) -> int:
    decreases len(xs)
    if len(xs) == 0:
        return 0
    return count(xs[1:], m) + (1 if xs[0].from <= m else 0)

lemma lastCounts(out: List[Slot], m: int):
    require len(out) > 0
    ensure count(out[:len(out) - 1] + [out[len(out) - 1]], m) == count(out, m)
    pass

lemma setCounts(out: List[Slot], v: Slot, m: int):
    require len(out) > 0
    ensure count(set(out, len(out) - 1, v), m) == count(out[:len(out) - 1] + [v], m)
    pass

lemma grouped(a: List[Slot], b: List[Slot], c: List[Slot], m: int):
    require len(b) > 0
    ensure count(a + b + c, m) == count((a + [b[0]]) + b[1:] + c, m)
    pass

lemma tail(a: List[Slot], b: List[Slot], c: List[Slot], m: int):
    require len(b) > 0
    ensure count((a + b + c)[len(a) + 1:], m) == count(b[1:] + c, m)
    pass

lemma middle(a: List[Slot], b: List[Slot], c: List[Slot], m: int):
    ensure count((a + b + c)[len(a):len(a) + len(b)], m) == count(b, m)
    pass
`,
		"a list with another last element": `lemma whole(xs: List[int]):
    require len(xs) > 0
    ensure xs[:len(xs) - 1] + [xs[len(xs) - 1]] == xs
    pass

lemma changed(xs: List[int], v: int):
    require len(xs) > 0
    ensure set(xs, len(xs) - 1, v) == xs[:len(xs) - 1] + [v]
    pass

fn sums(xs: List[int]) -> int:
    return sum(x for x in xs)

lemma under(xs: List[int]):
    require len(xs) > 0
    ensure sums(xs[:len(xs) - 1] + [xs[len(xs) - 1]]) == sums(xs)
    pass

lemma underSet(xs: List[int], v: int):
    require len(xs) > 0
    ensure sums(set(xs, len(xs) - 1, v)) == sums(xs[:len(xs) - 1] + [v])
    pass
`,
		"what holds of all, one more at a time": `type Slot(from: int, to: int) implements Clone:
    invariant 0 <= self.from < self.to <= 1440

    fn covers(self, minute: int) -> bool:
        return self.from <= minute < self.to

fn isBusy(busy: List[Slot], minute: int) -> bool:
    return any(slot.covers(minute) for slot in busy)

lemma grown(xs: List[Slot], i: int, m: int):
    require 0 <= i < len(xs)
    ensure isBusy(xs[:i + 1], m) == (isBusy(xs[:i], m) or xs[i].covers(m))
    pass

lemma appends(out: List[Slot], xs: List[Slot], i: int, m: int):
    require 0 <= i < len(xs) and isBusy(out, m) == isBusy(xs[:i], m)
    ensure isBusy(out + [xs[i]], m) == isBusy(xs[:i + 1], m)
    pass

lemma appendsAll(out: List[Slot], xs: List[Slot], i: int):
    require 0 <= i < len(xs) and all(isBusy(out, m) == isBusy(xs[:i], m) for m in range(1440))
    ensure all(isBusy(out + [xs[i]], m) == isBusy(xs[:i + 1], m) for m in range(1440))
    pass

lemma merges(out: List[Slot], xs: List[Slot], i: int, m: int):
    require 0 <= i < len(xs) and isBusy(out, m) == isBusy(xs[:i], m) and len(out) > 0
    require out[len(out) - 1].from <= xs[i].from <= out[len(out) - 1].to
    ensure isBusy(out[:len(out) - 1] + [Slot(out[len(out) - 1].from, max(out[len(out) - 1].to, xs[i].to))], m) == isBusy(xs[:i + 1], m)
    pass

lemma changes(out: List[Slot], xs: List[Slot], i: int, m: int):
    require 0 <= i < len(xs) and isBusy(out, m) == isBusy(xs[:i], m) and len(out) > 0
    require out[len(out) - 1].from <= xs[i].from <= out[len(out) - 1].to
    ensure isBusy(set(out, len(out) - 1, Slot(out[len(out) - 1].from, max(out[len(out) - 1].to, xs[i].to))), m) == isBusy(xs[:i + 1], m)
    pass
`,
		"a loop that changes the last element": `type Slot(from: int, to: int) implements Clone:
    invariant 0 <= self.from < self.to <= 1440

    fn covers(self, minute: int) -> bool:
        return self.from <= minute < self.to

fn isBusy(busy: List[Slot], minute: int) -> bool:
    return any(slot.covers(minute) for slot in busy)

fn isApart(slots: List[Slot]) -> bool:
    return all(slots[i].to < slots[i + 1].from for i in range(len(slots) - 1))

lemma mergesAll(out: List[Slot], xs: List[Slot], i: int):
    require 0 <= i < len(xs) and all(isBusy(out, m) == isBusy(xs[:i], m) for m in range(1440)) and len(out) > 0
    require out[len(out) - 1].from <= xs[i].from <= out[len(out) - 1].to
    ensure all(isBusy(out[:len(out) - 1] + [Slot(out[len(out) - 1].from, max(out[len(out) - 1].to, xs[i].to))], m) == isBusy(xs[:i + 1], m) for m in range(1440))
    pass

fn joined(xs: List[Slot]) -> List[Slot]:
    require all(xs[i].from <= xs[i + 1].from for i in range(len(xs) - 1))
    ensure isApart(result)
    ensure all(isBusy(result, m) == isBusy(xs, m) for m in range(1440))
    mut out: List[Slot] = []
    for i, x in xs:
        invariant isApart(out)
        invariant all(isBusy(out, m) == isBusy(xs[:i], m) for m in range(1440))
        invariant len(out) == 0 or i >= len(xs) or out[len(out) - 1].from <= xs[i].from
        if len(out) > 0 and x.from <= out[len(out) - 1].to:
            last = out[len(out) - 1]
            out[len(out) - 1] = Slot(last.from, max(last.to, x.to))
        else:
            out.push(x)
    return out
`,
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			if r := check(t, map[string]string{"a.sa": source}); !r.OK {
				t.Errorf("%v", r.Diagnostics)
			}
		})
	}
}

// Each of these functions calls the next, and the last calls the first. The lemma is about one
// step of the last one, so it is of no use to unfold them on and on.
const reader = `
const largest = 0x7fffffffffffffff

type Operator = Plus | Minus | Times | Over

type Expression = Number(value: int)
    | Negated(inner: Expression)
    | Binary(operator: Operator, left: Expression, right: Expression)

type SyntaxError = UnexpectedEnd
    | UnexpectedAt(at: int)
    | TooDeep(at: int)

type Part(expression: Expression, next: int)

fn depth(expression: Expression) -> int:
    decreases size(expression)
    match expression:
        case Number(_): return 0
        case Negated(inner): return depth(inner) + 1
        case Binary(_, left, right): return max(depth(left), depth(right)) + 1

fn write(expression: Expression) -> string:
    require isWritable(expression)
    decreases size(expression)
    match expression:
        case Number(value): return f"{value}"
        case Negated(inner): return f"-({write(inner)})"
        case Binary(operator, left, right):
            return f"({write(left)}) {sign(operator)} ({write(right)})"

fn isWritable(expression: Expression) -> bool:
    decreases size(expression)
    match expression:
        case Number(value): return 0 <= value <= largest
        case Negated(inner): return isWritable(inner)
        case Binary(_, left, right): return isWritable(left) and isWritable(right)

fn sign(operator: Operator) -> string:
    match operator:
        case Plus: return "+"
        case Minus: return "-"
        case Times: return "*"
        case Over: return "/"

fn readSum(s: bytes, at: int, levels: int) -> part: Result[Part, SyntaxError]:
    require 0 <= at <= len(s) and 0 <= levels
    decreases len(s) - at, 4
    ensure part is Ok implies at < part.value.next <= len(s)
    return moreOfSum(s, try readProduct(s, at, levels), levels)

fn readProduct(s: bytes, at: int, levels: int) -> part: Result[Part, SyntaxError]:
    require 0 <= at <= len(s) and 0 <= levels
    decreases len(s) - at, 2
    ensure part is Ok implies at < part.value.next <= len(s)
    return moreOfProduct(s, try readFactor(s, at, levels), levels)

fn afterSpaces(s: bytes, at: int) -> end: int:
    require 0 <= at <= len(s)
    ensure at <= end <= len(s)
    decreases len(s) - at
    return afterSpaces(s, at + 1) if at < len(s) and s[at] == ' ' else at

fn moreOfSum(s: bytes, left: Part, levels: int) -> part: Result[Part, SyntaxError]:
    require 0 <= left.next <= len(s) and 0 <= levels
    decreases len(s) - left.next, 3
    ensure part is Ok implies left.next <= part.value.next <= len(s)
    at = afterSpaces(s, left.next)
    if at >= len(s) or s[at] != '+' and s[at] != '-':
        return Ok(left)
    right = try readProduct(s, at + 1, levels)
    operator = Plus if s[at] == '+' else Minus
    return moreOfSum(
        s, Part(Binary(operator, left.expression, right.expression), right.next), levels
    )

fn moreOfProduct(s: bytes, left: Part, levels: int) -> part: Result[Part, SyntaxError]:
    require 0 <= left.next <= len(s) and 0 <= levels
    decreases len(s) - left.next, 1
    ensure part is Ok implies left.next <= part.value.next <= len(s)
    at = afterSpaces(s, left.next)
    if at >= len(s) or s[at] != '*' and s[at] != '/':
        return Ok(left)
    right = try readFactor(s, at + 1, levels)
    operator = Times if s[at] == '*' else Over
    return moreOfProduct(
        s, Part(Binary(operator, left.expression, right.expression), right.next), levels
    )

fn readFactor(s: bytes, at: int, levels: int) -> part: Result[Part, SyntaxError]:
    require 0 <= at <= len(s) and 0 <= levels
    decreases len(s) - at, 0
    ensure part is Ok implies at < part.value.next <= len(s)
    start = afterSpaces(s, at)
    if start >= len(s):
        return Err(UnexpectedEnd)
    if bytes.isDigit(s[start]):
        return Ok(Part(Number(s[start] - '0'), start + 1))
    if s[start] != '-' and s[start] != '(':
        return Err(UnexpectedAt(start))
    if levels == 0:
        return Err(TooDeep(start))
    if s[start] == '-':
        inner = try readFactor(s, start + 1, levels - 1)
        return Ok(Part(Negated(inner.expression), inner.next))
    inner = try readSum(s, start + 1, levels - 1)
    end = afterSpaces(s, inner.next)
    if end >= len(s):
        return Err(UnexpectedEnd)
    return Ok(Part(inner.expression, end + 1)) if s[end] == ')' else Err(UnexpectedAt(end))

lemma readsFactorParen(before: bytes, levels: int, e: Expression, after: bytes):
    require isWritable(e) and 2 * depth(e) + 1 <= levels
    require readSum(before + "(" + write(e).bytes + ")" + after, len(before) + 1, levels - 1)
        == Ok(Part(e, len(before) + 1 + len(write(e).bytes)))
    ensure readFactor(before + "(" + write(e).bytes + ")" + after, len(before), levels)
        == Ok(Part(e, len(before) + len(write(e).bytes) + 2))
    depthIsNotNegative(e)

lemma depthIsNotNegative(e: Expression):
    ensure 0 <= depth(e)
    decreases size(e)
    match e:
        case Number(_):
            pass
        case Negated(inner):
            depthIsNotNegative(inner)
        case Binary(_, left, right):
            depthIsNotNegative(left)
            depthIsNotNegative(right)

`

func TestFunctionsThatCallEachOther(t *testing.T) {
	t.Parallel()
	if r := check(t, map[string]string{"a.sa": reader}); !r.OK {
		t.Errorf("%v", r.Diagnostics)
	}
	wrong := strings.Replace(reader, "len(write(e).bytes) + 2))", "len(write(e).bytes) + 3))", 1)
	r := check(t, map[string]string{"a.sa": wrong})
	if len(r.Diagnostics) != 1 || !strings.Contains(r.Diagnostics[0].Note, "most of the steps went into what ") {
		t.Errorf("it does not say what took the steps: %v", r.Diagnostics)
	}
}

// Each of these claims follows from two or three things, and dozens are known where it stands.
func TestSmallClaimsAmongManyFacts(t *testing.T) {
	t.Parallel()
	source := reader + `lemma spaceIsSkipped(s: bytes, at: int, levels: int):
    require 0 <= at < len(s) and 0 <= levels and s[at] == ' '
    ensure readFactor(s, at, levels) == readFactor(s, at + 1, levels)
    pass

lemma productGoesOn(s: bytes, left: Part, right: Part, operator: Operator, at: int, levels: int):
    require 0 <= levels and 0 <= left.next <= len(s) and at == afterSpaces(s, left.next) and at < len(s)
    require operator is Times and s[at] == '*' or operator is Over and s[at] == '/'
    require readFactor(s, at + 1, levels) == Ok(right)
    ensure moreOfProduct(s, left, levels)
        == moreOfProduct(s, Part(Binary(operator, left.expression, right.expression), right.next), levels)
    pass

lemma readsProduct(before: bytes, operator: Operator, left: Expression, right: Expression, after: bytes, levels: int):
    require isWritable(left) and isWritable(right) and (operator is Times or operator is Over)
    require 2 * max(depth(left), depth(right)) + 2 <= levels
    require readFactor(before + "(" + write(left) + ") " + sign(operator) + " (" + write(right) + ")" + after, len(before), levels)
        == Ok(Part(left, len(before) + 2 + write(left).countBytes()))
    require readFactor(
        (before + "(" + write(left) + ") " + sign(operator) + " ") + "(" + write(right) + ")" + after,
        len(before + "(" + write(left) + ") " + sign(operator) + " "),
        levels
    ) == Ok(Part(right, len(before + "(" + write(left) + ") " + sign(operator) + " ") + 2 + write(right).countBytes()))
    ensure true
    depthIsNotNegative(left)
    depthIsNotNegative(right)
    text = before + "(" + write(left) + ") " + sign(operator) + " (" + write(right) + ")" + after
    whole = Binary(operator, left, right)
    middle = len(before) + 2 + write(left).countBytes()
    end = middle + 5 + write(right).countBytes()
    assert before + write(whole).bytes + after == text
    assert len(before) + write(whole).countBytes() == end
    assert readFactor(text, middle + 3, levels) == Ok(Part(right, end))
    assert text[middle + 2] == ' '
    spaceIsSkipped(text, middle + 2, levels)
    assert text[end:] == after
    assert sign(operator).countBytes() == 1
    assert afterSpaces(text, middle) == middle + 1
    assert text[middle + 1] == sign(operator).bytes[0]
    productGoesOn(text, Part(left, middle), Part(right, end), operator, middle + 1, levels)
    assert readProduct(text, len(before), levels) == moreOfProduct(text, Part(whole, end), levels)
`
	if r := check(t, map[string]string{"a.sa": source}); !r.OK {
		t.Errorf("%v", r.Diagnostics)
	}
	for right, wrong := range map[string]string{
		"assert text[middle + 1] == sign(operator).bytes[0]": "assert text[middle + 1] == sign(operator).bytes[1]",
		"assert afterSpaces(text, middle) == middle + 1":     "assert afterSpaces(text, middle) == middle",
		"operator is Over and s[at] == '/'":                  "operator is Minus and s[at] == '/'",
	} {
		if r := check(t, map[string]string{"a.sa": strings.Replace(source, right, wrong, 1)}); r.OK {
			t.Errorf("it proves %s", wrong)
		}
	}
}

// What a def says of all elements but the last is shown by itself, and has names for values as
// the proof around it does. How many facts are known decides which numbers these have, so one
// program alone would soon not show any more that they stay apart.
func TestValuesOfAProofWithinAnother(t *testing.T) {
	t.Parallel()
	const slots = `type Slot(from: int, to: int) implements Clone

fn isBusy(busy: List[Slot], minute: int) -> bool:
    return any(slot.from <= minute < slot.to for slot in busy)

fn isFree(busy: List[Slot], minute: int) -> bool:
    return all(minute < slot.from or slot.to <= minute for slot in busy)

`
	for name, code := range map[string]string{
		"a loop": `fn copied(xs: List[Slot]PARAMS) -> List[Slot]:
REQUIRES    ensure all(isBusy(result, m) == isBusy(xs, m) for m in range(1440))
    mut out: List[Slot] = []
    for i, x in xs:
        invariant all(isBusy(out, m) == isBusy(xs[:i], m) for m in range(1440))
        out.push(x)
    return out
`,
		"a lemma": `lemma appends(out: List[Slot], xs: List[Slot], i: intPARAMS):
REQUIRES    require 0 <= i < len(xs) and all(isFree(out, m) == isFree(xs[:i], m) for m in range(1440))
    ensure all(isFree(out + [xs[i]], m) == isFree(xs[:i + 1], m) for m in range(1440))
    pass
`,
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			var params, requires strings.Builder
			for i := range 30 {
				source := slots + strings.NewReplacer("PARAMS", params.String(), "REQUIRES", requires.String()).Replace(code)
				if r := check(t, map[string]string{"a.sa": source}); !r.OK {
					t.Fatalf("with %d more facts: %v", i, r.Diagnostics)
				}
				fmt.Fprintf(&params, ", n%d: int", i)
				fmt.Fprintf(&requires, "    require n%d >= %d\n", i, i)
			}
		})
	}
}

// Each line has the one before it twice, so it takes 2^40 steps to go through the last one as
// if nothing in it were shared.
func TestCallsThatAreDeepWithinEachOther(t *testing.T) {
	t.Parallel()
	var lines strings.Builder
	last := "n"
	for i := range 40 {
		fmt.Fprintf(&lines, "    s%d = pair(%s, %s)\n", i, last, last)
		last = fmt.Sprintf("s%d", i)
	}
	r := check(t, map[string]string{"a.sa": "opaque fn pair(a: int, b: int) -> int:\n    return a + b\n\nlemma deep(n: int):\n    ensure true\n" +
		lines.String() + "    assert " + last + " == s38 + s38\n"})
	if !r.OK {
		t.Errorf("%v", r.Diagnostics)
	}
}

// The goal writes out what one of two defs says, and a fact has the name of the def. To find that
// both are the same is a matter of few steps, and not of what is left at the end.
func TestAFactNamesWhatTheGoalWritesOut(t *testing.T) {
	t.Parallel()
	r := check(t, map[string]string{
		"spec.sa": `type Pair(name: int, value: int)

fn known(names: List[int], name: int) -> bool:
    return any(x == name for x in names)

fn listed(pairs: List[Pair], name: int) -> bool:
    return any(p.name == name for p in pairs)
`,
		"a.sa": `lemma same(xs: List[int], names: List[int], pairs: List[Pair], n: int):
    require 0 <= n <= len(xs)
    require all(known(names, xs[i]) == listed(pairs, xs[i]) for i in range(len(xs)))
    ensure [x for x in xs[:n] if known(names, x)] == [x for x in xs[:n] if any(p.name == x for p in pairs)]
    decreases n
    if n > 0:
        same(xs, names, pairs, n - 1)
        assert xs[:n] == xs[:n - 1] + [xs[n - 1]]
`,
	})
	if !r.OK {
		t.Errorf("%v", r.Diagnostics)
	}
	if r.Steps > 100000 {
		t.Errorf("%d steps", r.Steps)
	}
}

// None of these may take a step for each time that a part stands there: that is 2^40 times.
func TestProgramsWhoseTermsShareTheirParts(t *testing.T) {
	t.Parallel()
	chain := func(first, step string) (lines, last string) {
		last = first
		for i := range 40 {
			lines += fmt.Sprintf("    s%d = %s\n", i, strings.ReplaceAll(step, "IT", last))
			last = fmt.Sprintf("s%d", i)
		}
		return lines, last
	}
	const pair = "opaque fn pair(a: int, b: int) -> int:\n    return a + b\n\n"
	sums, sum := chain("n", "IT + IT")
	calls, call := chain("n", "pair(IT, IT)")
	cases, ofCases := chain("(1 if n > 0 else 2)", "IT + (IT if n > 1 else IT + 1)")
	truths, truth := chain("n > 0", "IT and IT")
	for name, x := range map[string]struct {
		source string
		proved bool
	}{
		"sums":            {"lemma a(n: int):\n    require n > 0\n    ensure true\n" + sums + "    assert " + sum + " > 0\n", true},
		"sums of cases":   {"lemma a(n: int, m: int):\n    ensure true\n" + cases + "    assert " + ofCases + " == m\n", false},
		"below a for all": {"lemma a(ys: List[int]):\n    ensure true\n    assert all(shared(n) for n in ys)\n\nfn shared(n: int) -> bool:\n" + truths + "    return " + truth + "\n", false},
		"a long def":      {pair + "fn big(n: int) -> int:\n" + calls + "    return " + call + "\n\nlemma a(n: int):\n    ensure true\n    assert big(n) == big(n + 1)\n", false},
		"conditions":      {"fn holds(n: int) -> bool:\n" + truths + "    return " + truth + "\n\nlemma a(n: int):\n    ensure holds(n)\n    pass\n", false},
		"a value": {"type Tree = Leaf | Node(left: Tree, right: Tree)\n\nfn grow(n: int) -> Tree:\n    decreases n\n    if n <= 0:\n        return Leaf\n" +
			"    t = grow(n - 1)\n    return Node(t, t)\n\nlemma a():\n    ensure true\n    assert grow(40) is Node\n", true},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			r := check(t, map[string]string{"a.sa": x.source})
			if r.OK != x.proved {
				t.Errorf("%v", r.Diagnostics)
			}
			for _, d := range r.Diagnostics {
				if d.Code != "unproved" {
					t.Errorf("another reason than the claim: %v", d)
				}
			}
		})
	}
}
