package toolchain

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"testing"
)

// unwritten has loops without an invariant, and what is promised of them.
var unwritten = map[string]struct{ spec, code string }{
	"longest": {`fn longest(paths: List[List[int]], count: int) -> int:
    decreases count
    if count <= 0 or count > len(paths):
        return 0
    return max(longest(paths, count - 1), len(paths[count - 1]))

fn longestOf(paths: List[List[int]]) -> int:
    return longest(paths, len(paths))
`, `impl longestOf(paths: List[List[int]]) -> int:
    mut best = 0
    for _, path in paths:
        best = max(best, len(path))
    return best
`},
	"longestNoIndex": {`fn longest(paths: List[List[int]], count: int) -> int:
    decreases count
    if count <= 0 or count > len(paths):
        return 0
    return max(longest(paths, count - 1), len(paths[count - 1]))

fn longestOf(paths: List[List[int]]) -> int:
    return longest(paths, len(paths))
`, `impl longestOf(paths: List[List[int]]) -> int:
    mut best = 0
    for path in paths:
        best = max(best, len(path))
    return best
`},
	"doubled": {`fn doubled(xs: List[int]) -> List[int]:
    require all(0 <= x < 1000 for x in xs)
    ensure result == [2 * x for x in xs]
`, `impl doubled(xs: List[int]) -> List[int]:
    mut out: List[int] = []
    for x in xs:
        out.push(2 * x)
    return out
`},
	"sumOf": {`fn total(xs: List[int]) -> int:
    require all(0 <= x < 1000 for x in xs) and len(xs) < 1000
    ensure result == sum(x for x in xs)
`, `impl total(xs: List[int]) -> int:
    mut out = 0
    for x in xs:
        out += x
    return out
`},
	"find": {`fn find(xs: List[int], wanted: int) -> Option[int]:
    ensure result is None implies not wanted in xs
    ensure result is Some implies 0 <= result.value < len(xs) and xs[result.value] == wanted
    ensure result is Some implies all(xs[k] != wanted for k in range(result.value))
`, `impl find(xs: List[int], wanted: int) -> Option[int]:
    for i, x in xs:
        if x == wanted:
            return Some(i)
    return None
`},
	"gcd": {`fn gcd(a: int, b: int) -> int:
    require a >= 0 and b >= 0
    decreases b
    if b <= 0:
        return a
    return gcd(b, a % b)
`, `impl gcd(a: int, b: int) -> int:
    mut x = a
    mut y = b
    while y > 0:
        decreases y
        rest = x % y
        x = y
        y = rest
    return x
`},
	"followed": {`fn dots(text: bytes, at: int) -> int:
    decreases len(text) - at
    if at < 0 or at >= len(text):
        return 0
    return (1 if text[at] == '.' else 0) + dots(text, at + 1)

fn countDots(text: bytes) -> int:
    return dots(text, 0)
`, `impl countDots(text: bytes) -> int:
    mut found = 0
    for code in text:
        if code == '.':
            found += 1
    return found
`},
	"nested": {`fn all2(rows: List[List[int]]) -> int:
    require len(rows) < 1000 and all(len(row) < 1000 for row in rows)
    ensure result == sum(len(row) for row in rows)
`, `impl all2(rows: List[List[int]]) -> int:
    mut out = 0
    for row in rows:
        for _ in row:
            out += 1
    return out
`},
	"distinct": {`fn hasTwice(xs: List[int]) -> bool:
    ensure result == any(any(xs[j] == xs[i] for j in range(i)) for i in range(len(xs)))
`, `impl hasTwice(xs: List[int]) -> bool:
    for i, x in xs:
        for j in range(i):
            if xs[j] == x:
                return true
    return false
`},
	"most": {`fn most(xs: List[int]) -> int:
    require len(xs) > 0
    ensure result in xs and all(x <= result for x in xs)
`, `impl most(xs: List[int]) -> int:
    mut best = xs[0]
    for x in xs:
        if x > best:
            best = x
    return best
`},
	"reversed": {`fn turned(xs: List[int]) -> List[int]:
    ensure len(result) == len(xs) and all(result[k] == xs[len(xs) - 1 - k] for k in range(len(xs)))
`, `impl turned(xs: List[int]) -> List[int]:
    mut out: List[int] = []
    n = len(xs)
    for i in range(n):
        out.push(xs[n - 1 - i])
    return out
`},
	"areWritten": {`fn joined(parts: List[bytes], count: int) -> bytes:
    decreases count
    if count <= 0 or count > len(parts):
        return ""
    return joined(parts, count - 1) + parts[count - 1] + ";"

fn written(parts: List[bytes], wanted: bytes) -> Option[bytes]:
    if wanted in parts:
        return None
    return Some("[" + joined(parts, len(parts)) + "]")
`, `impl written(parts: List[bytes], wanted: bytes) -> Option[bytes]:
    mut out: bytes = "["
    for part in parts:
        if part == wanted:
            return None
        out.append(part)
        out.push(';')
    out.push(']')
    return Some(out)
`},
	"split": {`type Counts(few: int, many: int)

fn isSmall(x: int) -> bool:
    return x < 10

fn counts(xs: List[int]) -> Counts:
    require len(xs) < 1000
    ensure result.few == sum(1 if isSmall(x) else 0 for x in xs)
    ensure result.few + result.many == len(xs)
`, `impl counts(xs: List[int]) -> Counts:
    mut few = 0
    mut many = 0
    for x in xs:
        if isSmall(x):
            few += 1
        else:
            many += 1
    return Counts(few, many)
`},
}

// ofLoops are the names in unwritten that are not those of a function.
var ofLoops = regexp.MustCompile(`\b(best|path|out|x|i|j|y|rest|found|code|row|n|part|few|many|_)\b`)

// renamed gives the names in a program others, in the order of the alphabet or against it.
func renamed(code string, against bool) string {
	var names []string
	for _, n := range ofLoops.FindAllString(code, -1) {
		if n != "_" && !slices.Contains(names, n) {
			names = append(names, n)
		}
	}
	by := map[string]string{"_": "_"}
	for i, n := range names {
		if against {
			i = len(names) - 1 - i
		}
		by[n] = fmt.Sprintf("%cword", 'a'+i)
	}
	return ofLoops.ReplaceAllStringFunc(code, func(n string) string { return by[n] })
}

// foundIn names a file for what foundWith found, in a process of its own.
const foundIn = "SARU_TEST_FOUND_IN"

// A loop needs no invariant that its promise or what stands within it already asks for.
// [spec: proving/invariants-are-found]
func TestInvariantsNeedNotBeWritten(t *testing.T) {
	t.Parallel()
	for name, p := range unwritten {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			if r := check(t, map[string]string{"spec.sa": p.spec, "a.sa": p.code}); !r.OK {
				t.Errorf("%s\n%v", p.code, r.Diagnostics)
			}
		})
	}
}

// foundWith says what is found of a few loops, with the names that rename gives, and after it
// how many steps that took.
func foundWith(t *testing.T, rename func(string) string) (string, []int) {
	t.Helper()
	var out strings.Builder
	var steps []int
	for _, name := range []string{"longest", "nested", "split"} {
		r := check(t, map[string]string{"spec.sa": unwritten[name].spec, "a.sa": rename(unwritten[name].code)})
		fmt.Fprintln(&out, name, r.OK, r.Proved, r.Loops)
		steps = append(steps, r.Steps)
	}
	return out.String(), steps
}

func asItIs(code string) string { return code }

// Which invariants are found depends on no name, or a new name would lose the proof of a line
// that nobody sees, and neither on what is in the cache nor on the machine: the search counts
// steps.
func TestFoundInvariantsAreTheSame(t *testing.T) {
	t.Setenv("SARU_CACHE", t.TempDir())
	found, steps := foundWith(t, asItIs)
	told := fmt.Sprint(found, steps)
	if file := os.Getenv(foundIn); file != "" {
		if err := os.WriteFile(file, []byte(told), 0o644); err != nil {
			t.Fatal(err)
		}
		return
	}
	if again, _ := foundWith(t, asItIs); again != found { // from the kept proofs
		t.Errorf("with a full cache it found\n%s\nand not\n%s", again, found)
	}
	for _, against := range []bool{false, true} {
		t.Setenv("SARU_CACHE", t.TempDir()) // or a proof under other names would do
		if now, _ := foundWith(t, func(code string) string { return renamed(code, against) }); strings.Count(now, " true ") != 3 {
			t.Errorf("with other names not all is proved:\n%s", now)
		}
	}
	for _, processors := range []string{"1", "16"} {
		file := filepath.Join(t.TempDir(), "found")
		run := exec.Command(os.Args[0], "-test.run=^TestFoundInvariantsAreTheSame$")
		run.Env = append(os.Environ(), "TESTS=", "PART=", "CHANGED=", "GOMAXPROCS="+processors, foundIn+"="+file, "SARU_CACHE="+t.TempDir())
		if said, err := run.CombinedOutput(); err != nil {
			t.Fatalf("on %s processors: %v\n%s", processors, err, said)
		}
		if now, err := os.ReadFile(file); err != nil || string(now) != told {
			t.Errorf("on %s processors it found\n%s\nand not\n%s", processors, now, told)
		}
	}
}

// What it takes to find invariants is counted like all else, and little enough that nobody writes them
// for the time alone.
func TestStepsForInvariantsNotWritten(t *testing.T) {
	t.Setenv("SARU_CACHE", t.TempDir())
	all := 0
	for name, p := range unwritten {
		files := map[string]string{"spec.sa": p.spec, "a.sa": p.code}
		first := check(t, files)
		all += first.Steps
		if again := check(t, files); first.Steps < 3000 || again.Steps < first.Steps/4 {
			t.Errorf("%s takes %d steps, and %d with its proofs kept, which leaves out the search", name, first.Steps, again.Steps)
		}
	}
	if t.Logf("%d steps", all); all > 2_000_000 {
		t.Errorf("%d loops take %d steps", len(unwritten), all)
	}
}

// An invariant that would be found may be written, and nothing is said against it.
func TestWrittenInvariantsAreWelcome(t *testing.T) {
	t.Parallel()
	p := unwritten["longest"]
	code := strings.NewReplacer("for _, path", "for i, path", "        best =", "        invariant best == longest(paths, i)\n        best =").Replace(p.code)
	if r := check(t, map[string]string{"spec.sa": p.spec, "a.sa": code}); !r.OK || len(r.Style) > 0 {
		t.Errorf("%v, %v", r.Diagnostics, r.Style)
	}
}

// What a variable was ahead of a loop is told apart from what it is in it, and so are the rounds
// of a loop from those of one around it.
func TestWhatIsToldOfLoops(t *testing.T) {
	t.Parallel()
	const spec = `fn swapped(mut xs: List[int]):
    ensure len(xs) == len(old(xs)) and all(x in old(xs) for x in xs)
`
	const code = `impl swapped(mut xs: List[int]):
    for i in range(len(xs) - 1):
        xs.swap(i, i + 1)
`
	var told []string
	for _, files := range []map[string]string{{"spec.sa": spec, "a.sa": code}, {"spec.sa": unwritten["nested"].spec, "a.sa": unwritten["nested"].code}} {
		for _, l := range check(t, files).Loops {
			told = append(told, l.Holds...)
		}
	}
	for _, says := range told {
		if a, b, ok := strings.Cut(says, " == "); ok && a == b {
			t.Error("the same words on both sides:", says)
		}
	}
	for _, want := range []string{"len(xs) == len(old(xs))", "round <= len(rows[(outer round)])"} {
		if !slices.Contains(told, want) {
			t.Errorf("%q is not among %q", want, told)
		}
	}
}

// wrongly gives the loops of unwritten a mistake each.
var wrongly = map[string][2]string{
	"longest": {"max(best, len(path))", "len(path)"}, "doubled": {"2 * x", "2 * x + 1"}, "sumOf": {"out += x", "out = x"},
	"find": {"Some(i)", "Some(0)"}, "gcd": {"y = rest", "y = 0"}, "nested": {"out += 1", "out += 2"},
	"most": {"x > best", "x < best"}, "reversed": {"n - 1 - i", "i"}, "split": {"many += 1", "few += 0"},
}

func refusesWrongLoops(t *testing.T, with Options) {
	t.Helper()
	for name, change := range wrongly {
		p := unwritten[name]
		code := strings.Replace(p.code, change[0], change[1], 1)
		if code == p.code {
			t.Fatal(name, "is not changed")
		}
		if r, err := CheckWith(write(t, map[string]string{"spec.sa": p.spec, "a.sa": code}), with); err != nil || r.OK {
			t.Errorf("%s is proved:\n%s", name, code)
		}
	}
}

// What is found is no more than a guess. Even if the search takes all that it asks for true,
// the kernel has to be shown each of it ahead of the loop and after a round.
func TestWrongGuessesAboutLoopsAreRefused(t *testing.T) {
	t.Setenv("SARU_CACHE", t.TempDir())
	with := Options{credulous: true}
	refusesWrongLoops(t, with)
	// One wrong guess takes the others along, which shows that they get as far as the kernel.
	p := unwritten["sumOf"]
	if r, err := CheckWith(write(t, map[string]string{"spec.sa": p.spec, "a.sa": p.code}), with); err != nil || r.OK {
		t.Error("no wrong guess was tried")
	}
}

// A loop that does something else is refused, and the message tells what is known of it.
func TestWrongLoopsWithoutInvariants(t *testing.T) {
	t.Parallel()
	refusesWrongLoops(t, Options{})
	const spec = `fn squares(n: int) -> int:
    require 0 <= n < 1000
    ensure 6 * result == n * (n + 1) * (2 * n + 1)
`
	const code = `impl squares(n: int) -> int:
    mut out = 0
    for i in range(n):
        out += (i + 1) * (i + 1)
    return out
`
	r := check(t, map[string]string{"spec.sa": spec, "a.sa": code})
	if r.OK {
		return // so much the better
	}
	if len(r.Loops) != 1 || !strings.Contains(fmt.Sprint(r.Diagnostics[0].Note), "of the loop in line 3 it was found that") {
		t.Errorf("nothing is said of the loop: %v, %q", r.Loops, r.Diagnostics[0].Note)
	}
}
