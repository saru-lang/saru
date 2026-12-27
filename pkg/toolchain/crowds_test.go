package toolchain

import (
	"context"
	"errors"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"testing"
	"time"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/interp"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/std"
)

// crowds has coroutines of every shape: they start others and wait for them,
// take, make and free memory on other threads than those that asked for it,
// recurse, and are left for the end of a scope to wait for.
const crowds = `
type Load(name: bytes, parts: List[List[int]], share: f64, tag: u8, wide: u32, on: bool)
type Figure = Empty | Path(points: List[int], name: bytes) | Count(count: int)
fn turn(n: int, k: int) -> int:
    if n < 0 or n > 10000000 or k < 0 or k > 10000000:
        return 7
    return (n * 31 + k) % 1000003
fn bits(n: int) -> int:
    decreases n
    if n < 2:
        return 1
    a = spawn bits(n - 1)
    b = bits(n - 2)
    return turn(a.wait(), b)
fn halves(take xs: List[int]) -> List[int]:
    decreases len(xs)
    if len(xs) < 2:
        return xs
    mut left: List[int] = []
    mut right: List[int] = []
    for i in range(len(xs)):
        if i % 2 == 0:
            left.push(xs[i])
        else:
            right.push(xs[i])
    a = spawn halves(left)
    b = spawn halves(right)
    mut out = b.wait()
    out.append(a.wait())
    return out
fn made(xs: view List[int], name: bytes, i: int, share: f64, tag: u8) -> Load:
    mut parts: List[List[int]] = []
    for k in range(i % 7):
        mut part: List[int] = []
        for j in range(k * 5 + len(xs)):
            part.push(turn(xs[j % len(xs)], j + i))
        parts.push(part)
    mut own = name.clone()
    own.push(97 + i % 26)
    return Load(own, parts, share * f64(i), tag, i * 1000 % 4294967296, i % 3 == 0)
fn seen(take l: Load) -> int:
    mut n = l.tag + l.wide + (1 if l.on else 0)
    for k in range(len(l.parts)):
        for j in range(len(l.parts[k])):
            n = turn(n, l.parts[k][j])
    for k in range(len(l.name)):
        n = turn(n, l.name[k])
    if l.share > 20.0:
        n += 1
    return n
fn shaped(xs: view List[int], i: int) -> Figure:
    if i % 3 == 0:
        return Empty
    if i % 3 == 1:
        return Count(len(xs))
    return Path(xs.clone(), "line".clone())
fn sized(take s: Figure) -> int:
    match s:
        case Empty:
            return 1
        case Count(n):
            return n
        case Path(points, name):
            return len(points) * 100 + len(name)
fn relay(take t: Coroutine[int], n: int) -> int:
    u = spawn turn(n, 1)
    return turn(t.wait(), u.wait())
fn inside(i: int, n: int) -> int:
    ts = [spawn turn(i, n), spawn turn(n, i)]
    return turn(bits(i % 9), len(ts))
fn wide(i: int, n: int) -> int:
    mut parts: List[Coroutine[int]] = []
    for k in range(i % 40):
        parts.push(spawn inside(k, n))
    mut sum = i
    for _ in range(len(parts)):
        part = parts.pop().wait()
        sum = turn(sum, part)
    return sum
fn half(x: f64) -> f64:
    return x / 2.0
fn quiet(xs: view List[int]):
    pass
fn left(xs: List[int], n: int) -> int:
    t = spawn quiet(xs)
    u = spawn halves(xs.clone())
    if n % 2 == 0:
        return n
    t.wait()
    return turn(n, len(u.wait()))
impl crowds(xs: List[int]) -> List[int]:
    mut out: List[int] = []
    out.push(bits(14))
    for i in range(len(halves(xs.clone()))):
        out.push(turn(i, xs[i]))
    mut given = xs.clone()
    given.push(5)
    for round in range(6):
        mut loads: List[Coroutine[Load]] = []
        mut shapes: List[Coroutine[Figure]] = []
        mut sums: List[Coroutine[int]] = []
        for i in range(20 + round):
            loads.push(spawn made(given, "load ", i, 1.5, i % 256))
            shapes.push(spawn shaped(given, i))
            sums.push(spawn wide(i, round))
        for _ in range(10):
            l = loads.pop().wait()
            r = spawn seen(l)
            out.push(r.wait())
            f = shapes.pop().wait()
            out.push(sized(f))
        for i in range(15):
            t = spawn turn(i, round)
            out.push(relay(t, i))
            s = sums.pop().wait()
            out.push(s)
            out.push(left(given, i))
        h = spawn half(f64(round))
        out.push(f64.trunc(h.wait() * 100.0))
    return out
`

// loaded reads a program and takes the proofs of the library at their word, as saru
// does. From one that is loaded, programs for several systems can be made.
func loaded(t *testing.T, code, spec string) *core.Program {
	t.Helper()
	prog, d := frontend.Load(&frontend.Package{Files: map[string]string{"a.sa": code, "spec.sa": spec}, Shown: true}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	return prog
}

// compiled makes the program of a function for a system, without a proof.
func compiled(t *testing.T, prog *core.Program, fn, target string) (exe []byte) {
	t.Helper()
	exe, err := executable(prog, prog.Fn(fn), native.Options{CheckMemory: true, Target: target})
	if err != nil {
		t.Fatal(err)
	}
	return exe
}

// Making a program leaves nothing behind that changes the next one. Tests that make
// it for several systems count on this.
func TestProgramsFromOneLoad(t *testing.T) {
	t.Parallel()
	prog := loaded(t, crowds, crowdsSpec)
	for _, each := range append(slices.Clone(Targets), Targets...) {
		if string(compiled(t, prog, "crowds", each)) != string(compiled(t, loaded(t, crowds, crowdsSpec), "crowds", each)) {
			t.Errorf("the program for %s depends on those that were made before", each)
		}
	}
}

// output runs a program that has to end soon.
func output(t *testing.T, exe string, args ...string) (string, error) {
	return outputWith(t, nil, exe, args...)
}

// outputWith does so with more variables in its environment.
func outputWith(t *testing.T, more []string, exe string, args ...string) (string, error) {
	ctx, stop := context.WithTimeout(t.Context(), 20*time.Second)
	defer stop()
	cmd := exec.CommandContext(ctx, exe, args...)
	cmd.Env = append(os.Environ(), more...)
	out, err := cmd.CombinedOutput()
	return string(out), err
}

const crowdsSpec = `
fn crowds(xs: List[int]) -> out: List[int]:
    ensure len(out) >= 0
`

// Races show seldom, so the same program runs many times.
func TestCrowds(t *testing.T) {
	target := tested(t)
	made := loaded(t, crowds, crowdsSpec)
	code := compiled(t, made, "crowds", target)
	for _, each := range targets(t) {
		if each != target {
			compiled(t, made, "crowds", each)
		}
	}
	prog := loaded(t, crowds, crowdsSpec) // to be interpreted, with what only proofs have
	defer func(n int) { interp.Budget = n }(interp.Budget)
	interp.Budget *= 100
	compare(t, rand.New(rand.NewSource(7)), prog, prog.Fn("crowds"), code)
	exe := filepath.Join(t.TempDir(), "crowds")
	if err := writeProgram(exe, code); err != nil {
		t.Fatal(err)
	}
	want, err := output(t, exe, "4", "8", "15", "16", "23", "42")
	if err != nil {
		t.Fatal(err)
	}
	for range 300 {
		if got, err := output(t, exe, "4", "8", "15", "16", "23", "42"); err != nil || got != want {
			t.Fatalf("one run gives %s, another %s, %v", want, got, err)
		}
	}
}

const depths = `
fn down(n: int) -> int:
    decreases n
    if n <= 0:
        return 0
    return (down(n - 1) + 1) % 1000000007
fn nested(n: int) -> int:
    decreases n
    if n <= 0:
        return 0
    t = spawn nested(n - 1)
    return (t.wait() + 1) % 1000000007
impl depths(kind: int, n: int) -> int:
    if kind == 0:
        a = spawn down(n)
        b = spawn down(n)
        return a.wait() + b.wait()
    t = spawn nested(n)
    return t.wait()
`

// A coroutine that calls too deep ends the program as any other code does, and
// coroutines that wait for each other need no more than memory.
func TestDepths(t *testing.T) {
	t.Parallel()
	target := tested(t)
	exe := filepath.Join(t.TempDir(), "depths")
	code := compiled(t, loaded(t, depths, "fn depths(kind: int, n: int) -> int:\n    ensure true\n"), "depths", target)
	if err := writeProgram(exe, code); err != nil {
		t.Fatal(err)
	}
	for _, c := range []struct{ kind, n, want string }{{"0", "50000", "100000\n"}, {"1", "1000000", "1000000\n"}} {
		if out, err := output(t, exe, c.kind, c.n); err != nil || out != c.want {
			t.Errorf("%v gives %q, %v", c, out, err)
		}
	}
	var exit *exec.ExitError
	if _, err := output(t, exe, "0", "100000000"); !errors.As(err, &exit) || exit.ExitCode() != native.ExitNoStack {
		t.Errorf("got %v", err)
	}
}
