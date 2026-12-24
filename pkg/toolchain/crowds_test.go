package toolchain

import (
	"context"
	"errors"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"testing"
	"time"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/interp"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/std"
)

// crowds has tasks of every shape: they start others and wait for them, take,
// make and free memory on other threads than those that asked for it, recurse,
// run parallel calls, and are left for the end of a scope to wait for.
const crowds = `
type Load(name: Bytes, parts: List[List[int]], share: float, tag: u8, wide: u32, on: bool)
type Figure = Empty | Path(points: List[int], name: Bytes) | Count(count: int)
fn turn(n: int, k: int) -> int:
    if n < 0 or n > 10000000 or k < 0 or k > 10000000:
        return 7
    return (n * 31 + k) % 1000003
fn bits(n: int) -> int:
    decreases n
    if n < 2:
        return 1
    a = start bits(n - 1)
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
    a = start halves(left)
    b = start halves(right)
    mut out = b.wait()
    out.append(a.wait())
    return out
fn made(xs: view List[int], name: Bytes, i: int, share: float, tag: u8) -> Load:
    mut parts: List[List[int]] = []
    for k in range(i % 7):
        mut part: List[int] = []
        for j in range(k * 5 + len(xs)):
            part.push(turn(xs[j % len(xs)], j + i))
        parts.push(part)
    mut own = name.own()
    own.push(97 + i % 26)
    return Load(own, parts, share * float(i), tag, i * 1000 % 4294967296, i % 3 == 0)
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
    return Path(xs.own(), "line".own())
fn sized(take s: Figure) -> int:
    match s:
        case Empty:
            return 1
        case Count(n):
            return n
        case Path(points, name):
            return len(points) * 100 + len(name)
fn relay(take t: Task[int], n: int) -> int:
    u = start turn(n, 1)
    return turn(t.wait(), u.wait())
fn inside(i: int, n: int) -> int:
    ts = [start turn(i, n), start turn(n, i)]
    return turn(bits(i % 9), len(ts))
fn wide(i: int, n: int) -> int:
    parts = [parallel inside(k, n) for k in range(i % 40)]
    mut sum = i
    for k in range(len(parts)):
        sum = turn(sum, parts[k])
    return sum
fn half(x: float) -> float:
    return x / 2.0
fn quiet(xs: view List[int]):
    pass
fn left(xs: List[int], n: int) -> int:
    t = start quiet(xs)
    u = start halves(xs.clone())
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
        mut loads: List[Task[Load]] = []
        mut shapes: List[Task[Figure]] = []
        mut sums: List[Task[int]] = []
        for i in range(20 + round):
            loads.push(start made(given, "load ", i, 1.5, i % 256))
            shapes.push(start shaped(given, i))
            sums.push(start wide(i, round))
        for i in range(10):
            l = loads.pop().wait()
            r = start seen(l)
            out.push(r.wait())
            f = shapes.pop().wait()
            out.push(sized(f))
        for i in range(15):
            t = start turn(i, round)
            out.push(relay(t, i))
            s = sums.pop().wait()
            out.push(s)
            out.push(left(given, i))
        h = start half(float(round))
        out.push(float.trunc(h.wait() * 100.0))
    return out
`

// tasked makes the program of a function for a system, without a proof.
func tasked(t *testing.T, code, spec, fn, target string) (exe []byte) {
	prog, d := frontend.Load(&frontend.Package{Files: map[string]string{"a.sa": code, "spec.sa": spec}}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	exe, err := executable(prog, prog.Fn(fn), true, target)
	if err != nil {
		t.Fatal(err)
	}
	return exe
}

// output runs a program that has to end soon.
func output(t *testing.T, exe string, args ...string) (string, error) {
	ctx, stop := context.WithTimeout(t.Context(), 20*time.Second)
	defer stop()
	out, err := exec.CommandContext(ctx, exe, args...).CombinedOutput()
	return string(out), err
}

const crowdsSpec = `
fn crowds(xs: List[int]) -> out: List[int]:
    ensure len(out) >= 0
`

// Races show seldom, so the same program runs many times.
func TestCrowds(t *testing.T) {
	if runtime.GOARCH != "arm64" {
		t.Skip("programs run on ARM64 only")
	}
	for _, target := range []string{MacOS, Linux} {
		if target != Host() {
			tasked(t, crowds, crowdsSpec, "crowds", target)
		}
	}
	prog, d := frontend.Load(&frontend.Package{Files: map[string]string{"a.sa": crowds, "spec.sa": crowdsSpec}}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	code := tasked(t, crowds, crowdsSpec, "crowds", Host())
	defer func(n int) { interp.Budget = n }(interp.Budget)
	interp.Budget *= 100
	compare(t, rand.New(rand.NewSource(7)), prog, prog.Fn("crowds"), code)
	exe := filepath.Join(t.TempDir(), "crowds")
	if err := os.WriteFile(exe, code, 0o755); err != nil {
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
    t = start nested(n - 1)
    return (t.wait() + 1) % 1000000007
impl depths(kind: int, n: int) -> int:
    if kind == 0:
        a = start down(n)
        b = start down(n)
        return a.wait() + b.wait()
    t = start nested(n)
    return t.wait()
`

// A task that calls too deep ends the program as any other code does, and tasks
// that wait for each other need no more than memory.
func TestDepths(t *testing.T) {
	if runtime.GOARCH != "arm64" {
		t.Skip("programs run on ARM64 only")
	}
	exe := filepath.Join(t.TempDir(), "depths")
	code := tasked(t, depths, "fn depths(kind: int, n: int) -> int:\n    ensure true\n", "depths", Host())
	if err := os.WriteFile(exe, code, 0o755); err != nil {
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
