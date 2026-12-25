package toolchain

import (
	"io"
	"net"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"testing"
	"time"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/std"
)

// waits has tasks that wait for the system. The library calls it as these do.
const waits = `
use std.syscall
fn nap(i: int, ms: int) -> int:
    over = syscall.sleep(ms)
    return i % 7
fn naps(n: int, ms: int) -> int:
    begin = syscall.now()
    mut ts: List[Task[int]] = []
    for i in range(n):
        ts.push(start nap(i, ms + i % 10))
    mut sum = 0
    for i in range(n):
        x = ts.pop().wait()
        sum += x
    return sum if syscall.now() - begin >= ms else -1
fn echo(port: int, i: int, rounds: int) -> int:
    file = syscall.connect([127, 0, 0, 1], port, 0, 20)
    if file < 0:
        return file
    mut sum = 0
    for r in range(rounds):
        mut data: Bytes = []
        for k in range(10 + i * 997 % 300000):
            data.push((i + k + r) % 251)
        sent = start sends(file, data)
        mut got: Bytes = []
        got.reserve(len(data))
        for k in range(1000000):
            if len(got) >= len(data):
                break
            n = syscall.read(file, mut got, syscall.most)
            if n <= 0:
                return -10000 + n
        if sent.wait() != 0 or got != data:
            return -20000
        sum += len(got)
    gone = syscall.close(file)
    return sum
fn sends(file: int, data: Bytes) -> int:
    return syscall.put(file, data)
fn echoes(port: int, n: int) -> int:
    mut ts: List[Task[int]] = []
    for i in range(n):
        if i % 10 == 9:
            ts.push(start alone echo(port, i, 3))
        else:
            ts.push(start echo(port, i, 3))
    mut sum = 0
    for i in range(n):
        x = ts.pop().wait()
        if x < 0:
            return x
        sum += x
    return sum
fn own(i: int) -> int:
    a = start nap(i, 0)
    b = start nap(i, 1)
    c = start alone nap(i + 1, 1)
    return a.wait() + b.wait() + c.wait()
fn alones(n: int, k: int) -> int:
    mut sum = 0
    for round in range(k):
        mut ts: List[Task[int]] = []
        for i in range(n):
            ts.push(start alone own(i))
        for i in range(n):
            x = ts.pop().wait()
            sum += x
    return sum
fn listen() -> int:
    mut data: Bytes = []
    data.reserve(1)
    return syscall.read(0, mut data, syscall.most)
fn listens(n: int) -> int:
    mut ts: List[Task[int]] = []
    for i in range(n):
        ts.push(start listen())
    mut sum = naps(100, 1)
    ready = syscall.put(1, "ready\n")
    for i in range(n):
        x = ts.pop().wait()
        sum += 1000 if x > 0 else 0
    return sum
impl waits(kind: int, a: int, b: int) -> int:
    if kind == 0:
        return naps(a, b)
    if kind == 1:
        return echoes(a, b)
    if kind == 2:
        return alones(a, b)
    return listens(a)
`

func TestWaits(t *testing.T) {
	target := tested(t)
	exe := filepath.Join(t.TempDir(), "waits")
	files := map[string]string{"a.sa": waits, "spec.sa": "fn waits(kind: int, a: int, b: int) -> int:\n    ensure true\n"}
	for _, each := range Targets {
		prog, d := frontend.Load(&frontend.Package{Files: files, Std: true}, std.Module)
		if d != nil {
			t.Fatal(d)
		}
		code, err := executable(prog, prog.Fn("waits"), native.Options{CheckMemory: true, Target: each})
		if err != nil {
			t.Fatal(err)
		}
		if each != target {
			continue
		}
		if err := writeProgram(exe, code); err != nil {
			t.Fatal(err)
		}
	}
	naps := func(n int) (sum int) {
		for i := range n {
			sum += i % 7
		}
		return sum
	}
	port := echoServer(t)
	echoed := 0
	for i := range 100 {
		echoed += 3 * (10 + i*997%300000)
	}
	own := 0
	for i := range 20 {
		own += 10 * (2*(i%7) + (i+1)%7)
	}
	for _, c := range []struct{ kind, a, b, want, runs int }{
		{0, 1000, 20, naps(1000), 10},
		{0, 100000, 200, naps(100000), 1},
		{1, port, 100, echoed, 5},
		{2, 20, 10, own, 10},
	} {
		for range c.runs {
			out, err := output(t, exe, strconv.Itoa(c.kind), strconv.Itoa(c.a), strconv.Itoa(c.b))
			if err != nil || out != strconv.Itoa(c.want)+"\n" {
				t.Fatalf("%v gives %q, %v", c, out, err)
			}
		}
	}

	t.Run("idle", func(t *testing.T) {
		cmd := exec.Command(exe, "0", "1000", "1000")
		if err := cmd.Run(); err != nil {
			t.Fatal(err)
		}
		if used := cmd.ProcessState.UserTime() + cmd.ProcessState.SystemTime(); used > 300*time.Millisecond {
			t.Errorf("a second of waiting takes %v of the processors", used)
		}
	})

	// Several tasks read the same input, while others go on.
	t.Run("input", func(t *testing.T) {
		cmd := exec.CommandContext(t.Context(), exe, "3", "4", "0")
		in, _ := cmd.StdinPipe()
		out, _ := cmd.StdoutPipe()
		if err := cmd.Start(); err != nil {
			t.Fatal(err)
		}
		late := time.AfterFunc(20*time.Second, func() { cmd.Process.Kill() })
		defer late.Stop()
		ready := make([]byte, 6)
		if _, err := io.ReadFull(out, ready); err != nil {
			t.Fatal(err)
		}
		in.Write([]byte("a"))
		in.Close()
		rest, _ := io.ReadAll(out)
		if err := cmd.Wait(); err != nil || strings.TrimSpace(string(rest)) != strconv.Itoa(naps(100)+1000) {
			t.Errorf("got %q, %v", rest, err)
		}
	})
}

// echoServer sends back what comes, until the test ends.
func echoServer(t *testing.T) (port int) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { l.Close() })
	go func() {
		for {
			c, err := l.Accept()
			if err != nil {
				return
			}
			go func() {
				io.Copy(c, c)
				c.Close()
			}()
		}
	}()
	return l.Addr().(*net.TCPAddr).Port
}
