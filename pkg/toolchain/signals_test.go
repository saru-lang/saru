package toolchain

import (
	"os/exec"
	"strings"
	"syscall"
	"testing"
	"time"
)

// signals sends signals to itself with the help of a shell. It gives 0, or the
// number of the first check that fails, unless a signal ends it.
const signals = `use std::errors
use std::os::process
use std::os::signal
use std::time

fn tell(line: bytes) -> bool:
    c = process.command("sh", ["-c", line.clone()])
    out = c.run()
    return out is Ok and out.value.status == process.Code(0)

fn busy(n: int) -> int:
    require 0 <= n < 1000
    mut sum = n
    for i in range(2000000):
        invariant 0 <= sum < 1000003
        sum = (sum * 31 + i) % 1000003
    return sum

fn passOn(numbers: List[int], move out: Sender[int]) -> Result[Void, errors.Problem]:
    require all(signal.canWatch(n) for n in numbers)
    watcher = try signal.watch(numbers)
    for _ in range(3):
        n = watcher.receive()
        if n is Some:
            try out.send(n.value)
    return Ok

fn storm(n: int) -> bool:
    return tell("for i in $(seq 200); do kill -USR1 $PPID; done")

fn watched() -> int:
    held = signal.watch([signal.interrupt, signal.userOne(), signal.terminate])
    if held is Err:
        return 1
    more = signal.watch([signal.quit])
    if more is Ok or more.why != errors.InUse:
        return 2
    for _ in range(20):
        if not tell("kill -TERM $PPID"):
            return 3
        if held.value.receive() != Some(signal.terminate):
            return 4
        if not tell("kill -INT $PPID"):
            return 5
        if held.value.receive() != Some(signal.interrupt):
            return 6
    # Other programs do not get what is asked for here.
    c = process.command("sh", ["-c", "kill -TERM $$"])
    other = c.run()
    if other is Err or other.value.status != process.Signal(15):
        return 7
    # Many signals come while coroutines work on small stacks.
    mut work: List[Coroutine[int]] = []
    for i in range(60):
        work.push(spawn busy(i))
    blows = spawn storm(0)
    begun = time.monotonic()
    for _ in range(5):
        slept = time.sleep(100 * time.millisecond)
        if slept is Err:
            return 8
    if time.monotonic() - begun < 500 * time.millisecond:
        return 9
    for i in range(60):
        invariant len(work) == 60 - i
        got = work.pop().wait()
        if got < 0:
            return 10
    if not blows.wait():
        return 11
    return 0

impl f(n: int) -> int:
    first = watched()
    if first != 0:
        return first
    # The signals that nobody has looked at are gone with the first watcher.
    out, inbox = Channel[int].new(4)
    wanted = [signal.terminate, signal.userTwo()]
    passing = spawn passOn(wanted, out)
    _ = time.sleep(50 * time.millisecond)
    if not tell("kill -TERM $PPID; sleep 0.1; kill -USR2 $PPID; sleep 0.1; kill -TERM $PPID"):
        return 12
    mut sum = 0
    for x in inbox:
        if sum < 1000:
            sum += x
    if sum != 30 + signal.userTwo():
        return 13
    _ = passing.wait()
    if n > 0:
        _ = tell("kill -USR1 $PPID; sleep 5")
        return 14
    return 0
`

func TestSignals(t *testing.T) {
	t.Parallel()
	exe := program(t, signals, "fn f(n: int) -> int:\n    ensure true\n", "f")
	if out, err := output(t, exe, "0"); err != nil || strings.TrimSpace(out) != "0" {
		t.Fatalf("check %s fails, %v", out, err)
	}
	// Without a watcher the signal does again what it did.
	c := exec.Command(exe, "1")
	stop := time.AfterFunc(20*time.Second, func() { c.Process.Kill() })
	defer stop.Stop()
	c.Run()
	if s := c.ProcessState.Sys().(syscall.WaitStatus); !s.Signaled() || s.Signal() != syscall.SIGUSR1 {
		t.Fatal(c.ProcessState)
	}
}
