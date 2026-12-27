package toolchain

import (
	"io"
	"net"
	"os"
	"os/exec"
	"path/filepath"
	"testing"
	"time"
)

// A worker that waits for the system without a limit has to be told of a time
// that another coroutine starts to wait for, or that coroutine sleeps until
// something else happens. There is only one connection, so nothing else does.
func TestWaitsForATimeBesideAListener(t *testing.T) {
	const code = `use std::net
use std::time

impl f(address: bytes) -> int:
    match take net.listen(address):
        case Ok(l):
            for c in l:
                spawn tell(c)
            return 0
        case Err(_):
            return 1

fn tell(take given: net.Connection):
    c = given
    for _ in range(5):
        match c.write("tick"):
            case Ok:
                pass
            case Err(_):
                return
        match time.sleep(20 * time.millisecond):
            case Ok:
                pass
            case Err(_):
                return
`
	exe := program(t, code, "fn f(address: bytes) -> int:\n    ensure true\n", "f")
	address := "127.0.0.1:" + freePort(t)
	file := filepath.Join(t.TempDir(), "address")
	if err := os.WriteFile(file, []byte(address), 0o600); err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command(exe, file)
	if err := cmd.Start(); err != nil {
		t.Fatal(err)
	}
	defer func() { cmd.Process.Kill(); cmd.Wait() }()
	for range 10 {
		var c net.Conn
		for n := 0; ; n++ {
			var err error
			if c, err = net.Dial("tcp", address); err == nil {
				break
			} else if n == 200 {
				t.Fatal(err)
			}
			time.Sleep(20 * time.Millisecond)
		}
		c.SetDeadline(time.Now().Add(5 * time.Second))
		got, err := io.ReadAll(c)
		c.Close()
		if err != nil || string(got) != "tickticktickticktick" {
			t.Fatalf("%q %v", got, err)
		}
	}
}
