package toolchain

import (
	"bytes"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"syscall"
	"testing"
	"unsafe"
)

const terminalsCode = `use std::os

fn main(args: List[bytes]) -> int:
    mut said: bytes = []
    said.append("a terminal" if os.isTerminal(os.stdout()) else "no terminal")
    size = os.terminalSize(os.stdout())
    if size is Some:
        said.append(f" of {size.value.columns} columns and {size.value.lines} lines")
    return 0 if os.stderr().write(said) is Ok else 1
`

// control asks the system about a terminal, or tells it something.
func control(t *testing.T, f *os.File, command uintptr, about unsafe.Pointer) {
	t.Helper()
	if _, _, err := syscall.Syscall(syscall.SYS_IOCTL, f.Fd(), command, uintptr(about)); err != 0 {
		t.Fatalf("ioctl %x: %v", command, err)
	}
}

// pseudoTerminal opens both sides of one: what a window would hold, and what a program gets.
func pseudoTerminal(t *testing.T) (window, terminal *os.File) {
	t.Helper()
	window, err := os.OpenFile("/dev/ptmx", os.O_RDWR|syscall.O_NOCTTY, 0)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { window.Close() })
	var name string
	if runtime.GOOS == "darwin" {
		var text [128]byte
		control(t, window, 0x20007454, nil) // TIOCPTYGRANT
		control(t, window, 0x20007452, nil) // TIOCPTYUNLK
		control(t, window, 0x40807453, unsafe.Pointer(&text))
		name = string(text[:bytes.IndexByte(text[:], 0)])
	} else {
		var locked, number uint32
		control(t, window, 0x40045431, unsafe.Pointer(&locked)) // TIOCSPTLCK
		control(t, window, 0x80045430, unsafe.Pointer(&number)) // TIOCGPTN
		name = fmt.Sprintf("/dev/pts/%d", number)
	}
	terminal, err = os.OpenFile(name, os.O_RDWR|syscall.O_NOCTTY, 0)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { terminal.Close() })
	return window, terminal
}

func TestTerminals(t *testing.T) {
	t.Parallel()
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "main.sa"), []byte(terminalsCode), 0o644); err != nil {
		t.Fatal(err)
	}
	exe := tool(t, dir)
	ask := func(out *os.File) string {
		t.Helper()
		var said strings.Builder
		c := exec.Command(exe)
		c.Stdout, c.Stderr = out, &said
		if err := c.Run(); err != nil {
			t.Fatal(err)
		}
		return said.String()
	}
	window, terminal := pseudoTerminal(t)
	resize := uintptr(0x5414) // TIOCSWINSZ
	if runtime.GOOS == "darwin" {
		resize = 0x80087467
	}
	for _, size := range []struct {
		lines, columns uint16
		want           string
	}{
		{0, 0, "a terminal"},
		{24, 80, "a terminal of 80 columns and 24 lines"},
		{0, 80, "a terminal"},
		{60, 0, "a terminal"},
		{65535, 40000, "a terminal of 40000 columns and 65535 lines"},
	} {
		control(t, window, resize, unsafe.Pointer(&[4]uint16{size.lines, size.columns, 7, 9}))
		if got := ask(terminal); got != size.want {
			t.Errorf("%d lines and %d columns: %q", size.lines, size.columns, got)
		}
	}
	reading, writing, err := os.Pipe()
	if err != nil {
		t.Fatal(err)
	}
	defer reading.Close()
	defer writing.Close()
	file, err := os.Create(filepath.Join(dir, "out"))
	if err != nil {
		t.Fatal(err)
	}
	defer file.Close()
	for name, out := range map[string]*os.File{"a pipe": writing, "a file": file, "/dev/null": nil} {
		if got := ask(out); got != "no terminal" {
			t.Errorf("%s: %q", name, got)
		}
	}
}
