package toolchain

import (
	"errors"
	"io"
	"net"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/std"
)

// tool builds the first program of a package. Freed memory is spoiled and a
// leak ends the program with a code of its own.
func tool(t *testing.T, dir string) string {
	t.Helper()
	target := tested(t)
	prog, d := frontend.Load(&frontend.Package{Files: load(t, dir)}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	code, err := executable(prog, prog.Services[0].Run, native.Options{CheckMemory: true, Target: target})
	if err != nil {
		t.Fatal(err)
	}
	exe := filepath.Join(t.TempDir(), "tool")
	if err := writeProgram(exe, code); err != nil {
		t.Fatal(err)
	}
	return exe
}

func runIn(t *testing.T, dir, exe, input string, args ...string) (string, int) {
	t.Helper()
	c := exec.Command(exe, args...)
	c.Dir, c.Stdin, c.Env = dir, strings.NewReader(input), []string{"EMPTY=", "GREETING=hello=you"}
	out, err := c.CombinedOutput()
	var ended *exec.ExitError
	if err != nil && !errors.As(err, &ended) {
		t.Fatal(err)
	}
	return string(out), c.ProcessState.ExitCode()
}

// echo answers each connection with what it sent, in capitals, and hangs up.
func echo(t *testing.T) string {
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
			b := make([]byte, 100)
			n, _ := c.Read(b)
			io.WriteString(c, strings.ToUpper(string(b[:n])))
			c.Close()
		}
	}()
	return strconv.Itoa(l.Addr().(*net.TCPAddr).Port)
}

func TestProgramsReachTheSystem(t *testing.T) {
	t.Parallel()
	exe, port := tool(t, "testdata/probe"), echo(t)
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	unused := strconv.Itoa(l.Addr().(*net.TCPAddr).Port)
	l.Close()
	long := strings.Repeat("many bytes ", 10000)
	for _, c := range []struct {
		name, input, args, out string
		code                   int
	}{
		{"nothing", "", "", "", 0},
		{"write and read", "", "read a|write a one two|read a|write a 3|read a|write a |read a", "failed not found|fine|got one two|fine|got 3|fine|got ", 0},
		{"write leaves nothing else", "", "write a x|list .", "fine|names a ", 0},
		{"write to no directory", "", "write no/a x", "failed not found", 0},
		{"write to a directory", "", "directory d|write d x|write d/ x|list .", "fine|failed it is a directory|failed it is a directory|names d/ ", 0},
		{"append", "", "append a one|append a two|read a", "fine|fine|got onetwo", 0},
		{"parts", "", "write a 0123456789|part a 2 3|part a 8 5|part a 20 5|part a 0 0|part b 0 1", "fine|got 234|got 89|got |got |failed not found", 0},
		{"rename", "", "write a x|write b y|rename a b|read b|read a|rename a b", "fine|fine|fine|got x|failed not found|failed not found", 0},
		{"directories", "", "directory d|directory d|write d/a x|list d|remove d|remove d/a|remove d|list d", "fine|failed it exists already|fine|names a |failed the directory is not empty|fine|fine|failed not found", 0},
		{"list a file", "", "write a x|list a|remove a|remove a", "fine|failed it is no directory|fine|failed not found", 0},
		{"no path", "", "read |write  x|list ", "failed not found|failed not found|failed not found", 0},
		{"input", "typed", "input|input", "got typed|got ", 0},
		{"environment", "", "variable GREETING|variable EMPTY|variable GREET|variable ", "got hello=you|got |failed not found|failed not found", 0},
		{"code", "", "done 7|now", "", 7},
		{"no such code", "", "done 256", "", 255},
		{"connection", "", "connect 127.0.0.1 " + port + "|send hey|receive|receive|close|close", "opened|fine|got HEY|got |fine|failed error 9", 0},
		{"named host", "", "connect localhost " + port + "|send x|receive", "opened|fine|got X", 0},
		{"nobody there", "", "connect localhost " + unused, "failed connection refused", 0},
		{"no such port", "", "connect localhost 65536", "failed this makes no sense", 0},
		{"no such host", "", "connect 1.2.3.256 80|connect a..b 80|connect  80", "failed unknown host|failed unknown host|failed unknown host", 0},
		{"much", "", "write a " + long + "|read a", "fine|got " + long, 0},
	} {
		t.Run(c.name, func(t *testing.T) {
			var args []string
			if c.args != "" {
				for _, a := range strings.Split(c.args, "|") {
					word, rest, _ := strings.Cut(a, " ")
					args = append(args, word)
					switch word {
					case "write", "append", "rename", "connect":
						x, y, _ := strings.Cut(rest, " ")
						args = append(args, x, y)
					case "part":
						args = append(args, strings.Split(rest, " ")...)
					case "input", "receive", "close", "now":
					default:
						args = append(args, rest)
					}
				}
			}
			want := ""
			if c.out != "" {
				want = strings.ReplaceAll(c.out, "|", "\n") + "\n"
			}
			out, code := runIn(t, t.TempDir(), exe, c.input, args...)
			if out != want || code != c.code {
				t.Errorf("%q ended with %d and printed %.300q, want %d and %.300q", args, code, out, c.code, want)
			}
		})
	}
	out, _ := runIn(t, t.TempDir(), exe, "", "now", "sleep", "20", "now", "random", "3", "random", "3")
	m := regexp.MustCompile(`(?s)^time (\d+)\nfine\ntime (\d+)\n(.*)$`).FindStringSubmatch(out)
	if m == nil || len(m[3]) != 16 {
		t.Fatalf("printed %q", out)
	}
	from, _ := strconv.Atoi(m[1])
	to, _ := strconv.Atoi(m[2])
	if to-from < 19 || m[3][:8] == m[3][8:] {
		t.Errorf("slept from %d to %d, and random gave %q", from, to, m[3])
	}
}

// A file that is written again keeps its permissions.
func TestWriteKeepsPermissions(t *testing.T) {
	t.Parallel()
	exe, dir := tool(t, "testdata/probe"), t.TempDir()
	name := filepath.Join(dir, "a")
	if err := os.WriteFile(name, []byte("old"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.Chmod(name, 0o751); err != nil {
		t.Fatal(err)
	}
	runIn(t, dir, exe, "", "write", "a", "new")
	s, err := os.Stat(name)
	if err != nil || s.Mode() != 0o751 || s.Size() != 3 {
		t.Errorf("%v %v", s, err)
	}
}

func TestTasks(t *testing.T) {
	t.Parallel()
	exe, dir := tool(t, "../../examples/tasks"), t.TempDir()
	for _, c := range []struct {
		args, out string
		code      int
	}{
		{"", "", 0},
		{"add buy milk", "", 0},
		{"add write code", "", 0},
		{"done 1", "", 0},
		{"done 3", "there is no task with this number\n", 1},
		{"add", "usage: tasks [add WORDS | done NUMBER]\n", 1},
		{"", "1 x buy milk\n2 - write code\n", 0},
	} {
		if out, code := runIn(t, dir, exe, "", strings.Fields(c.args)...); out != c.out || code != c.code {
			t.Errorf("tasks %s ended with %d and printed %q", c.args, code, out)
		}
	}
}
