package toolchain

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"os/exec"
	"sync"
	"testing"
	"time"
)

// The tests start thousands of programs, and hold gigabytes while they make others. macOS copies
// the tables of all that memory for each start, and then each page that is written to, which took
// a third of the processor time of all tests. So another process does it, which TestMain starts
// while there is little memory: the same executable, which does nothing else then.

const startsPrograms = "SARU_STARTS_PROGRAMS"

// start asks for a program, and ended says how that went.
type start struct {
	N    int
	Args []string // with the program itself ahead
	Env  []string
	Dir  string
	Only bool // take what it writes, and not what it says to the standard error
}

type ended struct {
	N    int
	Out  []byte
	Code int    // -1 if a signal ended it
	Err  string // "" if all went well
}

func (e *ended) Error() string { return e.Err }

// starter is that process.
type starter struct {
	cmd  *exec.Cmd
	in   io.WriteCloser
	lock sync.Mutex
	n    int
	wait map[int]chan *ended
	gone error
}

var starting *starter

// startPrograms is what the other process does until nobody can ask any more.
func startPrograms() {
	in, out := json.NewDecoder(os.Stdin), json.NewEncoder(os.Stdout)
	var lock sync.Mutex
	var all sync.WaitGroup
	for {
		s := &start{}
		if in.Decode(s) != nil {
			break
		}
		all.Go(func() {
			ctx, stop := context.WithTimeout(context.Background(), 20*time.Second)
			defer stop()
			cmd := exec.CommandContext(ctx, s.Args[0], s.Args[1:]...)
			cmd.Env, cmd.Dir = s.Env, s.Dir
			e, run := &ended{N: s.N}, cmd.CombinedOutput
			if s.Only {
				run = cmd.Output
			}
			var err error
			if e.Out, err = run(); err != nil {
				e.Err, e.Code = err.Error(), cmd.ProcessState.ExitCode()
			}
			lock.Lock()
			defer lock.Unlock()
			if err := out.Encode(e); err != nil {
				os.Exit(1)
			}
		})
	}
	all.Wait()
}

func newStarter() (*starter, error) {
	self, err := os.Executable()
	if err != nil {
		return nil, err
	}
	s := &starter{cmd: exec.Command(self), wait: map[int]chan *ended{}}
	s.cmd.Env = append(os.Environ(), startsPrograms+"=1")
	s.cmd.Stderr = os.Stderr
	out, err := s.cmd.StdoutPipe()
	if err == nil {
		s.in, err = s.cmd.StdinPipe()
	}
	if err == nil {
		err = s.cmd.Start()
	}
	if err != nil {
		return nil, err
	}
	go func() {
		from := json.NewDecoder(out)
		for {
			e := &ended{}
			err := from.Decode(e)
			s.lock.Lock()
			if err != nil {
				s.gone = fmt.Errorf("nothing starts programs any more: %w", err)
				for _, w := range s.wait {
					close(w)
				}
				s.wait = nil
				s.lock.Unlock()
				return
			}
			s.wait[e.N] <- e
			delete(s.wait, e.N)
			s.lock.Unlock()
		}
	}()
	return s, nil
}

// run runs a program that has to end within 20 seconds, as CombinedOutput does or, with only, as
// Output does.
func (s *starter) run(only bool, exe string, args ...string) (string, error) {
	dir, err := os.Getwd()
	if err != nil {
		return "", err
	}
	came := make(chan *ended, 1)
	s.lock.Lock()
	if s.gone != nil {
		s.lock.Unlock()
		return "", s.gone
	}
	s.n++
	s.wait[s.n] = came
	text, err := json.Marshal(start{s.n, append([]string{exe}, args...), os.Environ(), dir, only})
	if err == nil {
		_, err = s.in.Write(text)
	}
	s.lock.Unlock()
	if err != nil {
		return "", err
	}
	e := <-came
	if e == nil {
		return "", errors.New("the process that starts programs has ended")
	}
	if e.Err != "" {
		return string(e.Out), e
	}
	return string(e.Out), nil
}

// end waits for the process, so that whoever measures the tests sees what it took.
func (s *starter) end() error { return errors.Join(s.in.Close(), s.cmd.Wait()) }

// exitCode is what a program that run or os/exec ran gave the system, and false if it ended well
// or never began.
func exitCode(err error) (int, bool) {
	var e *ended
	var x *exec.ExitError
	switch {
	case errors.As(err, &e):
		return e.Code, true
	case errors.As(err, &x):
		return x.ExitCode(), true
	}
	return 0, false
}

// What the other process runs gives what os/exec gives here, whoever else runs something.
func TestProgramsStartedForTheTests(t *testing.T) {
	t.Parallel()
	for _, c := range []struct{ name, script string }{
		{"both in their order", "echo a; echo b >&2; echo c"},
		{"a code", "echo a; exit 7"},
		{"a signal", "echo a; kill -9 $$"},
		{"bytes that are no text", `printf '\000\377\n'`},
		{"arguments", `printf '%s|' "$@"`},
		{"the directory and the environment", "pwd; env | grep -v '^_=' | sort"},
	} {
		for _, only := range []bool{false, true} {
			t.Run(fmt.Sprint(c.name, only), func(t *testing.T) {
				t.Parallel()
				args := []string{"-c", c.script, "sh", "", "two words", "é"}
				cmd := exec.Command("/bin/sh", args...)
				run := cmd.CombinedOutput
				if only {
					run = cmd.Output
				}
				want, wrong := run()
				got, err := starting.run(only, "/bin/sh", args...)
				if got != string(want) || (err == nil) != (wrong == nil) || err != nil && err.Error() != wrong.Error() {
					t.Errorf("got %q, %v and not %q, %v", got, err, want, wrong)
				}
				code, failed := exitCode(err)
				if of, also := exitCode(wrong); code != of || failed != also {
					t.Errorf("the code is %d, %t and not %d, %t", code, failed, of, also)
				}
			})
		}
	}
	if _, err := starting.run(false, "/nowhere/at all"); err == nil {
		t.Error("a program that is not there runs")
	}
}
