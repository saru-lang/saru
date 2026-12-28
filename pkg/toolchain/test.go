package toolchain

import (
	"bytes"
	"errors"
	"fmt"
	"io/fs"
	"os"
	"os/exec"
	"os/signal"
	"path"
	"path/filepath"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"syscall"
	"time"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/interp"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/pkg/packages"
)

// Tested is what came of the tests of a package.
type Tested struct {
	OK      bool       `json:"ok"`
	Passed  int        `json:"passed"`
	Failed  int        `json:"failed"`
	Skipped int        `json:"skipped"`
	Tests   []*Outcome `json:"tests"`
	// Program is the file that the tests started in place of a program that was built for them.
	// It is taken as it is, so nothing says whether it uses memory rightly.
	Program string `json:"program,omitempty"`
	// Refused is what is wrong with a program or with the tests, of which none has run then.
	Refused *Result `json:"refused,omitempty"`
}

// The outcomes of a test.
const (
	Passed  = "passed"
	Failed  = "failed"
	Skipped = "skipped"
)

// Outcome is what came of one test.
type Outcome struct {
	Name    string        `json:"name"`
	Pos     core.Pos      `json:"position"`
	Outcome string        `json:"outcome"`
	Took    time.Duration `json:"took_ns"`
	// Lacks is what a test that was skipped has not found.
	Lacks    string    `json:"lacks,omitempty"`
	Failures []Failure `json:"failures,omitempty"`
	// Wrote is what a test that failed has written itself, and Programs what those have that
	// were still running at its end.
	Wrote    string   `json:"wrote,omitempty"`
	Programs []string `json:"programs,omitempty"`
}

// Failure is one thing that a test found otherwise than wanted.
type Failure struct {
	Place string `json:"place,omitempty"` // the file and the line of the call
	// Of says which of several cases it is. Wanted and Came are shown as f"{x}" shows them
	// within a list, so that text stands in quotes, and are "" if Why says what is wrong.
	Of     string `json:"of,omitempty"`
	Wanted string `json:"wanted,omitempty"`
	Came   string `json:"came,omitempty"`
	Why    string `json:"why,omitempty"`
	// Output and Errors are what a program has written that Why speaks of.
	Output string `json:"output,omitempty"`
	Errors string `json:"errors,omitempty"`
}

// TestOptions say which tests run, and who hears of each.
type TestOptions struct {
	Only    string         // the name of one test, or "" for all
	Program string         // what the tests of a program start, or "" to build it
	Limit   time.Duration  // of each test, or 0 for a minute
	Found   func(*Outcome) // is told of the tests in their order
}

const testLimit = time.Minute

// testVariable has the directory in which std::test leaves what the runner reads. What lies
// beside it in programsDir are the programs, and self is that of the package.
const (
	testVariable = "SARU_TEST"
	programsDir  = "programs"
	self         = "self"
	reportFile   = "report"
)

// Test proves the programs that the tests of the package in dir start, and the tests, and
// runs them.
func Test(dir string, o TestOptions) (*Tested, error) {
	root, err := packages.Tests(dir)
	if err != nil {
		return nil, err
	}
	isProgram := hasMain(dir)
	given := ""
	if o.Program != "" {
		if !isProgram {
			return nil, fmt.Errorf("%s is a library, whose tests start its examples, so --program has no use for it", dir)
		}
		if given, err = startable(o.Program); err != nil {
			return nil, err
		}
	}
	making, err := newMaker()
	if err != nil {
		return nil, err
	}
	refused := func(r *Result) *Tested { return &Tested{Tests: []*Outcome{}, Refused: r} }
	type answer struct {
		exe   string
		wrong *Result
		err   error
	}
	build := func(name string) (a answer) {
		if given != "" {
			return answer{exe: given}
		}
		a.exe, a.wrong, a.err = making.program(dir, name)
		return a
	}
	// The tests of a program start that, so it is made while they are looked at. Whether there
	// is a test of some name, and what that starts, shows only then.
	ahead := isProgram && o.Only == "" && given == ""
	own := make(chan answer, 1)
	if ahead {
		go func() { own <- build(".") }()
	}
	exe, tests, wrong, err := making.tests(dir, root, isProgram)
	if err != nil {
		return nil, err
	}
	if wrong != nil { // which says no less if the program is refused as well
		return refused(wrong), nil
	}
	tests = slices.DeleteFunc(tests, func(t frontend.Test) bool { return o.Only != "" && t.Name != o.Only })
	if len(tests) == 0 {
		return nil, fmt.Errorf("there is no test named %s", o.Only)
	}
	base, err := os.MkdirTemp("", "saru-test")
	if err != nil {
		return nil, err
	}
	defer os.RemoveAll(base)
	var programs []string
	for _, t := range tests {
		programs = append(programs, t.Programs...)
	}
	slices.Sort(programs)
	for _, name := range slices.Compact(programs) {
		var m answer
		if ahead {
			m = <-own
		} else {
			m = build(name)
		}
		if m.err == nil && m.wrong == nil {
			m.err = offer(base, name, m.exe)
		}
		if m.err != nil {
			return nil, m.err
		}
		if m.wrong != nil {
			return refused(m.wrong), nil
		}
	}
	r, err := runTests(exe, base, tests, o)
	if err == nil {
		r.Program = o.Program
	}
	return r, err
}

// startable gives the whole path of a file that the system can start. It is started for that, but
// ended before the first of its instructions, because what is traced stops there.
func startable(file string) (string, error) {
	at, err := filepath.Abs(file)
	if err != nil {
		return "", err
	}
	info, err := os.Stat(at)
	if err != nil {
		return "", fmt.Errorf("there is no program %s to test: %w", file, errors.Unwrap(err))
	}
	if info.IsDir() {
		return "", fmt.Errorf("%s is a directory, so it is no program to test", file)
	}
	c := exec.Command(at)
	c.SysProcAttr = &syscall.SysProcAttr{Ptrace: true}
	if err := c.Start(); err != nil {
		return "", fmt.Errorf("%s cannot be started: %w", file, errors.Unwrap(err))
	}
	c.Process.Kill()
	c.Wait()
	return at, nil
}

// tests proves the tests and gives the program that they are, or what is wrong with them.
func (m *maker) tests(dir string, root *frontend.Package, isProgram bool) (exe string, tests []frontend.Test, wrong *Result, err error) {
	how := native.Options{Target: Host()}
	key := m.key(root, how, frontend.TestsDir, fmt.Sprint(isProgram))
	have, ok, err := m.kept(key)
	if err != nil {
		return "", nil, nil, err
	}
	// Which programs there are does not show in the key, and one that is gone is refused.
	gone := func(name string) bool { return !hasMain(filepath.Join(dir, name)) }
	if ok && !slices.ContainsFunc(have.Tests, func(t frontend.Test) bool { return slices.ContainsFunc(t.Programs, gone) }) {
		return m.path(have), have.Tests, nil, nil
	}
	r, err := checkTests(dir, root, isProgram)
	if err != nil {
		return "", nil, nil, err
	}
	if !r.OK {
		return "", nil, r, nil
	}
	code, err := executable(r.program, r.program.Main, how)
	if err != nil {
		return "", nil, nil, err
	}
	if exe, err = keep(frontend.TestsDir, code); err != nil {
		return "", nil, nil, err
	}
	return exe, root.Named, nil, m.keep(key, made{filepath.Base(exe), root.Named})
}

// checkTests proves the tests, and finds the programs that each of them starts.
func checkTests(dir string, root *frontend.Package, isProgram bool) (*Result, error) {
	r, err := checkPackage(root, false, Options{})
	if err != nil {
		return nil, err
	}
	if r.program != nil {
		var wrong []*core.Diagnostic
		root.Named, wrong = apartFromHelpers(r.program, root.Named)
		wrong = append(wrong, startedBy(dir, r.program, root.Named, isProgram)...)
		r.Diagnostics = append(r.Diagnostics, wrong...)
		r.OK = r.OK && len(wrong) == 0
	}
	r.below(frontend.TestsDir)
	return r, nil
}

// below says of the places in r that their files are in a directory.
func (r *Result) below(dir string) {
	if dir == "." {
		return
	}
	in := func(file *string) {
		if !core.Foreign(*file) {
			*file = path.Join(dir, *file)
		}
	}
	for _, d := range r.Diagnostics {
		in(&d.Pos.File)
		for i := range d.Edits {
			in(&d.Edits[i].File)
		}
	}
}

// startedBy finds the programs that each of the tests starts, and says what is wrong with those
// that start none, or none that can be told ahead.
func startedBy(dir string, prog *core.Program, tests []frontend.Test, isProgram bool) (wrong []*core.Diagnostic) {
	refuse := func(at core.Pos, format string, args ...any) {
		wrong = append(wrong, &core.Diagnostic{Pos: at, Code: "test", Message: fmt.Sprintf(format, args...)})
	}
	starts := func(name string) bool {
		f := prog.Fn(name)
		return f != nil && f.Module == "std/test" && (strings.HasSuffix(name, ".run") || strings.HasSuffix(name, ".serve"))
	}
	programs := map[string][]string{} // by the function that starts them
	for _, f := range prog.Fns {
		if core.Foreign(f.Pos.File) {
			continue
		}
		callsIn(f.Body, func(e *core.Expr) {
			if e.Kind != core.Call || !starts(e.Name) {
				return
			}
			i := slices.IndexFunc(prog.Fn(e.Name).Params, func(p core.Param) bool { return p.Name == "program" })
			name, ok := textOf(prog, e.Args[i])
			switch {
			case !ok:
				refuse(e.Pos, "saru test builds the programs before it runs a test, so program is written out here or is a const")
			case isProgram && name != ".":
				refuse(e.Pos, "the tests of a program start that program, so leave out program")
			case !isProgram && name == ".":
				refuse(e.Pos, `the package is a library, so the test starts one of its examples, such as program = "examples/query"`)
			case !isProgram && (!strings.HasPrefix(name, "examples/") || path.Clean(name) != name):
				refuse(e.Pos, "the tests of a library start what is in its examples/, and %s is not there", name)
			case !isProgram && !hasMain(filepath.Join(dir, name)):
				refuse(e.Pos, "%s has no %s, so it is no program", name, frontend.EntryFile)
			default:
				programs[f.Name] = append(programs[f.Name], name)
			}
		})
	}
	for i, t := range tests {
		starting := false
		for name := range reachedFrom(prog, t.Name) {
			starting = starting || starts(name)
			tests[i].Programs = append(tests[i].Programs, programs[name]...)
		}
		slices.Sort(tests[i].Programs)
		tests[i].Programs = slices.Compact(tests[i].Programs)
		if !starting {
			refuse(t.Pos, "%s starts no program with test.run or test.serve; what a function gives is a law, so write it in spec.sa", t.Name)
		}
	}
	return wrong
}

// apartFromHelpers gives those of some functions without parameters and results that no other
// function calls, which are the tests. It refuses what no test reaches.
func apartFromHelpers(prog *core.Program, named []frontend.Test) (tests []frontend.Test, wrong []*core.Diagnostic) {
	called := map[core.Pos]bool{}
	for _, f := range prog.Fns {
		if f == prog.Main || core.Foreign(f.Pos.File) {
			continue
		}
		for _, n := range f.Calls {
			if g := prog.Fn(n); g != nil && g.Pos != f.Pos {
				called[g.Pos] = true
			}
		}
	}
	reached := map[core.Pos]bool{}
	for _, t := range named {
		if !called[t.Pos] {
			tests = append(tests, t)
			for name := range reachedFrom(prog, t.Name) {
				reached[prog.Fn(name).Pos] = true
			}
		}
	}
	for _, f := range prog.Fns {
		// A method belongs to its type, and the compiler says itself what no proof uses.
		if f == prog.Main || core.Foreign(f.Pos.File) || reached[f.Pos] || f.Proof || f.Constant || f.Self != "" || f.Extern || f.Embeds {
			continue
		}
		reached[f.Pos] = true // it is named once, for whatever types it is made
		wrong = append(wrong, &core.Diagnostic{Pos: f.Pos, Code: "test", Message: fmt.Sprintf("no test uses %s, and it is none itself: a test is a fn without parameters and without a result that no other fn calls", core.PlainName(f.Name))})
	}
	return tests, wrong
}

func hasMain(dir string) bool {
	_, ok, err := Program(dir)
	return ok && err == nil
}

// reachedFrom gives a function and all that it calls, be it through others.
func reachedFrom(prog *core.Program, name string) map[string]bool {
	seen := map[string]bool{}
	var reach func(name string)
	reach = func(name string) {
		f := prog.Fn(name)
		if f == nil || seen[name] {
			return
		}
		seen[name] = true
		for _, n := range f.Calls {
			reach(n)
		}
	}
	reach(name)
	return seen
}

// textOf gives a text that is written out, or that a constant has.
func textOf(prog *core.Program, e *core.Expr) (string, bool) {
	for e.Kind != core.Text && len(e.Args) == 1 {
		e = e.Args[0]
	}
	if e.Kind == core.Text {
		return e.Name, true
	}
	f := prog.Fn(e.Name)
	if e.Kind != core.Call || f == nil || !f.Constant {
		return "", false
	}
	v, err := interp.Constant(prog, f)
	if err != nil {
		return "", false
	}
	var out []byte
	for _, p := range v.Parts {
		if p.I == nil {
			return "", false
		}
		out = append(out, byte(p.I.Int64()))
	}
	return string(out), true
}

// callsIn goes through all expressions of the code in b.
func callsIn(b []*core.Stmt, visit func(*core.Expr)) {
	var expr func(e *core.Expr)
	expr = func(e *core.Expr) {
		if e == nil {
			return
		}
		visit(e)
		for _, a := range e.Args {
			expr(a)
		}
		for _, a := range e.Arms {
			expr(a.Guard)
			expr(a.Result)
			callsIn(a.Body, visit)
		}
	}
	for _, s := range b {
		if s.Ghost {
			continue
		}
		expr(s.Place)
		expr(s.Expr)
		callsIn(s.Then, visit)
		callsIn(s.Else, visit)
		callsIn(s.Runs, visit)
		for _, a := range s.Arms {
			expr(a.Guard)
			callsIn(a.Body, visit)
		}
	}
}

// program proves and builds a program that tests start, and gives its place in the cache, or
// what is wrong with it.
func (m *maker) program(dir, name string) (exe string, wrong *Result, err error) {
	at := filepath.Join(dir, name)
	root, err := packages.Load(at)
	if err != nil {
		return "", nil, err
	}
	how := native.Options{Target: Host(), CheckMemory: true}
	key := m.key(root, how)
	if have, ok, err := m.kept(key); err != nil || ok {
		return m.path(have), nil, err
	}
	r, f, err := provedIn(root, false, frontend.EntryName)
	if err != nil {
		return "", nil, err
	}
	if f == nil {
		r.below(name)
		return "", r, nil
	}
	code, err := executable(r.program, f, how)
	if err != nil {
		return "", nil, err
	}
	if exe, err = keep(path.Base(nameBelow(name)), code); err != nil {
		return "", nil, err
	}
	return exe, nil, m.keep(key, made{Program: filepath.Base(exe)})
}

// nameBelow gives the path of a program below programsDir.
func nameBelow(name string) string {
	if name == "." {
		return self
	}
	return name
}

// offer puts a program where std::test finds it.
func offer(base, name, exe string) error {
	at := filepath.Join(base, programsDir, nameBelow(name))
	if err := os.MkdirAll(filepath.Dir(at), 0o755); err != nil {
		return err
	}
	return os.Symlink(exe, at)
}

func runTests(exe, base string, tests []frontend.Test, o TestOptions) (*Tested, error) {
	if o.Limit == 0 {
		o.Limit = testLimit
	}
	stop := make(chan os.Signal, 1)
	signal.Notify(stop, os.Interrupt, syscall.SIGTERM)
	defer signal.Stop(stop)
	halt := make(chan struct{})
	done := make([]chan *Outcome, len(tests))
	failed := make(chan error, len(tests))
	places := make(chan struct{}, runtime.NumCPU())
	for i, t := range tests {
		done[i] = make(chan *Outcome, 1)
		go func() {
			places <- struct{}{}
			defer func() { <-places }()
			out, err := runTest(exe, filepath.Join(base, t.Name), t, o.Limit, halt)
			if err != nil {
				failed <- err
				return
			}
			done[i] <- out
		}()
	}
	r := &Tested{OK: true}
	for i := range tests {
		select {
		case out := <-done[i]:
			switch out.Outcome {
			case Passed:
				r.Passed++
			case Skipped:
				r.Skipped++
			default:
				r.Failed++
				r.OK = false
			}
			r.Tests = append(r.Tests, out)
			if o.Found != nil {
				o.Found(out)
			}
		case err := <-failed:
			close(halt)
			wait(places)
			return nil, err
		case <-stop:
			close(halt)
			wait(places)
			return nil, errors.New("interrupted, and what the tests had started is ended")
		}
	}
	return r, nil
}

// wait returns when no test holds a place any more.
func wait(places chan struct{}) {
	for range cap(places) {
		places <- struct{}{}
	}
}

// runTest runs one test in a directory and a group of processes of its own, which both go
// when it ends.
func runTest(exe, home string, t frontend.Test, limit time.Duration, halt chan struct{}) (*Outcome, error) {
	out := &Outcome{Name: t.Name, Pos: t.Pos}
	out.Pos.File = path.Join(frontend.TestsDir, out.Pos.File)
	select {
	case <-halt:
		return out, nil
	default:
	}
	work := filepath.Join(home, "work")
	if err := os.MkdirAll(work, 0o755); err != nil {
		return nil, err
	}
	defer os.RemoveAll(home)
	wrote, err := os.Create(filepath.Join(home, "wrote"))
	if err != nil {
		return nil, err
	}
	defer wrote.Close()
	c := exec.Command(exe, t.Name)
	c.Dir, c.Stdout, c.Stderr = work, wrote, wrote
	c.Env = append(os.Environ(), testVariable+"="+home)
	c.SysProcAttr = &syscall.SysProcAttr{Setpgid: true}
	begun := time.Now()
	if err := c.Start(); err != nil {
		return nil, err
	}
	end := func() { syscall.Kill(-c.Process.Pid, syscall.SIGKILL) }
	ended := make(chan struct{})
	late := false
	watched := make(chan struct{})
	go func() {
		defer close(watched)
		select {
		case <-ended:
		case <-halt:
			end()
		case <-time.After(limit):
			late = true
			end()
		}
	}()
	c.Wait()
	close(ended)
	<-watched
	end()
	out.Took = time.Since(begun)
	report, err := os.ReadFile(filepath.Join(home, reportFile))
	if err != nil && !errors.Is(err, fs.ErrNotExist) {
		return nil, err
	}
	out.read(report)
	if late {
		out.Failures = append(out.Failures, Failure{Why: fmt.Sprintf("the test was not done after %v", limit)})
	} else if status := c.ProcessState; !status.Success() && len(out.Failures) == 0 {
		out.Failures = append(out.Failures, Failure{Why: "the test itself ended with " + strings.TrimPrefix(status.String(), "exit status ") + meaning(strconv.Itoa(status.ExitCode()))})
	}
	switch {
	case len(out.Failures) > 0:
		out.Outcome, out.Lacks = Failed, ""
		out.leftIn(home)
	case out.Lacks != "":
		out.Outcome = Skipped
	default:
		out.Outcome = Passed
	}
	return out, nil
}

// read takes what std::test says: the sizes of five parts and then these.
func (o *Outcome) read(report []byte) {
	last := ""
	for len(report) > 0 {
		var parts [5]string
		var sizes [5]int
		for i := range sizes {
			n, rest, _ := bytes.Cut(report, []byte(" "))
			sizes[i], _ = strconv.Atoi(string(n))
			report = rest
		}
		for i, n := range sizes {
			n = min(n, len(report)) // a test that is ended while it writes leaves less
			parts[i], report = string(report[:n]), report[n:]
		}
		at := parts[1]
		if at != "" {
			at = path.Join(frontend.TestsDir, at)
		}
		switch parts[0] {
		case "differs":
			f := Failure{Place: at, Of: parts[2], Came: parts[3], Wanted: parts[4]}
			if f.Came == last {
				f.Why = "the program ended with " + last + meaning(last)
			}
			o.Failures = append(o.Failures, f)
		case "failed":
			o.Failures = append(o.Failures, Failure{Place: at, Why: parts[2], Output: parts[3], Errors: parts[4]})
		case "skipped":
			o.Lacks = parts[2]
		case "ended":
			last = parts[3]
			if last == strconv.Itoa(native.ExitLeak) && strings.HasSuffix(parts[4], native.LeftMemory) {
				o.Failures = append(o.Failures, Failure{Place: at, Why: "the program left memory at its end that nothing frees; this is a mistake of Saru, so please report it"})
			}
		}
	}
}

// meaning says when a program ends with a status by itself, which its main may give as well.
func meaning(status string) string {
	switch status {
	case "4":
		return ", as it does when the memory runs out"
	case "5":
		return ", as it does when the stack runs out"
	case "9":
		return ", as it does when memory is left at its end"
	case "7":
		return ", as it does when every coroutine waits for another"
	}
	return ""
}

// leftIn reads what the test has written, and those programs that still ran at its end.
func (o *Outcome) leftIn(home string) {
	text := func(name string) string {
		b, _ := os.ReadFile(filepath.Join(home, name))
		return string(b)
	}
	o.Wrote = text("wrote")
	names, _ := filepath.Glob(filepath.Join(home, "output*"))
	for _, n := range names {
		n = strings.TrimPrefix(filepath.Base(n), "output")
		if all := text("output"+n) + text("errors"+n); all != "" {
			o.Programs = append(o.Programs, all)
		}
	}
}
