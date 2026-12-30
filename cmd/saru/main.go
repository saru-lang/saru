package main

import (
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"runtime/debug"
	"strings"
	"time"

	"github.com/saru-lang/saru/pkg/ir"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/pkg/packages"
	"github.com/saru-lang/saru/pkg/toolchain"
)

const usage = `usage: saru COMMAND [FLAGS] DIR ...

  check   [--json] [--only FUNCTION] [--strict] DIR
          prove that the package in DIR does what its spec.sa says, and say what
          makes its code hard to read or slow; with --strict, fail if anything does
  doc guide [PAGE]
          print the guide to Saru, for whoever writes it
  doc     [--json] std
          list the modules of the standard library
  doc     [--json] NAME
          list what a module of the library offers, such as std::uuid, or a type
          of the language, such as List
  doc     [--json] DIR [MODULE]
          list what other modules can use of the package in DIR, or of a module
          that a use line of it names
  fmt     [--check] DIR
          give the files of the package one layout and one order; with --check,
          list what is out of place and change nothing
  run     [--check-memory] [--without PASSES] DIR [ARGUMENTS]
          prove the program in DIR, then run it
  test    [--json] [--only TEST] [--program FILE] [--strict] DIR
          prove the package in DIR and what stands in its tests/, run the tests,
          and say where the program does something else than they want; with
          --program, start FILE and build no program; with --strict, fail if a
          test is skipped
  build   [--json] [--check-memory] [--target SYSTEM] [--without PASSES]
          [-o FILE] DIR
          prove the program in DIR, then write an executable
  perf    [--json] DIR [ARGUMENTS]
          prove the program in DIR, then measure it and show its slowest lines
  add     [-C DIR] [--as NAME] PACKAGE[@VERSION]
          let the package use another one, such as github.com/owner/name or
          ../name, or give it the version
  remove  [-C DIR] PACKAGE
          undo that
  update  [-C DIR] [PACKAGE[@VERSION]]
          give one package or all in saru.toml their newest version; one that
          only others need gets a line of its own
  pkg deps [-C DIR] [PACKAGE]
          show the tree of packages, or who needs this one, with the versions
          that each asked for
  version say which saru this is

A directory with a file main.sa is a program, which begins at its fn main. For
any other, run, build and perf take the name of a function of its spec.sa after
DIR. A directory that is called guide or std is ./guide or ./std to doc.

Where -C DIR can be given, the package is that in the current directory without
it. add and update check the package first, and change nothing if that fails.

--without leaves out optimizations, which are named with commas between them, or
all of them. A program that is right only then shows a mistake of the compiler.
`

var errRejected = errors.New("rejected")

func main() {
	thrift()
	if err := run(os.Args[1:]); err != nil {
		if err != errRejected {
			fmt.Fprintln(os.Stderr, "saru:", err)
			os.Exit(2)
		}
		os.Exit(1)
	}
}

func run(args []string) error {
	if len(args) == 0 {
		return errors.New("no command\n" + usage)
	}
	name := args[0]
	if name == "help" || name == "-h" || name == "--help" {
		fmt.Print(usage)
		return nil
	}
	if name == "version" || name == "--version" {
		fmt.Println("saru", version())
		return nil
	}
	if name == "pkg" {
		if len(args) < 2 || args[1] != "deps" {
			return errors.New("pkg takes the command deps\n" + usage)
		}
		name, args = "pkg deps", args[1:]
	}
	flags := flag.NewFlagSet(name, flag.ContinueOnError)
	flags.Usage = func() { fmt.Fprint(os.Stderr, usage) }
	parse := func(least, most int) ([]string, error) {
		if err := flags.Parse(args[1:]); err != nil {
			return nil, err
		}
		if n := flags.NArg(); n < least || n > most {
			return nil, fmt.Errorf("%s has the wrong number of arguments\n%s", name, usage)
		}
		return flags.Args(), nil
	}
	const any = 1 << 30
	const spoil = "make the program fail on a leak and spoil freed memory"
	leave := func() *string {
		return flags.String("without", "", "the optimizations to leave out: all, or some of "+strings.Join(ir.Passes, ","))
	}
	asJSON := new(bool)
	place := new(string)
	switch name {
	case "add", "remove", "update", "pkg deps":
		flags.StringVar(place, "C", ".", "the directory of the package")
	case "run", "fmt":
	default:
		flags.BoolVar(asJSON, "json", false, "print the result as JSON")
	}
	switch name {
	case "check":
		only := flags.String("only", "", "prove the claims of one function and nothing else")
		strict := flags.Bool("strict", false, "fail if something makes the code hard to read or slow")
		rest, err := parse(1, 1)
		if err != nil {
			return err
		}
		if *strict && *only != "" {
			return errors.New("--strict looks at the whole package, so it does not go with --only")
		}
		o := toolchain.Options{Only: *only, Strict: *strict}
		var r *toolchain.Result
		if *asJSON {
			r, err = toolchain.CheckWith(rest[0], o)
			err = show(os.Stdout, r, err, true)
		} else {
			w := watch(os.Stdout, os.Stderr)
			o.Found, o.Begun = w.found, w.begun
			r, err = toolchain.CheckWith(rest[0], o)
			if w.end(); err == nil {
				err = sum(os.Stdout, r)
				searched(os.Stdout, r.Searched)
			}
		}
		if err != nil {
			return err
		}
		if *strict && len(r.Style) > 0 {
			return errRejected
		}
		return nil
	case "doc":
		rest, err := parse(1, 2)
		if err != nil {
			return err
		}
		switch {
		case rest[0] == "guide":
			return showGuide(os.Stdout, rest[1:], *asJSON)
		case rest[0] == "std" && len(rest) == 1 && *asJSON:
			return encode(library())
		case rest[0] == "std" && len(rest) == 1:
			return showLibrary(os.Stdout)
		}
		return doc(rest[0], strings.Join(rest[1:], ""), *asJSON)
	case "fmt":
		only := flags.Bool("check", false, "change nothing, and fail if a file is out of place")
		rest, err := parse(1, 1)
		if err != nil {
			return err
		}
		return format(rest[0], *only)
	case "run":
		memory, without := flags.Bool("check-memory", false, spoil), leave()
		rest, err := parse(1, any)
		if err != nil {
			return err
		}
		e, given, err := entry(rest)
		if err != nil {
			return err
		}
		r, err := toolchain.Run(rest[0], e, native.Options{CheckMemory: *memory, Without: passes(*without)}, given)
		return show(os.Stderr, r, err, false)
	case "test":
		only := flags.String("only", "", "run one test")
		program := flags.String("program", "", "test this file in place of a program that is built")
		strict := flags.Bool("strict", false, "fail if a test is skipped")
		rest, err := parse(1, 1)
		if err != nil {
			return err
		}
		o := toolchain.TestOptions{Only: *only, Program: *program}
		if !*asJSON {
			o.Found = func(t *toolchain.Outcome) { showTest(os.Stdout, t) }
		}
		r, err := toolchain.Test(rest[0], o)
		if err != nil {
			return err
		}
		return showTests(os.Stdout, r, *asJSON, *strict)
	case "build":
		out := flags.String("o", "", "the executable to write")
		memory, without := flags.Bool("check-memory", false, spoil), leave()
		target := flags.String("target", toolchain.Host(), "the system to build for: "+strings.Join(toolchain.Targets, ", "))
		rest, err := parse(1, 2)
		if err != nil {
			return err
		}
		e, given, err := entry(rest)
		if err != nil {
			return err
		}
		if len(given) > 0 {
			return fmt.Errorf("%s is a program, which begins at main, so build takes no function", rest[0])
		}
		if *out == "" {
			*out = e.Name
		}
		r, err := toolchain.Build(rest[0], e.Function, *out, native.Options{CheckMemory: *memory, Target: *target, Without: passes(*without)})
		return show(os.Stdout, r, err, *asJSON)
	case "perf":
		rest, err := parse(1, any)
		if err != nil {
			return err
		}
		e, given, err := entry(rest)
		if err != nil {
			return err
		}
		r, p, err := toolchain.Perf(rest[0], e.Function, given, os.Stdin)
		if p == nil {
			return show(os.Stderr, r, err, *asJSON)
		}
		return showProfile(p, *asJSON)
	case "add":
		as := flags.String("as", "", "the name that use lines call the package by")
		what, err := one(parse(1, 2))
		if err != nil {
			return err
		}
		p, err := packages.Add(*place, what, *as)
		if err != nil {
			return err
		}
		return change(p)
	case "update":
		what, err := one(parse(0, 2))
		if err != nil {
			return err
		}
		p, err := packages.Update(*place, what)
		if err != nil {
			return err
		}
		return change(p)
	case "remove":
		what, err := one(parse(1, 2))
		if err != nil {
			return err
		}
		p, err := packages.Remove(*place, what)
		if err != nil {
			return err
		}
		if err := p.Write(); err != nil {
			return err
		}
		fmt.Println(p)
		return nil
	case "pkg deps":
		what, err := one(parse(0, 2))
		if err != nil {
			return err
		}
		tree, err := packages.Deps(*place, what)
		fmt.Print(tree)
		return err
	}
	return fmt.Errorf("there is no command %s\n%s", name, usage)
}

// one gives the package that a command is about, or "".
func one(rest []string, err error) (string, error) {
	if len(rest) == 2 {
		return "", fmt.Errorf("this takes one package, and the directory stands after -C, as in -C %s", rest[0])
	}
	return strings.Join(rest, ""), err
}

// change proves the package with the packages that it is to have, and then
// writes that down.
func change(p *packages.Plan) error {
	r, broken, err := toolchain.Change(p)
	if err != nil {
		return err
	}
	if r.OK {
		fmt.Println(p)
		return nil
	}
	err = show(os.Stdout, r, nil, false)
	for _, b := range broken {
		fmt.Println(b)
	}
	fmt.Println("nothing was changed")
	return err
}

// version is that of the tag at the commit this was built from, or development
// where there is none. Go puts both into what it builds in a git repository.
func version() string {
	info, ok := debug.ReadBuildInfo()
	if !ok || info.Main.Version == "" {
		return "of an unknown version"
	}
	v := strings.TrimPrefix(info.Main.Version, "v")
	if strings.ContainsAny(v, "-(") {
		v = "development"
	}
	for _, s := range info.Settings {
		if s.Key == "vcs.revision" && len(s.Value) >= 7 {
			v += " (" + s.Value[:7] + ")"
		}
	}
	return v
}

// entry reads where to begin from what follows the flags: a directory, the name
// of a function unless the directory is a program, and the arguments.
func entry(rest []string) (toolchain.Entry, []string, error) {
	e, ok, err := toolchain.Program(rest[0])
	if err != nil || ok {
		return e, rest[1:], err
	}
	if len(rest) < 2 {
		return e, nil, fmt.Errorf("%s has no main.sa, so it is no program: name a function of it to run", rest[0])
	}
	return toolchain.Entry{Name: rest[1], Function: rest[1]}, rest[2:], nil
}

// passes reads a list of optimizations.
func passes(list string) []string {
	switch list {
	case "":
		return nil
	case "all":
		return ir.Passes
	}
	return strings.Split(list, ",")
}

// doc shows what other modules can use, as Saru would declare it.
func doc(dir, module string, asJSON bool) error {
	r, err := toolchain.Doc(dir, module)
	switch {
	case err != nil:
		return err
	case asJSON:
		if err := encode(r); err != nil {
			return err
		}
	default:
		for i, e := range r.Exports {
			if i > 0 {
				fmt.Println()
			}
			fmt.Println(e.Text)
		}
		if r.Guide != "" {
			fmt.Printf("\nhow it is used: saru doc guide %s\n", r.Guide)
		}
		for _, d := range r.Diagnostics {
			fmt.Fprintln(os.Stderr, d)
		}
	}
	if len(r.Diagnostics) > 0 {
		return errRejected
	}
	return nil
}

// format says what stands in another line than before, so that nobody has to
// search for it.
func format(dir string, only bool) error {
	r, err := toolchain.Format(dir, only)
	if err != nil {
		return err
	}
	for _, f := range r.Files {
		for _, m := range f.Moved {
			fmt.Printf("%s: %s  %d -> %d\n", f.Name, m.What, m.From, m.To)
		}
		if only && f.Lines > 0 {
			fmt.Printf("%s: %d lines have another layout, the first is line %d\n", f.Name, f.Lines, f.First)
		} else if only && len(f.Moved) == 0 {
			fmt.Printf("%s: empty lines are missing or too many, first at line %d\n", f.Name, f.First)
		}
	}
	for _, d := range r.Diagnostics {
		fmt.Fprintln(os.Stderr, d)
	}
	if len(r.Diagnostics) > 0 || only && len(r.Files) > 0 {
		return errRejected
	}
	return nil
}

func encode(v any) error {
	e := json.NewEncoder(os.Stdout)
	e.SetEscapeHTML(false)
	e.SetIndent("", "  ")
	return e.Encode(v)
}

func show(w io.Writer, r *toolchain.Result, err error, asJSON bool) error {
	if err != nil {
		return err
	}
	if asJSON {
		if err := encode(r); err != nil {
			return err
		}
	} else {
		for _, d := range r.Diagnostics {
			tell(w, d)
		}
		return sum(w, r)
	}
	if !r.OK {
		return errRejected
	}
	return nil
}

// sum prints what there is to say of a whole package.
func sum(w io.Writer, r *toolchain.Result) error {
	toWrite(w, r)
	fmt.Fprintf(w, "%d proved, %d reused, %d failed\n", r.Proved, r.Reused, shown(r))
	if n := len(r.Searched); n > 0 {
		fmt.Fprintf(w, "%d of the proofs were found by searching\n", n)
	}
	if r.Untried > 0 {
		fmt.Fprintf(w, "%d more claims wait until these are fixed\n", r.Untried)
	}
	if len(r.Trusted) > 0 {
		fmt.Fprintf(w, "taken at their word, as --only proves nothing else: %s\n", strings.Join(r.Trusted, ", "))
	}
	proposed(w, r)
	for _, p := range r.Written {
		fmt.Fprintf(w, "%s was written for Saru %s, and this is Saru %s\n", packages.Called(p.Package), p.Saru, version())
	}
	if r.Reminder != "" {
		fmt.Fprintln(w, r.Reminder)
	}
	if len(r.Apart) > 0 {
		fmt.Fprintf(w, "not looked at, as each is a program or a package of its own: %s\n", few(r.Apart))
	}
	for _, l := range r.Waits {
		fmt.Fprintf(w, "may wait for ever: %s, because nothing shows that the loop at %s ends\n", l.Function, l.Loop)
	}
	for _, u := range r.Unsaid {
		fmt.Fprintf(w, "unsaid: %s promises nothing about %s\n", u.Function, strings.Join(u.About, " and "))
	}
	for _, o := range r.Outside {
		fmt.Fprintf(w, "outside: %s\n", toolchain.OutsideText(o))
	}
	if n := len(r.Unmade); n > 0 {
		have := "functions of spec.sa cannot run and have"
		if n == 1 {
			have = "function of spec.sa cannot run and has"
		}
		fmt.Fprintf(w, "no impl: %d %s none, and neither code nor anything pub uses them: %s\n", n, have, few(r.Unmade))
	}
	for _, n := range r.NotCode {
		fmt.Fprintf(w, "not code: %s cannot run, and no proof uses it: %s:%d:%d: %s\n", n.Function, n.Why.Pos.File, n.Why.Pos.Line, n.Why.Pos.Col, n.Why.Message)
		ahead(w, n.Why)
	}
	for _, h := range r.Style {
		fmt.Fprintln(w, h)
	}
	for _, n := range r.Idle {
		fmt.Fprintf(w, "unused: %s names %s, which neither the code nor another package needs\n", packages.Manifest, n)
	}
	if !r.OK {
		return errRejected
	}
	return nil
}

// few gives some names, of which the last ones are only counted if there are many.
func few(names []string) string {
	if n := len(names); n > 4 {
		return fmt.Sprintf("%s and %d more", strings.Join(names[:3], ", "), n-3)
	}
	return strings.Join(names, ", ")
}

func showProfile(p *toolchain.Profile, asJSON bool) error {
	if asJSON {
		return encode(p)
	}
	ms := func(d time.Duration) float64 { return float64(d.Microseconds()) / 1000 }
	fmt.Printf("time       %.2f ms at best, %.2f ms in the median of %d runs\n", ms(p.Fastest), ms(p.Median), p.Runs)
	fmt.Printf("processor  %.2f ms\n", ms(p.Processor))
	fmt.Printf("memory     %.1f MB\n", float64(p.Memory)/(1<<20))
	if p.Samples < 100 {
		fmt.Printf("\nonly %d samples: a larger input shows better where the time goes\n", p.Samples)
	}
	fmt.Println("\nfunctions")
	for i, h := range p.Functions {
		if i == 10 || h.Share < 0.005 {
			break
		}
		fmt.Printf("%5.1f%%  %s\n", 100*h.Share, h.Function)
	}
	fmt.Println("\nlines")
	for i, h := range p.Lines {
		if i == 15 || h.Share < 0.005 {
			break
		}
		if h.Pos.Line == 0 {
			fmt.Printf("%5.1f%%  %s\n", 100*h.Share, h.Function)
			continue
		}
		fmt.Printf("%5.1f%%  %s:%d  %s", 100*h.Share, h.Pos.File, h.Pos.Line, h.Text)
		if h.Within != "" && h.WithinShare > h.Share/20 {
			fmt.Printf("  (%.1f%% %s)", 100*h.WithinShare, h.Within)
		}
		fmt.Println()
	}
	if len(p.Copies) > 0 {
		fmt.Println("\ncopies that a change made, as others own the Shared too")
	}
	for i, x := range p.Copies {
		if i == 15 {
			break
		}
		times := "times"
		if x.Times == 1 {
			times = "time"
		}
		fmt.Printf("%d %s, %s  %s:%d  %s\n", x.Times, times, size(x.Bytes), x.Pos.File, x.Pos.Line, x.Text)
	}
	return nil
}

func size(bytes int64) string {
	switch {
	case bytes < 1<<10:
		return fmt.Sprintf("%d bytes", bytes)
	case bytes < 1<<20:
		return fmt.Sprintf("%.1f KB", float64(bytes)/(1<<10))
	}
	return fmt.Sprintf("%.1f MB", float64(bytes)/(1<<20))
}
