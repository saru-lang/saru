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

  check   [--json] [--only FUNCTION] [--quick] DIR
          prove that the package in DIR does what its spec.sa says
  doc     [--json] DIR [MODULE]
          list what other modules can use of the package in DIR, or of a module
          that a use line of it names, such as std.strings
  fmt     [--check] DIR
          give the files of the package one layout and one order; with --check,
          list what is out of place and change nothing
  run     [--check-memory] [--without PASSES] DIR [ARGUMENTS]
          prove the program in DIR, then run it
  build   [--json] [--check-memory] [--target SYSTEM] [--without PASSES]
          [-o FILE] DIR
          prove the program in DIR, then write an executable
  perf    [--json] DIR [ARGUMENTS]
          prove the program in DIR, then measure it and show its slowest lines
  add     [--as NAME] DIR PACKAGE[@VERSION]
          let the package in DIR use another one, such as github.com/owner/name
          or ../name, or give it a newer version
  version say which saru this is

A directory with a file main.sa is a program, which begins at its fn main. For
any other, run, build and perf take the name of a function of its spec.sa after
DIR.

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
	if name != "run" && name != "add" && name != "fmt" {
		flags.BoolVar(asJSON, "json", false, "print the result as JSON")
	}
	switch name {
	case "check":
		only := flags.String("only", "", "prove the claims of one function and nothing else")
		quick := flags.Bool("quick", false, "give up early on claims that are hard to prove")
		rest, err := parse(1, 1)
		if err != nil {
			return err
		}
		r, err := toolchain.CheckWith(rest[0], toolchain.Options{Only: *only, Quick: *quick})
		return show(os.Stdout, r, err, *asJSON)
	case "doc":
		rest, err := parse(1, 2)
		if err != nil {
			return err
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
		rest, err := parse(2, 2)
		if err != nil {
			return err
		}
		a, err := packages.Add(rest[0], rest[1], *as)
		if err != nil {
			return err
		}
		fmt.Println(a.Need)
		switch {
		case a.Old == "" || a.Old == a.Version:
		case a.SameSpecs:
			fmt.Printf("its specs are those of %s\n", a.Old)
		default:
			fmt.Printf("its specs differ from those of %s\n", a.Old)
		}
		return nil
	}
	return fmt.Errorf("there is no command %s\n%s", name, usage)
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
			fmt.Fprintln(w, d)
			if d.Goal != "" {
				fmt.Fprintln(w, "  goal:", d.Goal)
			}
			if d.Counterexample != "" {
				fmt.Fprintln(w, "  counterexample:", d.Counterexample)
			}
		}
		fmt.Fprintf(w, "%d proved, %d reused, %d failed\n", r.Proved, r.Reused, len(r.Diagnostics))
		if r.Untried > 0 {
			fmt.Fprintf(w, "%d more claims wait until these are fixed\n", r.Untried)
		}
		for _, p := range r.Written {
			name := p.Package
			if name == "" {
				name = "this package"
			}
			fmt.Fprintf(w, "%s was written for Saru %s, and this is Saru %s\n", name, p.Saru, version())
		}
		if r.Reminder != "" {
			fmt.Fprintln(w, r.Reminder)
		}
		for _, l := range r.Waits {
			fmt.Fprintf(w, "may wait for ever: %s, because nothing shows that the loop at %s ends\n", l.Function, l.Loop)
		}
		for _, u := range r.Unsaid {
			fmt.Fprintf(w, "unsaid: %s promises nothing about %s\n", u.Function, strings.Join(u.About, " and "))
		}
		for _, t := range r.Slowest {
			if t.Took > time.Second {
				fmt.Fprintf(w, "slow: %.1fs %s: %s\n", t.Took.Seconds(), t.Pos, t.What)
			}
		}
	}
	if !r.OK {
		return errRejected
	}
	return nil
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
	return nil
}
