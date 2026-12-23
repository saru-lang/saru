package main

import (
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"os"
	"runtime/debug"
	"time"

	"github.com/saltbo/attest/pkg/toolchain"
)

const usage = `usage:
  attest check [--json] [--only FUNCTION] DIR
  attest build [--json] [--check-memory] [--target SYSTEM] [-o FILE] DIR FUNCTION
  attest approve DIR
`

var errRejected = errors.New("rejected")

func main() {
	// The prover makes much garbage and lives for a short time.
	debug.SetGCPercent(400)
	if err := run(os.Args[1:]); err != nil {
		if err != errRejected {
			fmt.Fprintln(os.Stderr, "attest:", err)
			os.Exit(2)
		}
		os.Exit(1)
	}
}

func run(args []string) error {
	if len(args) == 0 {
		return errors.New("no command\n" + usage)
	}
	flags := flag.NewFlagSet(args[0], flag.ContinueOnError)
	asJSON := flags.Bool("json", false, "print the result as JSON")
	out := flags.String("o", "", "the executable to write")
	memory := flags.Bool("check-memory", false, "make the program fail on a leak and spoil freed memory")
	target := flags.String("target", toolchain.Host(), "the system to build for: "+toolchain.MacOS+" or "+toolchain.Linux)
	only := flags.String("only", "", "prove the claims of one function and nothing else")
	if err := flags.Parse(args[1:]); err != nil {
		return err
	}
	rest := flags.Args()
	switch {
	case args[0] == "check" && len(rest) == 1:
		r, err := toolchain.CheckOnly(rest[0], *only)
		return show(r, err, *asJSON)
	case args[0] == "build" && len(rest) == 2:
		if *out == "" {
			*out = rest[1]
		}
		r, err := toolchain.Build(rest[0], rest[1], *out, *memory, *target)
		return show(r, err, *asJSON)
	case args[0] == "approve" && len(rest) == 1:
		return toolchain.Approve(rest[0])
	}
	return errors.New("unknown command\n" + usage)
}

func show(r *toolchain.Result, err error, asJSON bool) error {
	if err != nil {
		return err
	}
	if asJSON {
		e := json.NewEncoder(os.Stdout)
		e.SetEscapeHTML(false)
		e.SetIndent("", "  ")
		if err := e.Encode(r); err != nil {
			return err
		}
	} else {
		for _, d := range r.Diagnostics {
			fmt.Println(d)
			if d.Goal != "" {
				fmt.Println("  goal:", d.Goal)
			}
			if d.Counterexample != "" {
				fmt.Println("  counterexample:", d.Counterexample)
			}
		}
		fmt.Printf("%d proved, %d reused, %d failed\n", r.Proved, r.Reused, len(r.Diagnostics))
		if r.Untried > 0 {
			fmt.Printf("%d claims wait until the counterexample is fixed\n", r.Untried)
		}
		for _, t := range r.Slowest {
			if t.Took > time.Second {
				fmt.Printf("slow: %.1fs %s: %s\n", t.Took.Seconds(), t.Pos, t.What)
			}
		}
		if !r.Approved {
			fmt.Println("the specs are not approved")
		}
	}
	if !r.OK {
		return errRejected
	}
	return nil
}
