package main

import (
	"fmt"
	"io"
	"strings"

	"github.com/saru-lang/saru/pkg/toolchain"
)

// showTest prints what came of one test.
func showTest(w io.Writer, t *toolchain.Outcome) {
	if t.Outcome == toolchain.Skipped {
		fmt.Fprintf(w, "%-7s  %s: it lacks %s\n", t.Outcome, t.Name, t.Lacks)
		return
	}
	fmt.Fprintf(w, "%-7s  %s  %.2f s\n", t.Outcome, t.Name, t.Took.Seconds())
	for _, f := range t.Failures {
		fmt.Fprintln(w, "  "+strings.ReplaceAll(f.String(), "\n", "\n  "))
	}
	for _, text := range t.Programs {
		fmt.Fprint(w, wrote("a program that still ran wrote", text))
	}
	if t.Wrote != "" {
		fmt.Fprint(w, wrote("the test itself wrote", t.Wrote))
	}
}

// wrote shows the last lines of a text below what it is.
func wrote(what, text string) string {
	return "  " + strings.ReplaceAll(toolchain.Failure{Why: what, Output: text}.String(), "\n", "\n  ") + "\n"
}

// showTests prints what came of all, of which each was shown before if that is no JSON.
func showTests(w io.Writer, r *toolchain.Tested, asJSON, strict bool) error {
	switch {
	case asJSON:
		if err := encode(r); err != nil {
			return err
		}
	case r.Refused != nil:
		return show(w, r.Refused, nil, false)
	default:
		fmt.Fprintf(w, "%d passed, %d failed, %d skipped\n", r.Passed, r.Failed, r.Skipped)
		if r.Program != "" {
			fmt.Fprintf(w, "%s was tested as it is, so nothing says whether it uses its memory rightly\n", r.Program)
		}
	}
	if !r.OK || strict && r.Skipped > 0 {
		return errRejected
	}
	return nil
}
