package toolchain

import (
	"fmt"
	"strconv"
	"strings"
	"unicode/utf8"
)

// How much of a difference is shown: so many lines ahead of it, of each side from there on,
// and so many letters of a line.
const (
	linesAhead  = 2
	linesShown  = 10
	lineLetters = 100
)

// String shows a failure to whoever reads it in a terminal. All of it is in the JSON form.
func (f Failure) String() string {
	var b strings.Builder
	at := f.Place
	if at != "" {
		at += ": "
	}
	if f.Of != "" {
		at += f.Of + ": "
	}
	if f.Wanted == "" && f.Came == "" {
		b.WriteString(at + f.Why)
		lastOf(&b, "it wrote", f.Output)
		lastOf(&b, "and as errors", f.Errors)
		return b.String()
	}
	wanted, one := unlastOf(f.Wanted)
	came, other := unlastOf(f.Came)
	if one && other && (strings.Contains(strings.TrimSuffix(wanted, "\n"), "\n") || strings.Contains(strings.TrimSuffix(came, "\n"), "\n")) {
		n, lines := differing(wanted, came)
		fmt.Fprintf(&b, "%sline %d differs, with - for what was wanted and + for what came\n%s", at, n, lines)
	} else {
		first, second := around(f.Wanted, f.Came)
		fmt.Fprintf(&b, "%swanted %s, and came %s", at, first, second)
	}
	if f.Why != "" {
		b.WriteString("\n" + f.Why)
	}
	return b.String()
}

// unquoted gives the text that stands in quotes, and false for what is no text.
func unlastOf(s string) (string, bool) {
	if !strings.HasPrefix(s, `"`) {
		return s, false
	}
	out, err := strconv.Unquote(s)
	return out, err == nil
}

// lastOf adds the last lines of what a program wrote.
func lastOf(b *strings.Builder, what, text string) {
	if text == "" {
		return
	}
	fmt.Fprintf(b, "\n%s:", what)
	lines := strings.Split(strings.TrimSuffix(text, "\n"), "\n")
	if n := len(lines) - linesShown; n > 0 {
		fmt.Fprintf(b, "\n    (%d lines before)", n)
		lines = lines[n:]
	}
	for _, l := range lines {
		b.WriteString("\n    " + readable(l, 0))
	}
}

// differing shows two texts from shortly ahead of the first line that differs, which has the
// number n.
func differing(wanted, came string) (n int, shows string) {
	a, b := strings.SplitAfter(wanted, "\n"), strings.SplitAfter(came, "\n")
	for n < len(a) && n < len(b) && a[n] == b[n] {
		n++
	}
	same := 0 // at the end
	for same < min(len(a), len(b))-n && a[len(a)-1-same] == b[len(b)-1-same] {
		same++
	}
	var out strings.Builder
	for _, l := range a[max(0, n-linesAhead):n] {
		out.WriteString("      " + readable(strings.TrimSuffix(l, "\n"), 0) + "\n")
	}
	from := 0
	if n < len(a) && n < len(b) {
		from = firstApart(a[n], b[n])
	}
	side := func(mark string, lines []string) {
		for i, l := range lines {
			if i == linesShown {
				fmt.Fprintf(&out, "    %s (%d more lines)\n", mark, len(lines)-i)
				break
			}
			text, ended := strings.CutSuffix(l, "\n")
			if text == "" && !ended {
				continue // behind the last line
			}
			at := 0
			if i == 0 {
				at = from
			}
			out.WriteString("    " + mark + " " + readable(text, at))
			if !ended {
				out.WriteString("  (without an end of the line)")
			}
			out.WriteString("\n")
		}
	}
	side("-", a[n:len(a)-same])
	side("+", b[n:len(b)-same])
	return n + 1, strings.TrimSuffix(out.String(), "\n")
}

// firstApart gives the place of the first byte that differs.
func firstApart(a, b string) (i int) {
	for i < len(a) && i < len(b) && a[i] == b[i] {
		i++
	}
	return i
}

// around cuts two long lines to what is around the first difference.
func around(a, b string) (string, string) {
	at := firstApart(a, b)
	return cutAt(a, at), cutAt(b, at)
}

// readable gives a line as a terminal can have it: one that is no text stands in quotes.
func readable(line string, at int) string {
	if !utf8.ValidString(line) || strings.ContainsFunc(line, func(r rune) bool { return r < ' ' && r != '\t' || r == 0x7f }) {
		line = strconv.Quote(line)
	}
	return cutAt(line, at)
}

// cutAt leaves at most lineLetters of a line, with the place at among them.
func cutAt(line string, at int) string {
	if utf8.RuneCountInString(line) <= lineLetters {
		return line
	}
	at = utf8.RuneCountInString(line[:min(at, len(line))])
	letters := []rune(line)
	from := max(0, min(at-lineLetters/3, len(letters)-lineLetters))
	out := string(letters[from:min(len(letters), from+lineLetters)])
	if from > 0 {
		out = "…" + out
	}
	if from+lineLetters < len(letters) {
		out += "…"
	}
	return out
}
