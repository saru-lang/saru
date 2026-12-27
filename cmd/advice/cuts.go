package main

import (
	"regexp"
	"slices"
	"strings"
)

// The kinds of what is taken out, in the order of the table.
const (
	invariant = "invariant"
	decreases = "decreases"
	assertion = "assert"
	call      = "call of a lemma"
	require   = "require"
	proof     = "proof"
	impl      = "impl"
)

var kinds = []string{invariant, decreases, assertion, call, require, proof, impl}

// cut is a part of a file that is taken out: the lines from from up to to, which
// count from 0, with pass in their place where nothing else would be left.
type cut struct {
	pkg, file string
	kind      string
	from, to  int
	pass      bool
}

var (
	declares = regexp.MustCompile(`^(?:pub )?(?:opaque )?(proof|lemma|law|impl|fn) `)
	contract = regexp.MustCompile(`^(require|ensure|decreases|invariant)\b`)
	calls    = regexp.MustCompile(`^[A-Za-z_][\w.]*(\[.*\])?\(`)
)

func indent(line string) int { return len(line) - len(strings.TrimLeft(line, " ")) }

// cuts finds all that can be taken out of a file that has no promises.
func cuts(text string) (out []cut) {
	lines := strings.Split(text, "\n")
	end := func(i int) int { // behind what begins at line i, with all that is within it
		depth, last := 0, i
		for j := i; j < len(lines); j++ {
			line := lines[j]
			if j > i && strings.TrimSpace(line) != "" && depth == 0 && indent(line) <= indent(lines[i]) {
				break
			}
			if strings.TrimSpace(line) != "" {
				last = j
			}
			depth += strings.Count(line, "(") + strings.Count(line, "[") - strings.Count(line, ")") - strings.Count(line, "]")
		}
		return last + 1
	}
	var above []int // the lines whose blocks the one at hand is in
	for i := 0; i < len(lines); i++ {
		word := strings.TrimSpace(lines[i])
		if word == "" || strings.HasPrefix(word, "#") {
			continue
		}
		for len(above) > 0 && indent(lines[above[len(above)-1]]) >= indent(lines[i]) {
			above = above[:len(above)-1]
		}
		c := cut{from: i, to: end(i)}
		first, _, _ := strings.Cut(word, " ")
		if m := declares.FindStringSubmatch(lines[i]); m != nil {
			if c.kind = m[1]; c.kind == proof || c.kind == impl && !strings.Contains(word, "impl type") {
				out = append(out, c)
			}
		} else if len(above) > 0 {
			ghost := slices.ContainsFunc(above, func(a int) bool {
				in := strings.TrimSpace(lines[a])
				return in == "proof:" || strings.HasPrefix(in, "assert ") || strings.HasPrefix(in, "lemma ") || strings.HasPrefix(in, "proof ")
			})
			switch {
			case slices.Contains([]string{invariant, decreases, assertion, require}, first):
				c.kind = first
			case ghost && calls.MatchString(word):
				c.kind = call
			}
			typed := strings.HasPrefix(strings.TrimSpace(lines[above[0]]), "type ")
			if c.kind != "" && !typed {
				c.pass = !contract.MatchString(word) && alone(lines, above[len(above)-1], c)
				out = append(out, c)
			}
		}
		if strings.HasSuffix(word, ":") {
			above = append(above, i)
		} else {
			i = c.to - 1 // it only goes on in the next lines
		}
	}
	return out
}

// alone says that the block below head does nothing but what c takes out.
func alone(lines []string, head int, c cut) bool {
	for j := head + 1; j < len(lines); j++ {
		word := strings.TrimSpace(lines[j])
		if word == "" || strings.HasPrefix(word, "#") || c.from <= j && j < c.to {
			continue
		}
		if indent(lines[j]) <= indent(lines[head]) {
			break
		}
		if !contract.MatchString(word) {
			return false
		}
	}
	return true
}

// without gives the text that is left.
func (c cut) without(text string) string {
	lines := strings.Split(text, "\n")
	var put []string
	if c.pass {
		put = []string{strings.Repeat(" ", indent(lines[c.from])) + "pass"}
	}
	return strings.Join(slices.Replace(lines, c.from, c.to, put...), "\n")
}

// what gives the text that was taken out.
func (c cut) what(text string) string {
	return strings.Join(strings.Split(text, "\n")[c.from:c.to], "\n")
}
