package advice

import (
	"regexp"
	"slices"
	"strings"
)

// bare takes off brackets around the whole of an expression.
func bare(e string) string {
	e = strings.TrimSpace(e)
	for strings.HasPrefix(e, "(") && strings.HasSuffix(e, ")") {
		depth := 0
		for i := range e {
			if depth += deepens(e[i : i+1]); depth == 0 && i < len(e)-1 {
				return e
			}
		}
		e = strings.TrimSpace(e[1 : len(e)-1])
	}
	return e
}

var (
	callee    = regexp.MustCompile(`([A-Za-z_][\w.]*)\(`)
	operators = []string{" implies ", " or ", " and ", " == ", " != ", " <= ", " >= ", " < ", " > ", " + ", " - ", " * ", " // ", " % ", ":"}
)

// call is a part of an expression that calls something.
type call struct {
	name string
	args []string
}

// parts gives the calls in a text, each before those within it.
func parts(text string) (out []call) {
	for _, at := range callee.FindAllStringSubmatchIndex(text, -1) {
		depth := 1
		for i := at[1]; i < len(text); i++ {
			if depth += deepens(text[i : i+1]); depth == 0 {
				out = append(out, call{text[at[2]:at[3]], split(strings.Join(strings.Fields(text[at[1]:i]), " "), ",")})
				break
			}
		}
	}
	return out
}

// alike says that two names mean the same function, one of which may name the module too.
func alike(a, b string) bool {
	return a == b || strings.HasSuffix(a, "."+b) || strings.HasSuffix(b, "."+a)
}

// matches finds what the parameters in a pattern stand for if it says the same as a text.
func matches(pattern, text string, params []param, at map[string]string) bool {
	pattern, text = bare(pattern), bare(text)
	if slices.ContainsFunc(params, func(p param) bool { return p.name == pattern }) {
		if at[pattern] == "" {
			at[pattern] = text
		}
		return at[pattern] == text
	}
	if pattern == text {
		return true
	}
	for _, op := range operators {
		a, b := split(pattern, op), split(text, op)
		if len(a) == 1 && len(b) == 1 {
			continue
		}
		if len(a) == 1 || len(a) > len(b) {
			return false
		}
		if n := len(a); len(b) > n { // the first one takes what is left, as a sum does
			b = append([]string{strings.Join(b[:len(b)-n+1], op)}, b[len(b)-n+1:]...)
		}
		for i := range a {
			if !matches(a[i], b[i], params, at) {
				return false
			}
		}
		return true
	}
	if strings.HasSuffix(pattern, "]") && strings.HasSuffix(text, "]") {
		i, j := opening(pattern), opening(text)
		return i > 0 && j > 0 && matches(pattern[:i], text[:j], params, at) && matches(pattern[i+1:len(pattern)-1], text[j+1:len(text)-1], params, at)
	}
	a, b := parts(pattern), parts(text)
	if len(a) == 0 || len(b) == 0 || !strings.HasSuffix(pattern, ")") || !strings.HasSuffix(text, ")") || !alike(a[0].name, b[0].name) || len(a[0].args) != len(b[0].args) {
		return false
	}
	for i := range a[0].args {
		if !matches(a[0].args[i], b[0].args[i], params, at) {
			return false
		}
	}
	return true
}

// opening gives the bracket that the last one of an expression closes, or -1.
func opening(e string) int {
	depth := 0
	for i := len(e) - 1; i >= 0; i-- {
		if depth += deepens(e[i : i+1]); depth == 0 {
			return i
		}
	}
	return -1
}
