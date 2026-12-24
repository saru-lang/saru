package main

import (
	"bytes"

	shared "github.com/saru-lang/saru/bench/programs/shared/go"
)

// Checks and copies in one pass, so it builds no tree.
type reader struct {
	s   []byte
	at  int
	out []byte
}

func (r *reader) peek() byte {
	if r.at < len(r.s) {
		return r.s[r.at]
	}
	return 0
}

func (r *reader) spaces() {
	for r.at < len(r.s) && (r.s[r.at] == ' ' || r.s[r.at] == '\n' || r.s[r.at] == '\t' || r.s[r.at] == '\r') {
		r.at++
	}
}

func (r *reader) take() {
	r.out = append(r.out, r.s[r.at])
	r.at++
}

func (r *reader) word(w string) bool {
	if !bytes.HasPrefix(r.s[r.at:], []byte(w)) {
		return false
	}
	r.out = append(r.out, w...)
	r.at += len(w)
	return true
}

func (r *reader) digits() bool {
	from := r.at
	for r.at < len(r.s) && r.s[r.at] >= '0' && r.s[r.at] <= '9' {
		r.at++
	}
	return r.at > from
}

func isHex(c byte) bool {
	return c >= '0' && c <= '9' || c|32 >= 'a' && c|32 <= 'f'
}

func (r *reader) string() bool {
	if r.peek() != '"' {
		return false
	}
	from := r.at
	for r.at++; r.peek() != '"'; r.at++ {
		if r.peek() < ' ' {
			return false
		}
		if r.peek() != '\\' {
			continue
		}
		r.at++
		switch r.peek() {
		case '"', '\\', '/', 'b', 'f', 'n', 'r', 't':
		case 'u':
			for range 4 {
				r.at++
				if !isHex(r.peek()) {
					return false
				}
			}
		default:
			return false
		}
	}
	r.at++
	r.out = append(r.out, r.s[from:r.at]...)
	return true
}

func (r *reader) number() bool {
	from := r.at
	if r.peek() == '-' {
		r.at++
	}
	if r.peek() == '0' {
		r.at++
	} else if !r.digits() {
		return false
	}
	if r.peek() == '.' {
		r.at++
		if !r.digits() {
			return false
		}
	}
	if r.peek()|32 == 'e' {
		r.at++
		if r.peek() == '+' || r.peek() == '-' {
			r.at++
		}
		if !r.digits() {
			return false
		}
	}
	r.out = append(r.out, r.s[from:r.at]...)
	return true
}

func (r *reader) value(depth int) bool {
	r.spaces()
	c := r.peek()
	switch c {
	case 'n':
		return r.word("null")
	case 't':
		return r.word("true")
	case 'f':
		return r.word("false")
	case '"':
		return r.string()
	case '[', '{':
	default:
		return r.number()
	}
	if depth == 0 {
		return false
	}
	end := c + 2
	r.take()
	r.spaces()
	if r.peek() == end {
		r.take()
		return true
	}
	for {
		if c == '{' {
			r.spaces()
			if !r.string() {
				return false
			}
			r.spaces()
			if r.peek() != ':' {
				return false
			}
			r.take()
		}
		if !r.value(depth - 1) {
			return false
		}
		r.spaces()
		d := r.peek()
		if d != ',' && d != end {
			return false
		}
		r.take()
		if d == end {
			return true
		}
	}
}

func main() {
	s := shared.Input()
	r := reader{s: s, out: make([]byte, 0, len(s)+16)}
	ok := r.value(1000)
	r.spaces()
	if !ok || r.at != len(s) {
		r.out = append(r.out[:0], "not JSON"...)
	}
	shared.Output(append(r.out, '\n'))
}
