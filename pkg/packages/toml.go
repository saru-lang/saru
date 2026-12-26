package packages

import (
	"errors"
	"fmt"
	"regexp"
	"strings"
	"unicode/utf8"
)

// entry is a line KEY = "VALUE" of a file in TOML.
type entry struct {
	table, key, value string
	line              int // from 0
	at                int // where the key begins in its line
	from, to          int // where the value stands in its line, with its quotes
}

// document is a file in the part of TOML that saru.toml takes: tables, and in
// them keys with texts in double quotes.
type document struct {
	lines   []string
	tables  map[string]int // the lines of their heads
	order   []string
	entries []entry
}

func misplaced(line, at int, why string, args ...any) error {
	return fmt.Errorf("%s:%d:%d: %s", Manifest, line+1, at+1, fmt.Sprintf(why, args...))
}

func readTOML(text string) (*document, error) {
	d := &document{lines: strings.Split(text, "\n"), tables: map[string]int{}}
	table := ""
	for i, line := range d.lines {
		s := &scanner{text: strings.TrimSuffix(line, "\r")}
		e, err := s.line()
		if err != nil {
			return nil, misplaced(i, s.at, "%v", err)
		}
		switch {
		case e == nil:
		case e.table != "":
			table = e.table
			if first, there := d.tables[table]; there {
				return nil, misplaced(i, e.at, "[%s] is there already, in line %d", table, first+1)
			}
			d.tables[table] = i
			d.order = append(d.order, table)
		default:
			if table == "" {
				return nil, misplaced(i, e.at, "%s stands in no table, such as [dependencies]", e.key)
			}
			if old := d.find(table, e.key); old != nil {
				return nil, misplaced(i, e.at, "%s is given twice, first in line %d", e.key, old.line+1)
			}
			e.table, e.line = table, i
			d.entries = append(d.entries, *e)
		}
	}
	return d, nil
}

func (d *document) find(table, key string) *entry {
	for i := range d.entries {
		if e := &d.entries[i]; e.table == table && e.key == key {
			return e
		}
	}
	return nil
}

type scanner struct {
	text string
	at   int
}

// line reads the head of a table, whose entry has only that, or a key with its
// value. It gives nil for a line that says nothing.
func (s *scanner) line() (*entry, error) {
	for i, r := range s.text {
		if r == utf8.RuneError && !strings.HasPrefix(s.text[i:], "\uFFFD") || r < ' ' && r != '\t' || r == 0x7f {
			s.at = i
			return nil, errors.New("this is no text in UTF-8, or a control character")
		}
	}
	if s.ends() {
		return nil, nil
	}
	e := &entry{at: s.at}
	var err error
	if s.take("[") {
		if s.sees("[") {
			return nil, errors.New("there are no lists of tables here")
		}
		s.blanks()
		if e.table, err = s.key(); err != nil {
			return nil, err
		}
		if e.table == "" {
			return nil, errors.New("a table has a name")
		}
		if s.blanks(); !s.take("]") {
			return nil, errors.New("] is missing after the name of the table")
		}
	} else {
		if e.key, err = s.key(); err != nil {
			return nil, err
		}
		if s.blanks(); !s.take("=") {
			return nil, errors.New("= is missing after the key")
		}
		s.blanks()
		if !s.sees(`"`) {
			return nil, errors.New(`a value is a text in double quotes, as in "1.2.0"`)
		}
		e.from = s.at
		if e.value, err = s.quoted(); err != nil {
			return nil, err
		}
		e.to = s.at
	}
	if !s.ends() {
		return nil, errors.New("only a comment can follow in this line")
	}
	return e, nil
}

func (s *scanner) sees(what string) bool { return strings.HasPrefix(s.text[s.at:], what) }

func (s *scanner) take(what string) bool {
	if !s.sees(what) {
		return false
	}
	s.at += len(what)
	return true
}

func (s *scanner) blanks() {
	for s.take(" ") || s.take("\t") {
	}
}

// ends tells whether nothing but a comment is left.
func (s *scanner) ends() bool {
	s.blanks()
	return s.at == len(s.text) || s.sees("#")
}

var bare = regexp.MustCompile(`^[A-Za-z0-9_-]+`)

func (s *scanner) key() (string, error) {
	if s.sees(`"`) {
		return s.quoted()
	}
	k := bare.FindString(s.text[s.at:])
	if k == "" {
		return "", errors.New("a key takes letters, digits, _ and -, or stands in double quotes")
	}
	s.at += len(k)
	if s.sees(".") {
		return "", errors.New("a key with a dot stands in double quotes")
	}
	return k, nil
}

func (s *scanner) quoted() (string, error) {
	if s.sees(`"""`) {
		return "", errors.New("a text stands in one line, between single \"")
	}
	n := strings.IndexAny(s.text[s.at+1:], `"\`)
	if n < 0 {
		return "", errors.New(`" is missing at the end of the text`)
	}
	from := s.at + 1
	if s.text[from+n] == '\\' {
		s.at = from + n
		return "", errors.New(`there is no \ in a text here`)
	}
	s.at = from + n + 1
	return s.text[from : from+n], nil
}

// drop gives the text of the file without a key.
func (d *document) drop(table, key string) string {
	at := d.find(table, key).line
	return strings.Join(append(append([]string{}, d.lines[:at]...), d.lines[at+1:]...), "\n")
}

// set gives the text of the file with another value for a key. All else stays,
// with its comments.
func (d *document) set(table, key, value string) string {
	value = `"` + value + `"`
	lines := append([]string{}, d.lines...)
	if e := d.find(table, key); e != nil {
		lines[e.line] = lines[e.line][:e.from] + value + lines[e.line][e.to:]
		return strings.Join(lines, "\n")
	}
	line := key + " = " + value
	last, there := d.tables[table]
	if !there {
		text := strings.TrimRight(strings.Join(lines, "\n"), "\n")
		if text != "" {
			text += "\n\n"
		}
		return text + "[" + table + "]\n" + line + "\n"
	}
	for _, e := range d.entries {
		if e.table == table {
			last = e.line
		}
	}
	rest := append([]string{line}, lines[last+1:]...)
	if len(rest) == 1 {
		rest = append(rest, "") // the file did not end with a line break
	}
	return strings.Join(append(lines[:last+1], rest...), "\n")
}
