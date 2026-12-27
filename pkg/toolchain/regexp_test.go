package toolchain

import (
	"encoding/hex"
	"fmt"
	"math/rand"
	"regexp"
	"regexp/syntax"
	"slices"
	"strconv"
	"strings"
	"testing"
	"unicode"
	"unicode/utf8"
)

const patterns = `use std::encoding::hex
use std::regex

fn put(mut out: bytes, m: regex.Match):
    for i in range(len(m.groups)):
        g = m.groups[i]
        match g:
            case None:
                out.append("- ")
            case Some(span):
                out.append(span.start.decimal())
                out.push(',')
                out.append(span.end.decimal())
                out.push(' ')
    out.push(';')

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    lines = s.split("\n")
    for i in range(len(lines)):
        words = lines[i].split(" ")
        if len(words) != 3:
            break
        a = hex.decode(words[0])
        b = hex.decode(words[1])
        c = hex.decode(words[2])
        if a is None or b is None or c is None or len(b.value) > 1000000:
            break
        made = regex.compile(a.value)
        match made:
            case None:
                out.append("wrong")
            case Some(e):
                if e.matches(b.value):
                    out.push('y')
                found = e.find(b.value)
                match found:
                    case None:
                        out.push('n')
                    case Some(m):
                        put(mut out, m)
                all_ = e.findAll(b.value)
                for k in range(len(all_)):
                    put(mut out, all_[k])
                text = string.from(b.value.clone())
                new = string.from(c.value.clone())
                if text is Some and new is Some and text.value.countBytes() <= 1000000:
                    out.append(hex.encode(e.replace(text.value, new.value)))
                    for part in e.split(text.value):
                        out.push('|')
                        out.append(hex.encode(part))
        out.push('\n')
    return out
`

// expression makes a random expression. That a part which is repeated can take
// nothing is where Go goes its own way, so empty says whether this one can.
type expression struct {
	text  string
	empty bool
}

func someExpression(r *rand.Rand, deep int) expression {
	if deep == 0 || r.Intn(10) < 4 {
		s := []string{"a", "b", "c", ".", "é", "[a-c]", "[^b]", `\w`, `\W`, `\d`, "[[:upper:]x]", `\x41`, "(?i:aB)", "(?i:É)", "(?i:[k-s])", `\s`, "^", "$", `\b`, `\B`, "(?m:^)", "(?m:$)", `\A`, `\z`, "(?s:.)", `\Qa.b\E`, "\\pL", `\P{Greek}`, `\p{^Lu}`, `(?i)\p{Lu}`, `(?i)\W`, `(?i)[[:^upper:]]`, `[^\pL\d]`, `[\p{Lt}-]`, `\p{Any}`, `\Q\E`}[r.Intn(36)]
		return expression{s, s == `\Q\E` || strings.ContainsAny(s, "^$") && !strings.Contains(s, "[") || s == `\b` || s == `\B` || s == `\A` || s == `\z`}
	}
	switch r.Intn(3) {
	case 0:
		e := expression{[]string{"(", "(?:", "(?P<n>"}[r.Intn(3)], false}
		if strings.Contains(e.text, "<") && r.Intn(2) == 0 {
			e.text = "(?<m>"
		}
		for i := range 1 + r.Intn(3) {
			w := someWay(r, deep-1)
			if i > 0 {
				e.text += "|"
			}
			e.text, e.empty = e.text+w.text, e.empty || w.empty
		}
		e.text += ")"
		return e
	case 1:
		return someWay(r, deep-1)
	}
	e := someExpression(r, 0)
	if r.Intn(2) == 0 {
		e = someWay(r, deep-1)
		e.text = "(" + e.text + ")"
	}
	if e.empty {
		return e
	}
	how := []string{"*", "+", "?", "{2}", "{1,3}", "{2,}", "{0,2}", "{0}"}[r.Intn(8)]
	return expression{e.text + how + []string{"", "?"}[r.Intn(2)], how == "*" || how == "?" || strings.HasPrefix(how, "{0")}
}

func someWay(r *rand.Rand, deep int) expression {
	out := expression{"", true}
	for range r.Intn(4) {
		e := someExpression(r, deep)
		out = expression{out.text + e.text, out.empty && e.empty}
	}
	return out
}

func TestExpressionsAreThoseOfGo(t *testing.T) {
	t.Parallel()
	var in, want strings.Builder
	put := func(m []int) {
		for i := 0; i < len(m); i += 2 {
			if m[i] < 0 {
				fmt.Fprint(&want, "- ")
			} else {
				fmt.Fprintf(&want, "%d,%d ", m[i], m[i+1])
			}
		}
		fmt.Fprint(&want, ";")
	}
	ask := func(e, s, new string) {
		fmt.Fprintf(&in, "%x %x %x\n", e, s, new)
		x, err := regexp.Compile(e)
		if err != nil {
			fmt.Fprintln(&want, "wrong")
			return
		}
		if x.MatchString(s) {
			want.WriteString("y")
		}
		if m := x.FindStringSubmatchIndex(s); m == nil {
			want.WriteString("n")
		} else {
			put(m)
		}
		for _, m := range x.FindAllStringSubmatchIndex(s, -1) {
			put(m)
		}
		if utf8.ValidString(s) {
			want.WriteString(hex.EncodeToString([]byte(x.ReplaceAllString(s, new))))
			for _, p := range x.Split(s, -1) {
				want.WriteString("|" + hex.EncodeToString([]byte(p)))
			}
		}
		want.WriteString("\n")
	}
	r := rand.New(rand.NewSource(8))
	pick := func(n int, from ...string) (s string) {
		for range r.Intn(n) {
			s += from[r.Intn(len(from))]
		}
		return s
	}
	for range 20000 {
		ask(someWay(r, 3).text,
			pick(9, "a", "b", "c", "ab", "A", "B", "é", "É", "\n", " ", "1", "_", "a.b", "\xff", "ſ", "K", "Σ", "ς", "ǅ", "字", "-"),
			pick(4, " é漢", "$1", "${n}", "$m", "$", "$$", "x", "${1}a", "$1a", "${", "$0"))
	}
	// Texts that may be no expression at all.
	for range 20000 {
		ask(pick(9, "a", "b", "-", "[", "]", "^", "$", "(", ")", "(?", "(?i)", "(?-s:", "(?:", "(?P<x>", "|", "*", "+", "?", "{", "}", "{2,1}", "{1,2}", "{,3}", "{01}", ",", "2", `\`, `\d`, `\pN`, `\p`, `\p{Lu}`, `\p{lu`, `\P{No Such}`, "[:alpha:]", "[[:digit:]]", `\Q`, `\E`, `\x{61}`, `\x6`, `\07`, `\8`, "é", "\xff", ".", `\z`, `\C`),
			pick(5, "a", "b", "-", "2", "]", "^"), "<$0>")
	}
	alike(t, patterns, []byte(in.String()), []byte(strings.TrimSuffix(want.String(), "\n")))
}

// Ahead of what each name stands for, it gives -1.
const names = `use std::internal::unicode

impl results() -> List[int]:
    mut out: List[int] = []
    names: List[bytes] = [%s]
    for i in range(len(names)):
        out.push(-1)
        out.append(unicode.spansOf(names[i]))
    return out
`

// Names of scripts and categories stand for the same characters as in Go.
func TestNamesAreThoseOfGo(t *testing.T) {
	t.Parallel()
	all := []string{"Any", "ASCII", "Assigned", "assigned", "uppercase letter", "GREEK", "old-italic", "", "Greek_", "Nothing", "Gre", "Lu,"}
	for _, m := range []map[string]*unicode.RangeTable{unicode.Categories, unicode.Scripts} {
		for n := range m {
			all = append(all, n)
		}
	}
	for n := range unicode.CategoryAliases {
		all = append(all, n)
	}
	slices.Sort(all)
	var want, listed []string
	for _, n := range all {
		listed, want = append(listed, strconv.Quote(n)), append(want, "-1")
		if re, err := syntax.Parse(`[\p{`+n+`}]`, syntax.Perl); err == nil {
			runes := re.Rune
			switch re.Op {
			case syntax.OpAnyChar:
				runes = []rune{0, unicode.MaxRune}
			case syntax.OpLiteral:
				runes = []rune{re.Rune[0], re.Rune[0]}
			}
			for _, c := range runes {
				want = append(want, strconv.Itoa(int(c)))
			}
		}
	}
	if got := numbered(t, fmt.Sprintf(names, strings.Join(listed, ", "))); !slices.Equal(got, want) {
		t.Errorf("got %d numbers, and Go has %d", len(got), len(want))
	}
}
