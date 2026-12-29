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
            case Err(_):
                out.append("wrong")
            case Ok(e):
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

const searches = `use std::encoding::hex
use std::regex

fn put(mut out: bytes, m: regex.Match):
    for g in m.groups:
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
    for line in s.split("\n"):
        words = line.split(" ")
        if len(words) < 2:
            break
        a = hex.decode(words[0])
        b = hex.decode(words[1])
        if a is None or b is None or len(b.value) > 1000000:
            break
        match regex.compile(a.value):
            case Err(_):
                out.append("wrong")
            case Ok(e):
                search(mut out, e, b.value, words[2:])
        out.push('\n')
    return out

fn search(mut out: bytes, e: regex.Pattern, text: bytes, places: List[view bytes]):
    require len(text) <= 1000000
    out.push('y' if e.matches(text) else 'n')
    for m in e.findAll(text):
        put(mut out, m)
    for place in places:
        match int.parse(place):
            case Ok(from) if 0 <= from <= len(text):
                out.push('|')
                match e.find(text, from):
                    case None:
                        out.push('n')
                    case Some(m):
                        put(mut out, m)
            case _:
                out.append("nowhere")
`

// Expressions that are searched for in different ways: by a fixed text in them, by the first two
// bytes, as a text, by steps alone, by a table that is there, by one that grows, and by steps after
// the table was given up, was refused, or got full. Each is asked for in short and in long texts.
var searched = []string{
	`svc-(0[0-9]|1[0-5]).*ms=[89][0-9]{2}`, `[A-Z][a-z]+ Holmes [0-9]+`, `([a-z]+)=([^ ]+)`, `x*(ab|cd)y`, `(?i)[a-z]+@B`, `é+ab`, `[^b]*ms=`,
	`ab|cd`, `(?i)ab`, `foo|bar|baz`, `(ERROR|WARN) (\w+)`, `ab$`, `(?m)^ab|cd$`,
	`a`, `ab`, `ms=`, `(a)`, `é`, `字b`,
	`1(0)1`, `\d(\d)`, `(a|b)c`, `(^)a`, `^`, `$`, ``, `\b`, `\B`,
	`(\d+)-`, `(\d+)-(\d+)`, `svc=(\S+) ms`, `(a+)(b*)`,
	`[a-z]+`, `\w+`, `[^\n]*`, `.*`, `(?s).+`, `[a-c]+?c`, `\ba[a-z]*\b`, `(?m)^.*ERROR.*$`, `^[a-z]*$`, `a*`, `(?:a*)*`, `(a|ab)(c|bcd)*`,
	`[ab]*a[ab]{6}`, `[ab]*a[ab]{12}`, `[ab]*a[ab]{12}c`, `(a|b)*?a(a|b){9}c`, `[ab]{1,40}a[ab]{3}b`,
	`a.*z|a`, `(a.*z|a)`, `(?:a.*z|a)*d`, `(?:x*)*y|a`, `a[^z]*?z|a`, `(a+)+z`, `(x+x+)+y`, `a(?:[^z]{16})*z|a`, `.*.*=.*`,
	`[aA0][bB1][cC2][dD3][eE4][fF5][gG6][hH7][iI8][jJ9]|k[l-n]o[p-r]s[t-v]w[x-z]|[ -/][:-@]|\x01\x02|\x03\x04|\x05|\x06\x07`,
	`(?:a|b|c|d|e|f|g|h|i|j|k|l|m|n|o|p|q|r|s|t|u|v|w|x|y|z|A|B|C|D|E|F|G|H|I|J|K|L|M|N|O|P|Q|R|S|T|U|V|W|X|Y|Z|0|1|2|3|4|5|6|7|8|9|=|-)+ (a|1)`,
	`(?i)é`, `(?i)k+`, `(?i)straße`, `[é-ü]+`, `\pL+`, `\p{Greek}+|b`, `[^a-z]+é`, `.é`, `\w字|é\b`, `[^\x00-\x{10ffff}]`,
}

// Classes for all of Unicode, and what Go calls the same.
var widened = [][2]string{
	{`(?u)\w+`, `[\pL\pM\p{Nd}\p{Pc}]+`}, {`(?u)\W+`, `[^\pL\pM\p{Nd}\p{Pc}]+`}, {`(?u)\d`, `\p{Nd}`}, {`(?u)\D+a`, `\P{Nd}+a`},
	{`(?u)\s+`, `[\t-\r \x{85}\x{a0}\x{1680}\x{2000}-\x{200a}\x{2028}\x{2029}\x{202f}\x{205f}\x{3000}]+`}, {`(?u:\w)\w`, `[\pL\pM\p{Nd}\p{Pc}][0-9A-Za-z_]`},
	{`(?u)[[:upper:]]+`, `\p{Lu}+`}, {`(?u)[^[:lower:]]+`, `\P{Ll}+`}, {`(?u)[[:^alpha:]]`, `[^\pL\pM]`}, {`(?u)(\w+)\s(\d+)`, `([\pL\pM\p{Nd}\p{Pc}]+)[\t-\r \x{85}\x{a0}\x{1680}\x{2000}-\x{200a}\x{2028}\x{2029}\x{202f}\x{205f}\x{3000}](\p{Nd}+)`},
	{`(?iu)[\d-]é`, `(?i)[\p{Nd}-]é`}, {`(?u)(?-u)\w+`, `[0-9A-Za-z_]+`}, {`(?u)[[:punct:]]`, `\pP`},
}

func TestExpressionsTakeEachWay(t *testing.T) {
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
	r := rand.New(rand.NewSource(9))
	ask := func(e, as, s string, places int) {
		x := regexp.MustCompile(as)
		fmt.Fprintf(&in, "%x %x", e, s)
		want.WriteString(map[bool]string{true: "y", false: "n"}[x.MatchString(s)])
		for _, m := range x.FindAllStringSubmatchIndex(s, -1) {
			put(m)
		}
		// Go cannot search from a place and see what is ahead of it, but it can pass over as many
		// characters first.
		all := []rune(s)
		for range places {
			n := r.Intn(min(len(all), 900) + 1)
			fmt.Fprintf(&in, " %d", len(string(all[:n])))
			want.WriteString("|")
			y := regexp.MustCompile(fmt.Sprintf(`\A(?s:.{%d}.*?)(%s)`, n, as))
			if m := y.FindStringSubmatchIndex(s); m == nil {
				want.WriteString("n")
			} else {
				put(m[2:])
			}
		}
		in.WriteString("\n")
		want.WriteString("\n")
	}
	pick := func(n int, from ...string) string {
		var s strings.Builder
		for s.Len() < n {
			s.WriteString(from[r.Intn(len(from))])
		}
		return s.String()
	}
	few := []string{"a", "b"}
	some := []string{"a", "b", "c", "d", "x", "y", "z", " ", "\n", "=", "1", "-", "ab", "abc", "0"}
	many := append([]string{"svc-07 ", "svc=q ms=812", "ms=", "Holmes ", "Mr Holmes 12", "ERROR", "WARN down", "foo", "bar", "k=v", "A", "B@b", "é", "É", "ſ", "K", "字", "ß", "Σ", "_", "٣", "ǅ", "\u0301", "\u3000", "‿", "!", "\x01\x02", "!:"}, some...)
	for _, e := range searched {
		for n := range 12 {
			ask(e, e, pick(n*n, many...), 3)
			ask(e, e, pick(n*n, some...), 3)
			ask(e, e, pick(6*n, few...), 3)
		}
		for _, from := range [][]string{{"a"}, {"x"}} {
			ask(e, e, pick(2000, from...), 1)
		}
		// Go takes long where each search looks at all of the text.
		if e == `a.*z|a` || !strings.Contains(e, "z") {
			for _, from := range [][]string{few, some, many} {
				ask(e, e, pick(17000, from...), 1)
			}
		}
	}
	for _, e := range widened {
		for n := range 20 {
			ask(e[0], e[1], pick(n*n, many...), 2)
		}
		ask(e[0], e[1], pick(17000, many...), 1)
	}
	// Go has no edges of words in all of Unicode.
	wide := regexp.MustCompile(widened[0][1])
	for n := range 60 {
		s := pick(n*n, many...)
		fmt.Fprintf(&in, "%x %x\n", `(?u)\b`, s)
		edges := wide.FindAllStringIndex(s, -1)
		want.WriteString(map[bool]string{true: "y", false: "n"}[edges != nil])
		for _, m := range edges {
			fmt.Fprintf(&want, "%d,%d ;%d,%d ;", m[0], m[0], m[1], m[1])
		}
		want.WriteString("\n")
	}
	alike(t, searches, []byte(in.String()), []byte(strings.TrimSuffix(want.String(), "\n")))
}
