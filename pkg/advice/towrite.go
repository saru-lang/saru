package advice

import (
	"path"
	"regexp"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// Part is something that a spec still needs: how a type is stored, or an impl or a proof.
type Part struct {
	Name string
	At   core.Pos
	Type bool
	// Opens says that other modules see the values of the type.
	Opens bool
	// Marks has the words ahead of the parameters, and Shows says that the result is a view.
	Marks []string
	Shows bool
	// Head is how the proof of a law of an interface begins, for the type that stands at At.
	Head string
}

var (
	promises = regexp.MustCompile(`^\s*(require|ensure|decreases|invariant)\b`)
	aliased  = regexp.MustCompile(`^\s*(?:pub )?(?:opaque )?type (\w+(?:\[[^\]]*\])?) = (.*?)(?: implements .*)?:?$`)
)

// function is one of a spec that says what it gives, as the text has it.
type function struct {
	name      string
	line      int
	pub       bool
	head      string
	says, has string // its clauses, and its body
}

// functions finds those of a spec, with what they promise and what they say that they give.
func (s *source) functions() (out []function) {
	var find func(from, to int, of string)
	find = func(from, to int, of string) {
		for i := from; i < to; {
			if blank(s.lines[i]) {
				i++
				continue
			}
			p := s.piece(i)
			m := marks.FindStringSubmatch(p.head)
			switch {
			case m != nil && m[3] == "type" && p.body < p.to:
				of := aType.FindStringSubmatch(p.head)
				find(p.body, p.to, of[1]+".")
			case m != nil && m[3] == "fn":
				f := function{name: of + word.FindString(p.head[len(m[0]):]), line: p.from, pub: m[1] != "", head: p.head}
				clause, indent := false, 0
				for _, l := range s.lines[p.body:p.to] {
					in := len(l) - len(strings.TrimLeft(l, " "))
					if clause = promises.MatchString(l) || clause && in > indent; clause {
						if promises.MatchString(l) {
							indent = in
						}
						f.says += l + "\n"
					} else {
						f.has += l + "\n"
					}
				}
				out = append(out, f)
			}
			i = max(p.to, i+1)
		}
	}
	find(0, len(s.lines), "")
	return out
}

var aType = regexp.MustCompile(`^\s*(?:pub )?(?:opaque )?type (\w+)`)

// Wanted names the functions of a spec that code calls once it is written: those that are there
// for other modules, the methods of types, those of asked, and all that these speak of where they
// say what they give. A function that only promises speak of never runs, so it is none of them, and
// neither is what one speaks of that has an impl already, as that has other ways.
func Wanted(files map[string]string, spec string, has, asked map[string]bool) map[string]bool {
	fs := (&source{spec, strings.Split(files[spec], "\n")}).functions()
	short := func(f function) string { return f.name[strings.LastIndexByte(f.name, '.')+1:] }
	said, used := map[string]bool{}, map[string]bool{}
	for _, f := range fs {
		for _, w := range word.FindAllString(f.says, -1) {
			said[w] = true
		}
		for _, g := range fs {
			used[short(g)] = used[short(g)] || short(g) != short(f) && f.speaksOf(short(g))
		}
	}
	// from gives a function and all that it speaks of, and what that speaks of, where goes says so.
	from := func(into map[string]bool, f function, goes func(f function) bool) {
		var visit func(f function)
		visit = func(f function) {
			if into[f.name] {
				return
			}
			if into[f.name] = true; goes(f) {
				for _, g := range fs {
					if f.speaksOf(short(g)) {
						visit(g)
					}
				}
			}
		}
		visit(f)
	}
	code, proofs := map[string]bool{}, map[string]bool{}
	for name, text := range files {
		if path.Dir(name) == path.Dir(spec) && name != spec {
			sortCalls(text, code, proofs)
		}
	}
	// Once there are proofs, those that only they speak of are there for them.
	forProofs := func(f function) bool { return f.has != "" && proofs[short(f)] && !code[short(f)] }
	wanted, replaced := map[string]bool{}, map[string]bool{}
	unwritten := func(f function) bool { return !has[f.name] }
	for _, f := range fs {
		if f.pub || strings.Contains(f.name, ".") || asked[f.name] || !said[short(f)] && !used[short(f)] && !forProofs(f) {
			from(wanted, f, unwritten)
		}
		if has[f.name] {
			from(replaced, f, func(function) bool { return true })
		}
	}
	for _, f := range fs {
		if !said[short(f)] && !replaced[f.name] && !forProofs(f) { // these call each other, and nothing else does
			from(wanted, f, unwritten)
		}
	}
	return wanted
}

// ofProofs begins what only proofs have, up to where the lines stand no further to the right.
var ofProofs = regexp.MustCompile(`^\s*(?:pub )?(?:lemma|law|proof|assert|invariant|ensure|require|decreases)\b`)

var calling = regexp.MustCompile(`([A-Za-z_]\w*)[(\[]`)

// calledIn gives what lines call. The words of a text and the names of variables are none of it.
func calledIn(lines string) (out []string) {
	for _, m := range calling.FindAllStringSubmatch(lines, -1) {
		out = append(out, m[1])
	}
	return out
}

// sortCalls adds what the lines of a file call to what code does or to what proofs do.
func sortCalls(text string, code, proofs map[string]bool) {
	indent := -1 // of what only proofs have, while in it
	for _, l := range strings.Split(text, "\n") {
		if blank(l) {
			continue
		}
		if in := len(l) - len(strings.TrimLeft(l, " ")); indent < 0 || in <= indent && !strings.HasPrefix(l[in:], ")") {
			if indent = -1; ofProofs.MatchString(l) {
				indent = in
			}
		}
		into := code
		if indent >= 0 {
			into = proofs
		}
		for _, w := range calledIn(l) {
			into[w] = true
		}
	}
}

// speaksOf says whether the body of f calls the function with a name or gives it to another one.
func (f function) speaksOf(name string) bool {
	if slices.Contains(calledIn(f.has), name) {
		return true
	}
	given, own := regexp.MustCompile(`[(,=] ?`+name+`[,)]`), regexp.MustCompile(`\b`+name+`(:| = | in |, \w+ in )`)
	return given.MatchString(f.has) && !own.MatchString(f.head) && !own.MatchString(f.has)
}

// Block writes how the impls and proofs begin that some parts of a spec need, in the order of
// the spec and with those of a type together. body gives what stands in one that begins so, and
// storage what stands in the impl of a type that is another one, and both may give nothing.
func Block(files map[string]string, parts []*Part, body func(head string) string, storage func(of string) []string) string {
	type block struct {
		head  string
		lines []string
	}
	var blocks []*block
	of := map[string]*block{}
	within := func(head string) *block {
		if of[head] == nil {
			of[head] = &block{head: head}
			blocks = append(blocks, of[head])
		}
		return of[head]
	}
	parts = slices.Clone(parts)
	slices.SortStableFunc(parts, func(a, b *Part) int { return a.At.Line - b.At.Line })
	for _, p := range parts {
		if p.Type {
			m := aliased.FindStringSubmatch(strings.Split(files[p.At.File], "\n")[p.At.Line-1])
			if m == nil {
				continue
			}
			b := within("impl " + m[1] + ":")
			if p.Opens {
				b.head = "pub " + b.head
			}
			for _, l := range storage(m[2]) {
				b.lines = append(b.lines, "    "+l)
			}
			continue
		}
		s := p.stub(files)
		if s == "" {
			continue
		}
		b, lines, in := &block{}, strings.Split(s, "\n"), "    "
		if first := strings.TrimPrefix(lines[0], "pub "); strings.HasPrefix(first, "impl ") && !strings.Contains(first, "(") {
			b, lines, in = within(first), lines[1:], "        "
		} else {
			blocks = append(blocks, b)
		}
		head := p.marked(strings.Join(lines, "\n"))
		b.lines = append(b.lines, head)
		if w := body(head); w != "" {
			b.lines = append(b.lines, in+w)
		}
	}
	var out []string
	for _, b := range blocks {
		if b.head != "" {
			out = append(out, b.head)
		}
		out = append(out, b.lines...)
	}
	return strings.Join(out, "\n")
}

var ofType = regexp.MustCompile(`^\s*(?:pub )?(?:opaque )?type (\w+(?:\[[^\]]*\])?)`)

// stub gives how the impl or the proof begins, in the block of its type if it has one.
func (p *Part) stub(files map[string]string) string {
	if p.Head == "" {
		return Stub(files, p.At)
	}
	of := ofType.FindStringSubmatch(strings.Split(files[p.At.File], "\n")[p.At.Line-1])
	if of == nil {
		return ""
	}
	return "impl " + of[1] + ":\n    " + p.Head + ":"
}

// marked puts the words of an interface into the head of a method.
func (p *Part) marked(head string) string {
	from := strings.IndexByte(head, '(') + 1
	depth, to := 1, from
	var starts []int
	for start := true; to < len(head) && depth > 0; to++ {
		switch c := head[to]; {
		case strings.IndexByte("([{", c) >= 0:
			depth++
		case strings.IndexByte(")]}", c) >= 0:
			depth--
		case depth == 1 && c == ',':
			start = true
		case start && c != ' ' && c != '\n':
			starts, start = append(starts, to), false
		}
	}
	if p.Shows {
		if at := strings.Index(head[to:], "-> "); at >= 0 && !strings.HasPrefix(head[to+at+3:], "view ") {
			head = head[:to+at+3] + "view " + head[to+at+3:]
		}
	}
	for i := len(starts) - 1; i >= 0; i-- {
		if at := starts[i]; i < len(p.Marks) && !strings.HasPrefix(head[at:], p.Marks[i]) {
			head = head[:at] + p.Marks[i] + head[at:]
		}
	}
	return head
}
