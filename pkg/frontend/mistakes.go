package frontend

import (
	"cmp"
	"maps"
	"regexp"
	"slices"
	"strconv"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// Mistakes gives all mistakes of a package that Load refused, of which first is the one that
// Load gave. It reads the package once more and goes on past each mistake, so it finds those
// that do not depend on each other. What it reads is of no use to anybody else and is
// thrown away: only Load gives a program, and none that has a mistake. among is as for Part.
func Mistakes(root *Package, lib Library, first *core.Diagnostic, among func(core.Pos) bool) *Broken {
	s := collect(root, lib, nil, nil, among)
	if len(s.meant) > 0 { // what they give is known then, and what speaks of them is read as well
		s = collect(root, lib, nil, s.meant, among)
	}
	if len(s.unused) > 0 {
		// Nobody knows if these are meant for code or for promises, so they are wrong if
		// they fit neither.
		again := collect(root, lib, s.unused, s.asMeant, among)
		for _, name := range slices.Sorted(maps.Keys(again.unused)) {
			s.left = append(s.left, s.unused[name]...)
		}
	}
	// Of two in one line the first is named, and one that says what is wrong with a promise
	// before one that says that nothing keeps it.
	slices.SortStableFunc(s.left, func(a, b *core.Diagnostic) int {
		switch open := a.Code == unimplemented; {
		case open == (b.Code == unimplemented):
			return 0
		case open:
			return 1
		}
		return -1
	})
	b := &Broken{Read: s.read, root: root, lib: lib, among: among, found: s}
	for _, d := range s.left { // there more is known of what it is about
		if d.Pos == first.Pos && d.Code == first.Code && strings.HasPrefix(d.Message, first.Message) {
			first = d
		}
	}
	var out []*core.Diagnostic
	all := append([]*core.Diagnostic{first}, s.left...)
	for _, d := range all {
		// What is wrong with a promise in any case is no reason to write an impl.
		if d.Code == unimplemented && slices.ContainsFunc(all, func(o *core.Diagnostic) bool {
			return o.Code != unimplemented && strings.HasSuffix(d.Message, ": "+o.Message)
		}) {
			continue
		}
		at := func(o *core.Diagnostic) bool {
			return o.Pos.File == d.Pos.File && o.Pos.Line == d.Pos.Line && (o.Pos == d.Pos || !s.clear[d.Error()] && (o.Code == "unread") == (d.Code == "unread"))
		}
		if _, own := s.files[d.Pos.File]; own && !slices.ContainsFunc(out, at) && !s.follows(d) {
			out = append(out, d)
		}
	}
	if len(out) == 0 {
		b.All = []*core.Diagnostic{first}
		return b
	}
	late := func(d *core.Diagnostic) int { // it may be there for a use that is still wrong
		if d.Code == "unread" {
			return 1
		}
		return 0
	}
	slices.SortStableFunc(out, func(a, b *core.Diagnostic) int {
		return cmp.Or(late(a)-late(b), strings.Compare(a.Pos.File, b.Pos.File), a.Pos.Line-b.Pos.Line, a.Pos.Col-b.Pos.Col)
	})
	b.All = s.inOne(out)
	return b
}

// Broken is a package that has mistakes.
type Broken struct {
	All  []*core.Diagnostic // its mistakes, by their places
	Read int                // how many functions were read to find them

	root  *Package
	lib   Library
	among func(core.Pos) bool
	found *mistakes
}

// collect reads a package and goes on past each mistake.
func collect(root *Package, lib Library, asPromise map[string][]*core.Diagnostic, asMeant map[core.Pos]bool, among func(core.Pos) bool) (s *mistakes) {
	s = &mistakes{clear: map[string]bool{}, meant: map[core.Pos]bool{}, files: root.Files, unused: map[string][]*core.Diagnostic{}, asPromise: asPromise, asMeant: asMeant}
	s.collect(root, lib, among)
	return s
}

func (s *mistakes) collect(root *Package, lib Library, among func(core.Pos) bool) (prog *core.Program) {
	defer func() {
		// Where a part is missing, the rest may go wrong in ways that nobody foresaw. What
		// was found until then is still true.
		if d, ok := recover().(*core.Diagnostic); ok {
			s.passes(d)
		}
	}()
	prog, _, bad := load(root, lib, nil, s, among)
	if prog != nil {
		s.read = len(prog.Fns)
	}
	if bad != nil {
		s.passes(bad)
	}
	return prog
}

// mistakes takes the mistakes of a package, so that reading it goes on past them.
type mistakes struct {
	files map[string]string
	left  []*core.Diagnostic // the mistakes that it passed by
	// clear has those of form alone, past which the same line was read on.
	clear map[string]bool
	// meant has the functions for proofs that a mistake of form keeps from being read as such, and
	// asMeant those that are read as if it was not there.
	meant, asMeant map[core.Pos]bool
	lost           []lost
	// read is how many functions were read.
	read int
	// unused has the mistakes of each function that nothing uses, which is read as code, or
	// for promises if it is among asPromise.
	unused    map[string][]*core.Diagnostic
	asPromise map[string][]*core.Diagnostic
	// blocks counts the blocks that were read.
	blocks int
	// functions has the functions, lemmas and proofs, and unread what was wrong with the text
	// of the files.
	functions []function
	unread    []*core.Diagnostic
	// without has those of which something is left out, see Others. Then only reading the files
	// goes on past a mistake.
	without map[core.Pos]int
	// needs takes what is still to be written, see StillNeeds.
	needs *Needs
	// idle asks about functions instead, see Idle.
	idle []*Idle
}

// readsAsMeant gives the functions that are read as if a mistake of form was not there.
func (s *mistakes) readsAsMeant() map[core.Pos]bool {
	if s == nil {
		return nil
	}
	return s.asMeant
}

func (s *mistakes) passes(d *core.Diagnostic) { s.left = append(s.left, d) }

// tried does a part of the work. Where somebody takes the mistakes, one in it ends this part
// alone, and what comes after it is done as if the part was not there. fine says that there was
// none.
func (c *checker) tried(run func()) (fine bool) {
	if c.mistakes == nil {
		run()
		return true
	}
	at, scope, declared, hoisted, done, proof, loops := c.at, c.scope, c.declared, c.hoisted, c.done, c.proof, c.loops
	defer func() {
		r := recover()
		if r == nil {
			return
		}
		if d, ok := r.(*core.Diagnostic); ok {
			c.mistakes.passes(d)
		} else if len(c.mistakes.left) == 0 {
			panic(r) // and not what a part that is missing led to
		}
		c.at, c.scope, c.declared, c.hoisted, c.done, c.proof, c.loops = at, scope, declared, hoisted, done, proof, loops
	}()
	run()
	return true
}

// unusedOnes reads what nothing in the package uses.
func (c *checker) unusedOnes(first *module) {
	if c.chosen == nil {
		c.tried(func() { c.unusedConstants(first) })
		c.work()
	}
	for _, d := range first.defs {
		if !d.lazy || !c.wants(d.Pos) {
			continue
		}
		c.at = context{mod: first}
		any, f, before := c.anyTypes(d.params, c.at), c.fns[first.full(d.Name)], slices.Clip(c.mistakes.left)
		name := instanceName(first.full(d.Name), any)
		if f != nil && c.prog.Fn(c.fnName(f, any)) != nil {
			continue
		}
		c.tried(func() {
			if _, promise := c.mistakes.asPromise[name]; f != nil && !promise {
				c.fn(f, any)
				return
			}
			c.def(d, any)
			c.seek(name)
		})
		c.work()
		if bad := c.mistakes.left[len(before):]; len(bad) > 0 {
			c.mistakes.unused[name], c.mistakes.left = bad, before
		}
	}
}

// unimplemented is the code for a promise that nothing keeps.
const unimplemented = "unimplemented-spec"

// lost is a name that a part with a mistake would have declared.
type lost struct {
	name string
	// at is where the part is, and by the place of its mistake, which may be elsewhere.
	at, by core.Pos
	// within says that it is one of a function, which others do not see.
	within bool
	// module says that it is one of a module, which only a dot follows.
	module bool
}

// loses notes the names of a part that is left out.
func (s *mistakes) loses(at, by core.Pos, within bool, names ...string) {
	for _, n := range names {
		if n != "" && n != unwanted {
			s.lost = append(s.lost, lost{name: n, at: at, by: by, within: within})
		}
	}
}

// noValueOf finds the function that a promise or a proof cannot use.
var noValueOf = regexp.MustCompile(`^(\S+) does more than compute a value`)

// follows says that a mistake comes from another one: it speaks of a name that is only not
// there because what declares it was left out.
func (s *mistakes) follows(d *core.Diagnostic) bool {
	if d.Code == "unread" && slices.ContainsFunc(s.left, func(o *core.Diagnostic) bool {
		if !s.sameDeclaration(o.Pos, d.Pos) {
			return false
		}
		of, is := undeclared.FindStringSubmatch(o.Message), nothingReads.FindStringSubmatch(d.Message)
		return o.Code == "syntax" || o.Code == "duplicate" && is != nil && strings.HasPrefix(o.Message, is[1]+" ") || of != nil && is != nil && misspelled(of[1], is[1])
	}) {
		return true // what would read it may be what is wrong
	}
	if of := noValueOf.FindStringSubmatch(d.Message); of != nil && slices.ContainsFunc(s.left, func(o *core.Diagnostic) bool {
		f := s.functionAt(o.Pos)
		return o != d && f != nil && f.name == of[1]
	}) {
		return true // a mistake in it is why nobody knows its value
	}
	if d.Code == "missing-return" && slices.ContainsFunc(s.left, func(o *core.Diagnostic) bool { return o.Pos != d.Pos && s.sameDeclaration(o.Pos, d.Pos) }) {
		return true
	}
	if f := s.functionAt(d.Pos); f != nil && s.meant[f.at] && !s.clear[d.Error()] {
		return true // it was read as code
	}
	return slices.ContainsFunc(s.lost, func(l lost) bool {
		if l.by == d.Pos || (l.within || l.module) && !strings.HasPrefix(d.Code, "unknown-") || l.within && !s.sameDeclaration(l.at, d.Pos) {
			return false
		}
		return regexp.MustCompile(`(^|\W)` + regexp.QuoteMeta(l.name) + `(\W|$)`).MatchString(d.Message)
	})
}

// sameDeclaration says that no declaration begins between two places.
func (s *mistakes) sameDeclaration(a, b core.Pos) bool {
	if a.File != b.File {
		return false
	}
	lines := strings.Split(s.files[a.File], "\n")
	from, to := min(a.Line, b.Line), min(max(a.Line, b.Line), len(lines))
	return !slices.ContainsFunc(lines[from:to], func(l string) bool { return l != "" && l[0] != ' ' && l[0] != ')' && l[0] != '#' })
}

// mistake ends a declaration, or is only noted where somebody looks for all mistakes and the
// rest of the declaration is understood all the same.
func (m *module) mistake(pos core.Pos, code, format string, args ...any) {
	var bad *core.Diagnostic
	func() {
		defer core.Catch(&bad)
		core.Fail(pos, code, format, args...)
	}()
	if m.mistakes == nil {
		if code == "unread" && m.pkg != nil && m.pkg.Lenient {
			m.pkg.Unread = append(m.pkg.Unread, bad)
			return
		}
		panic(bad)
	}
	m.mistakes.passes(bad)
}

// abandons gives up a promise of which a part was left out, since what is left of it would
// say something else.
func (p *parser) abandons() {
	if !p.broken || !p.spec {
		return
	}
	s := p.src.mistakes
	last := s.left[len(s.left)-1]
	s.left = s.left[:len(s.left)-1]
	panic(last)
}

// triedStatement checks one. If it has a mistake, what it would have declared is not known,
// and the blocks below it are read all the same.
func (c *checker) triedStatement(s *core.Stmt) {
	if c.mistakes == nil {
		c.stmt(s)
		return
	}
	before, blocks, live := len(c.mistakes.left), c.mistakes.blocks, maps.Clone(c.live)
	if c.tried(func() { c.stmt(s) }) {
		return
	}
	last := len(c.mistakes.left) - 1
	by := c.mistakes.left[last].Pos
	c.mistakes.loses(s.Pos, by, true, s.Name)
	if len(s.Then) > 0 && s.Expr != nil { // the steps of a claim for all speak of what it is for
		visit(s.Expr, func(e *core.Expr) {
			if e.Kind == core.All || e.Kind == core.Any {
				c.mistakes.loses(s.Pos, by, true, e.Name)
			}
		})
	}
	if c.mistakes.blocks > blocks {
		if last > before { // a mistake within it is why the statement as a whole has one
			c.mistakes.left = c.mistakes.left[:last]
		}
		return
	}
	done := c.done
	read := func(b []*core.Stmt) {
		c.live, c.done = maps.Clone(live), false
		c.tried(func() { c.block(b) })
	}
	read(s.Then)
	read(s.Else)
	for _, a := range s.Arms {
		c.mistakes.loses(s.Pos, by, true, a.Binds...)
		read(a.Body)
	}
	c.live, c.done = live, done
}

// tried does a part of the work on a module. Where somebody looks for all mistakes, one in it
// ends this part alone.
func (m *module) tried(run func()) {
	if m.mistakes == nil {
		run()
		return
	}
	var bad *core.Diagnostic
	func() {
		defer core.Catch(&bad)
		run()
	}()
	if bad != nil {
		m.mistakes.passes(bad)
	}
}

// statement reads one, or passes by it if it has a mistake and somebody looks for all of them.
func (p *parser) statement() []*core.Stmt {
	var out []*core.Stmt
	if !p.past(func() { out = p.stmt() }) {
		return nil
	}
	return out
}

// claims says that a claim comes next.
func (p *parser) claims() bool { return p.is("require") || p.is("ensure") || p.is("decreases") }

// past reads a line with what belongs to it, or passes by it if it has a mistake and somebody
// looks for all of them. It says whether it was read.
func (p *parser) past(line func()) bool {
	if p.src.mistakes == nil {
		line()
		return true
	}
	before, start := *p, p.peek()
	var bad *core.Diagnostic
	func() {
		defer core.Catch(&bad)
		line()
		p.ends()
	}()
	if bad == nil {
		return true
	}
	p.src.mistakes.passes(bad)
	*p = before
	p.broken = true
	var named []string
	open := 0 // the brackets, whose last one may stand as far to the left as the line begins
	for ahead := true; p.at == before.at || !p.toks[p.at].newline || p.toks[p.at].col > start.col || open > 0 && isClosing(p.toks[p.at]); p.at++ {
		t := p.toks[p.at]
		if t.kind == 'e' {
			break
		}
		if t.kind == 's' && (t.text == "(" || t.text == "[" || t.text == "{") {
			open++
		} else if isClosing(t) {
			open--
		}
		if ahead = ahead && (!reserved[t.text] || t.text == "mut") && t.text != "=" && t.text != ":"; ahead && t.kind == 'n' {
			named = append(named, t.text)
		}
		p.reads(t.text)
	}
	p.src.mistakes.loses(start.pos, bad.Pos, true, named...)
	return false
}

func isClosing(t token) bool {
	return t.kind == 's' && (t.text == ")" || t.text == "]" || t.text == "}")
}

// inOne tells the same mistake of form once, at its first place, with the others there.
func (s *mistakes) inOne(all []*core.Diagnostic) (out []*core.Diagnostic) {
	first := map[string]int{}
	more := map[int][]core.Pos{}
	for _, d := range all {
		if at, had := first[d.Message]; had && d.Code == "syntax" && s.clear[d.Error()] {
			if o := out[at].Pos; o.File != d.Pos.File || o.Line != d.Pos.Line {
				more[at] = append(more[at], d.Pos)
			}
			continue
		}
		first[d.Message] = len(out)
		out = append(out, d)
	}
	for at, places := range more {
		d := *out[at]
		d.Message += "; " + alsoIn(places)
		out[at] = &d
	}
	return out
}

// alsoIn names more places with a mistake, by the lines of each file.
func alsoIn(places []core.Pos) string {
	var in []string
	for len(places) > 0 {
		file, lines := places[0].File, []string{}
		for len(places) > 0 && places[0].File == file {
			if n := strconv.Itoa(places[0].Line); !slices.Contains(lines, n) {
				lines = append(lines, n)
			}
			places = places[1:]
		}
		word := "lines "
		if len(lines) == 1 {
			word = "line "
		} else {
			lines = append(lines[:len(lines)-2], lines[len(lines)-2]+" and "+lines[len(lines)-1])
		}
		in = append(in, word+strings.Join(lines, ", ")+" of "+file)
	}
	return "it is there as well in " + strings.Join(in, ", and in ")
}

// declares lists the names that a declaration between two words of the file brings.
func declares(toks []token) (out []string) {
	kind := ""
	for _, t := range toks {
		if t.kind == 'n' && slices.Contains([]string{"fn", "impl", "type", "law", "proof", "lemma", "const", "interface"}, t.text) && kind == "" {
			kind = t.text
			continue
		}
		if kind != "type" && kind != "interface" && len(out) > 0 {
			break
		}
		if t.kind == 'n' && !reserved[t.text] && (kind != "" || !slices.Contains([]string{"pub", "extern", "ghost", "opaque", slow}, t.text)) {
			out = append(out, t.text)
		}
	}
	return out
}

var (
	undeclared   = regexp.MustCompile(`^(\w+) is not declared`)
	nothingReads = regexp.MustCompile(`^nothing reads (\w+);`)
)

// misspelled says that two names may be meant to be one: they begin or end alike, but for a few letters.
func misspelled(a, b string) bool {
	a, b = strings.ToLower(a), strings.ToLower(b)
	begins, ends := 0, 0
	for begins < min(len(a), len(b)) && a[begins] == b[begins] {
		begins++
	}
	for ends < min(len(a), len(b))-begins && a[len(a)-1-ends] == b[len(b)-1-ends] {
		ends++
	}
	return 2*(begins+ends) >= max(len(a), len(b))
}
