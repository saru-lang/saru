package frontend

import (
	"cmp"
	"regexp"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// What a message proposes stands there in the words of the program, so that it can be copied.
// These functions read them from the text again, by the place of what is wrong.

// notes ends the work at hand with a mistake of form. Where somebody looks for all mistakes it
// only takes this one down, since it is clear what was meant: the rest is read as if that stood
// there. Such a package has a mistake all the same, so nobody gets a program from it.
func (c *checker) notes(pos core.Pos, code, format string, args ...any) {
	var bad *core.Diagnostic
	func() {
		defer core.Catch(&bad)
		core.Fail(pos, code, format, args...)
	}()
	switch {
	case c.without != nil: // it was told before
	case c.mistakes == nil || c.shadowed:
		panic(bad)
	default:
		c.mistakes.notes(bad)
	}
}

// notes takes down a mistake of form alone, behind which reading goes on.
func (s *mistakes) notes(d *core.Diagnostic) {
	if key := d.Error(); !s.clear[key] {
		s.clear[key] = true
		s.left = append(s.left, d)
	}
}

// notes does so for a mistake in the text of a declaration, all of which is understood.
func (m *module) notes(pos core.Pos, code, format string, args ...any) {
	var bad *core.Diagnostic
	func() {
		defer core.Catch(&bad)
		core.Fail(pos, code, format, args...)
	}()
	if m.mistakes == nil {
		panic(bad)
	}
	m.mistakes.notes(bad)
}

// words gives those of the file of a place and which of them stands there, or none if nobody
// wrote that file.
func (m *module) words(pos core.Pos) (toks []token, at int) {
	if m == nil || m.pkg == nil || pos.Made != 0 {
		return nil, 0
	}
	src, ok := m.pkg.Files[strings.TrimPrefix(pos.File, m.pkg.Name+"/")]
	if m.pkg.Name == "" {
		src, ok = m.pkg.Files[pos.File]
	}
	if !ok {
		return nil, 0
	}
	defer func() {
		if recover() != nil { // it has a mistake of its own, which is told elsewhere
			toks = nil
		}
	}()
	toks = scan(pos.File, src, false, func(Comment) {})
	at = slices.IndexFunc(toks, func(t token) bool { return t.pos.Line == pos.Line && t.pos.Col == pos.Col })
	if at < 0 {
		return nil, 0
	}
	return toks, at
}

// tight has the signs without a space ahead of them, and open those without one behind.
var tight, open = strings.Fields(`) ] } , : .`), strings.Fields(`( [ { .`)

// spelt writes words of a file on one line. Spaces are where they were, and where a line ended as
// the layout of a file has them.
func spelt(toks []token) string {
	var out strings.Builder
	for i, t := range toks {
		if i > 0 {
			before := toks[i-1]
			near := func(list []string, t token) bool { return t.kind == 's' && slices.Contains(list, t.text) }
			apart := t.pos.Col > before.pos.Col+len(before.raw)
			if t.pos.Line != before.pos.Line {
				apart = !near(tight, t) && !near(open, before)
			}
			if apart {
				out.WriteByte(' ')
			}
		}
		out.WriteString(t.raw)
	}
	return out.String()
}

// bracketEnd gives the place of the bracket that ends what the one at i begins, or -1.
func bracketEnd(toks []token, i int) int {
	depth := 0
	for ; i < len(toks); i++ {
		if toks[i].kind != 's' {
			continue
		}
		switch toks[i].text {
		case "(", "[", "{":
			depth++
		case ")", "]", "}":
			if depth--; depth == 0 {
				return i
			}
		}
	}
	return -1
}

// parted takes what stands between two brackets apart at its commas.
func parted(toks []token) (out []string) {
	depth, from := 0, 0
	for i, t := range toks {
		if t.kind != 's' {
			continue
		}
		switch t.text {
		case "(", "[", "{":
			depth++
		case ")", "]", "}":
			depth--
		case ",":
			if depth == 0 {
				out, from = append(out, spelt(toks[from:i])), i+1
			}
		}
	}
	if from < len(toks) {
		out = append(out, spelt(toks[from:]))
	}
	return out
}

// callAt reads the call whose dot stands at a place: what is ahead of the dot, the name, and
// each argument.
func (m *module) callAt(pos core.Pos) (on, name string, args []string, ok bool) {
	toks, at := m.words(pos)
	if toks == nil || toks[at].text != "." || at+2 >= len(toks) || toks[at+2].text != "(" {
		return "", "", nil, false
	}
	end := bracketEnd(toks, at+2)
	if end < 0 {
		return "", "", nil, false
	}
	return spelt(toks[chainFrom(toks, at):at]), toks[at+1].text, parted(toks[at+3 : end]), true
}

// argumentAt writes the argument of a call that a place is in.
func (m *module) argumentAt(pos core.Pos) string {
	toks, at := m.words(pos)
	if toks == nil {
		return ""
	}
	edge := func(step int) int {
		depth := 0
		for i := at; i >= 0 && i < len(toks); i += step {
			t := toks[i]
			if t.kind != 's' {
				continue
			}
			switch way := map[string]int{"(": step, "[": step, "{": step, ")": -step, "]": -step, "}": -step}[t.text]; {
			case way < 0 && depth == 0, t.text == "," && depth == 0:
				return i
			default:
				depth += way
			}
		}
		return -1
	}
	from, to := edge(-1), edge(1)
	if from < 0 || to < 0 {
		return ""
	}
	if from++; toks[from].kind == 'n' && toks[from+1].text == "=" {
		from += 2 // the argument has its name with it
	}
	return spelt(toks[from:to])
}

// chainFrom finds where the value begins that the dot at i is behind.
func chainFrom(toks []token, i int) int {
	for i--; i >= 0; i-- {
		if t := toks[i]; t.kind == 's' && (t.text == ")" || t.text == "]" || t.text == "}") {
			depth := 0
			for ; i >= 0; i-- {
				if toks[i].kind != 's' {
					continue
				}
				if s := toks[i].text; s == ")" || s == "]" || s == "}" {
					depth++
				} else if s == "(" || s == "[" || s == "{" {
					if depth--; depth == 0 {
						break
					}
				}
			}
			// The brackets of a call or a place go on with the name ahead of them.
			if i > 0 && toks[i-1].kind == 'n' && !slices.Contains([]string{"not", "in", "and", "or", "if", "else"}, toks[i-1].text) && toks[i].pos.Line == toks[i-1].pos.Line && toks[i].pos.Col == toks[i-1].pos.Col+len(toks[i-1].raw) {
				i--
			}
		}
		if i <= 0 || toks[i-1].text != "." || toks[i-1].kind != 's' {
			return max(i, 0)
		}
		i--
	}
	return 0
}

// alone says that a text is one value whatever stands beside it.
func alone(value string) bool {
	toks := scan("", value, false, func(Comment) {})
	toks = toks[:len(toks)-1]
	return len(toks) == 1 || len(toks) > 1 && toks[len(toks)-1].kind != 'n' && chainFrom(toks, len(toks)) == 0 || len(toks) == 3 && toks[1].text == "."
}

// on writes a value so that a dot can stand behind it.
func on(value string) string {
	if alone(value) {
		return value
	}
	return "(" + value + ")"
}

// behindValue writes a call such as Map.has(m, k) as m.has(k), or gives "" if it cannot tell.
func (m *module) behindValue(pos core.Pos) string {
	_, name, args, ok := m.callAt(pos)
	if !ok || len(args) == 0 {
		return ""
	}
	return on(args[0]) + "." + name + "(" + strings.Join(args[1:], ", ") + ")"
}

// aheadOf writes m.findFirst(k) as Map.findFirst(m, k).
func (m *module) aheadOf(pos core.Pos, word string) string {
	value, name, args, ok := m.callAt(pos)
	if !ok {
		return ""
	}
	return word + "." + name + "(" + strings.Join(append([]string{value}, args...), ", ") + ")"
}

// textAt writes the value that a mistake at a place is about: a name, a call, a part or a list. It
// gives "" for any other, and where nobody wrote the text.
func (m *module) textAt(pos core.Pos) string {
	toks, at := m.words(pos)
	if toks == nil {
		return ""
	}
	from, to := at, at
	glued := func(i int) bool { // whether the brackets at i belong to what stands ahead of them
		if i <= 0 || i >= len(toks) || toks[i].kind != 's' || toks[i].text != "(" && toks[i].text != "[" {
			return false
		}
		before := toks[i-1]
		return toks[i].pos.Line == before.pos.Line && toks[i].pos.Col == before.pos.Col+len(before.raw) &&
			(before.kind == 'n' && !reserved[before.text] || before.kind == 's' && (before.text == ")" || before.text == "]"))
	}
	switch t := toks[at]; {
	case t.kind == 's' && t.text == ".":
		from, to = chainFrom(toks, at), at+1
	case t.kind == 's' && t.text == "[":
		if to = bracketEnd(toks, at); to < 0 {
			return ""
		}
		if glued(at) {
			from = chainFrom(toks, at)
		}
		return spelt(toks[from : to+1])
	case t.kind != 'n' || reserved[t.text] && t.text != "self":
		return ""
	}
	if glued(to+1) && toks[to+1].text == "(" {
		if to = bracketEnd(toks, to+1); to < 0 {
			return ""
		}
	}
	return spelt(toks[from : to+1])
}

// madeFrom reads a list made with for at a place, as [f(x) for x in xs if p(x)], and gives what
// it makes, what it goes through, its names and its condition.
func (m *module) madeFrom(pos core.Pos) (each, names, of, only string, ok bool) {
	toks, at := m.words(pos)
	if toks == nil || toks[at].text != "[" {
		return
	}
	end := bracketEnd(toks, at)
	if end < 0 {
		return
	}
	find := func(word string, from int) int {
		depth := 0
		for i := from; i < end; i++ {
			switch t := toks[i]; {
			case t.kind == 's' && (t.text == "(" || t.text == "[" || t.text == "{"):
				depth++
			case t.kind == 's' && (t.text == ")" || t.text == "]" || t.text == "}"):
				depth--
			case depth == 0 && t.kind == 'n' && t.text == word:
				return i
			}
		}
		return -1
	}
	loop := find("for", at+1)
	if loop < 0 || find("for", loop+1) >= 0 {
		return
	}
	in := find("in", loop)
	if in < 0 {
		return
	}
	to := end
	if cond := find("if", in); cond >= 0 {
		to, only = cond, spelt(toks[cond+1:end])
	}
	return spelt(toks[at+1 : loop]), spelt(toks[loop+1 : in]), spelt(toks[in+1 : to]), only, true
}

// cloneOf says how to copy the value at a place.
func (c *checker) cloneOf(pos core.Pos) string {
	if x := c.at.mod.textAt(pos); x != "" {
		return on(x) + ".clone()"
	}
	return ".clone() behind it"
}

// behindIts turns List.sort(xs), whose way to be written is xs.sort(), into that.
func (c *checker) behindIts(e *core.Expr, word string) bool {
	_, o := c.atHomeOf(word, e.Name)
	if o == nil || !o.method(word) || word == core.EffectsName || len(e.Args) < 2 {
		return false
	}
	c.notes(e.Pos, "syntax", "%s is a method: write %s", e.Name, cmp.Or(c.at.mod.behindValue(e.Pos), "x."+e.Name+"(...)"))
	e.Args = e.Args[1:]
	return true
}

// behindEntries does so for Map.has(m, k) in promises and proofs. It is a method of what code
// has, where both can be written, and promises know the values alone.
func (c *checker) behindEntries(e *core.Expr) {
	if r := e.Args[0]; r.Kind == core.Var && c.scope[r.Name] == nil && len(e.Args) > 1 && c.isTheirs(e) {
		c.notes(e.Pos, "unknown-name", "%s is written behind the value: write %s", e.Name, cmp.Or(c.at.mod.behindValue(e.Pos), "x."+e.Name+"(...)"))
		e.Args = e.Args[1:]
	}
}

func (c *checker) isTheirs(e *core.Expr) bool { return c.isTheirsIn(c.at.mod, e) }

func (c *checker) isTheirsIn(at *module, e *core.Expr) bool {
	word := e.Args[0].Name
	m := c.mods[tables[word]]
	if m == nil || at.hasOwn(word) || !c.declaredFor(word, e.Name) {
		return false
	}
	_, method := m.open[word+"."+e.Name]
	return method
}

// behindEntriesIn does so for all of them in a function that proofs cannot use because of them.
func (c *checker) behindEntriesIn(f *fnDecl) {
	if f.pure == nil || f.mod.pkg == nil {
		return
	}
	c.in(context{mod: f.mod}, func() {
		visit(f.pure, func(x *core.Expr) {
			if x.Kind == core.Method && x.Args[0].Kind == core.Var && len(x.Args) > 1 && c.isTheirs(x) {
				if c.mistakes != nil {
					c.mistakes.meant[f.Pos] = true
				}
				c.notes(x.Pos, "unknown-name", "%s is written behind the value: write %s", x.Name, cmp.Or(c.at.mod.behindValue(x.Pos), "x."+x.Name+"(...)"))
			}
		})
	})
}

// takesIt finds the type whose function of this name takes a value of type t first, as
// Map.findFirst and bytes.join do, or gives "".
func (c *checker) takesIt(e *core.Expr, t *core.Type) string {
	if !t.IsSeq() {
		return ""
	}
	if _, args := c.entriesOfAny(c.stands(t)); args != nil && c.declaredFor(mapType, e.Name) {
		return mapType
	}
	for _, word := range homesOf(t.Elem) {
		if _, o := c.atHomeOf(word, e.Name); o != nil && !o.law && o.first != nil && o.first.IsSeq() && !o.method(word) {
			return word
		}
	}
	return ""
}

// broken ends the work at hand with a mistake, and has the lines that settle it ahead of it.
func broken(ahead string, pos core.Pos, code, format string, args ...any) {
	var bad *core.Diagnostic
	func() {
		defer core.Catch(&bad)
		core.Fail(pos, code, format, args...)
	}()
	bad.Ahead = ahead
	panic(bad)
}

// wantsViews says how to get a list of views, which is wanted, from a list of values. by is a call
// that takes it.
func (c *checker) wantsViews(pos core.Pos, t, want *core.Type, by string) {
	if !t.IsSeq() || !want.IsSeq() || !c.prog.Views(want.Elem) || !core.Same(t.Elem.Logic(), want.Elem.Logic()) {
		return
	}
	list := c.at.mod.textAt(pos)
	if list == "" {
		return
	}
	c.givesViews(pos, "", list, "", want.Elem, by)
}

var aName = regexp.MustCompile(`^[A-Za-z_][\w.]*$`)

// givesViews proposes a loop that collects views of the elements of a list, which only a loop can.
func (c *checker) givesViews(pos core.Pos, name, list, only string, elem *core.Type, by string) {
	var out []string
	if !aName.MatchString(list) {
		out, list = append(out, "items: List["+strings.TrimPrefix(elem.Shown(), "view ")+"] = "+list), "items"
	}
	if name == "" {
		name = "item"
	}
	of := elem.Shown()
	step, is := "    views.push("+name+")", list+"[:i]"
	if only != "" {
		is = "[" + name + " for " + name + " in " + is + " if " + only + "]"
		step = "    if " + only + ":\n        views.push(" + name + ")"
	}
	out = append(out, "mut views: List["+of+"] = []", "for i, "+name+" in "+list+":", "    invariant views == "+is, step)
	broken(strings.Join(out, "\n"), pos, "type", "only a loop makes a list of views; write %s here, with these lines ahead of this one", cmp.Or(by, "views"))
}

// holdsViews refuses a list of views that is made with for.
func (c *checker) holdsViews(e *core.Expr, elem *core.Type) {
	last := e.Args[len(e.Args)-1]
	if elem != nil && c.prog.Views(elem) {
		c.lendsViews(e, &core.Type{Kind: core.Slice, Elem: elem})
	}
	each, names, of, only, ok := c.at.mod.madeFrom(e.Pos)
	proposed := "[x.clone() for x in xs]"
	if ok {
		proposed = "[" + on(each) + ".clone() for " + names + " in " + of
		if only != "" {
			proposed += " if " + only
		}
		proposed += "]"
	}
	core.Fail(last.Pos, "type", "the new list would hold views; write a copy of each: %s", proposed)
}

// lendsViews refuses a list that is made with for where views are wanted.
func (c *checker) lendsViews(e *core.Expr, want *core.Type) {
	each, names, of, only, ok := c.at.mod.madeFrom(e.Pos)
	if !ok {
		return
	}
	if (each == names || each == names+".clone()") && !strings.HasPrefix(of, "range") {
		c.givesViews(e.Pos, names, of, only, want.Elem, "")
	}
	c.givesViews(e.Pos, "", c.at.mod.textAt(e.Pos), "", want.Elem, "")
}

// joinsViews says how code calls a function such as bytes.join on a list of values.
func (c *checker) joinsViews(e *core.Expr, t *core.Type, word string) {
	call := cmp.Or(c.at.mod.aheadOf(e.Pos, word), word+"."+e.Name+"(...)")
	list, name, args, ok := c.at.mod.callAt(e.Pos)
	m, _ := c.atHomeOf(word, e.Name)
	if f := c.fns[m.full(e.Name)]; ok && f != nil && f.Params[0].Type.Elem.IsView() && !c.prog.Views(t.Elem) {
		by := word + "." + name + "(" + strings.Join(append([]string{"views"}, args...), ", ") + ")"
		var bad *core.Diagnostic
		func() {
			defer core.Catch(&bad)
			c.givesViews(e.Pos, "", list, "", f.Params[0].Type.Elem, by)
		}()
		broken(bad.Ahead, e.Pos, "unknown-name", "%s is a function of %s and no method: write %s in promises and proofs, and %s in code, with these lines ahead of this one", e.Name, word, call, by)
	}
	core.Fail(e.Pos, "unknown-name", "%s is a function of %s and no method: write %s", e.Name, word, call)
}
