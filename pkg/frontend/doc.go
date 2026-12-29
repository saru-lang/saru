package frontend

import (
	"fmt"
	"maps"
	"regexp"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// Export is what other modules can use by one name.
type Export struct {
	Name string `json:"name"`
	// Kind is the word that declares it: impl for a function that code can call,
	// and fn for one that is for promises and proofs.
	Kind string `json:"kind"`
	// Text is all there is to know about it: the comment and the declaration of
	// spec.sa, where a function has the types that its impl takes and gives.
	Text string `json:"text"`
	// Varies says that a function may give something else each time.
	Varies bool `json:"varies,omitempty"`
}

// Exports lists what a module lets others use, in the order of its spec.sa. The
// module is the one that a use line of the package names, or with no name the
// package itself.
func Exports(root *Package, use string, lib Library) (out []Export, diag *core.Diagnostic) {
	user := root
	if use != "" {
		user = root.using(use)
	}
	prog, diag := Load(user, lib)
	if diag != nil {
		return nil, diag
	}
	return exportsIn(prog, root, use, lib)
}

// AsCalled writes what Exports gives for a home of a type of the language as programs call it.
func AsCalled(word string, home *Package, es []Export) {
	m := &module{pkg: home, path: home.Path}
	m.parse(home.Module(""))
	m.asCalled(word, es)
}

var ofLanguage = regexp.MustCompile(`(?m)^impl ([\w, ]+) implements (\w+):$`)

// Implements says which interfaces a type of the language implements in code of the library alone,
// since the type has no declaration that could.
func Implements(word string, lib Library) (out []Export) {
	files := lib(operatorsPath)
	for _, n := range slices.Sorted(maps.Keys(files)) {
		for _, m := range ofLanguage.FindAllStringSubmatch(files[n], -1) {
			if !slices.Contains(strings.Split(m[1], ", "), word) {
				continue
			}
			text := "impl " + word + " implements " + m[2]
			if word == bytesWord && m[2] == "Ordered" {
				text = "# The first byte that differs decides. Where one begins with the other, the shorter comes first.\n" + text
			}
			out = append(out, Export{Name: m[2], Kind: "impl", Text: text})
		}
	}
	return out
}

// using gives a package that does nothing but use modules of this one. Only what is
// used is loaded, and a program would say what it uses.
func (p *Package) using(modules ...string) *Package {
	user := *p
	user.Files, user.looks = map[string]string{}, true
	for n, text := range p.Files {
		if strings.Contains(n, "/") {
			user.Files[n] = text
		}
	}
	for i, m := range modules {
		user.Files["use.sa"] += fmt.Sprintf("use %s as module%d\n", usePath(m), i)
	}
	return &user
}

// exportsIn lists what a module offers that prog was loaded with.
func exportsIn(prog *core.Program, root *Package, use string, lib Library) (out []Export, diag *core.Diagnostic) {
	defer core.Catch(&diag)
	of, path, files := root, root.Path, root.Module("")
	if use != "" {
		of, path, files = root.find(use, lib)
	}
	// The names of the language mean something else in the modules that declare them.
	d := &exports{module: &module{pkg: of, path: path}, impls: map[string]*part{}, varies: map[core.Pos]bool{}, looks: lookingIn(prog)}
	d.parse(files)
	for _, f := range prog.Fns {
		if _, here := files[f.Pos.File]; here && f.Result != nil && f.Result.Kind != core.Unit && (!prog.Sure(f) || prog.Varies(f)) {
			d.varies[f.Pos] = true
		}
	}
	var promises []*part
	for _, n := range slices.Sorted(maps.Keys(files)) {
		o, bad := Sketch(n, files[n])
		if bad != nil {
			return nil, bad
		}
		parts := o.parts(strings.Split(files[n], "\n"))
		if isSpec(n) {
			promises = parts
			continue
		}
		for _, p := range parts {
			d.done(p, "")
		}
	}
	for _, p := range promises {
		if !d.module.open[p.name] {
			continue
		}
		e := Export{Name: p.name, Kind: p.kind, Text: strings.Join(d.shown(p, ""), "\n")}
		if p.name == core.Void && path == compiled[core.Void] {
			e.Text = "# What a Result holds that tells no more than that all went well. No value of it is written: that is Ok alone.\npub type Void"
		}
		if d.runs[p.name] {
			e.Kind = "impl"
			e.Varies = d.mayDiffer(p, p.name)
		}
		out = append(out, e)
	}
	return out, nil
}

// exports has what the text of a module is put together from.
type exports struct {
	*module
	impls  map[string]*part // those that other modules can use, by their full names
	varies map[core.Pos]bool
	looks  map[core.Pos]string // where views can look, if not all that a signature allows
}

// lookingIn says of functions where the views look that they give, if that is less
// than callers would think who see only which parameters are lent. Made for several
// types, a function can look wherever one of these does.
func lookingIn(prog *core.Program) map[core.Pos]string {
	may, does := map[core.Pos]map[string]bool{}, map[core.Pos]map[string]bool{}
	for _, f := range prog.Fns {
		if f.Looks == nil || len(f.From) == 0 {
			continue
		}
		if may[f.Pos] == nil {
			may[f.Pos], does[f.Pos] = map[string]bool{}, map[string]bool{}
		}
		for _, p := range f.Params {
			if !slices.Contains(f.From, p.Name) {
				continue
			}
			in := p.Type
			if in.IsView() {
				in = in.Elem
			}
			if p.Type.IsView() || p.Mode != core.Own {
				may[f.Pos][p.Name] = true
			}
			if prog.Views(in) {
				may[f.Pos]["^"+p.Name] = true
			}
		}
		for _, n := range f.Looks[""] {
			does[f.Pos][n] = true
		}
	}
	out := map[core.Pos]string{}
	for pos, all := range may {
		if len(does[pos]) >= len(all) {
			continue
		}
		var into, within []string
		for _, n := range slices.Sorted(maps.Keys(does[pos])) {
			if of, inside := strings.CutPrefix(n, "^"); !inside {
				into = append(into, n)
			} else if !does[pos][of] {
				within = append(within, of)
			}
		}
		var where []string
		if into != nil {
			where = append(where, "into "+strings.Join(into, " and "))
		}
		if within != nil {
			where = append(where, "where those in "+strings.Join(within, " and ")+" look")
		}
		if where == nil {
			where = []string{"at what lasts"}
		}
		out[pos] = "# A view in the result looks only " + strings.Join(where, ", or ") + "."
	}
	return out
}

// done notes the impls that other modules can use.
func (d *exports) done(p *part, owner string) {
	if p.kind != "impl" {
		return
	}
	if p.public {
		d.impls[owner+p.name] = p
	}
	if capital(p.name) || textTypes[p.name] {
		for _, q := range p.inside {
			d.done(q, p.name+".")
		}
	}
}

// mayDiffer says that nothing tells what a function gives. Where the promise has a body, that
// does, whatever the types that it is called for do.
func (d *exports) mayDiffer(promise *part, name string) bool {
	p := d.impls[name]
	return p != nil && d.varies[p.pos] && promise.body() == nil
}

// body gives the lines of a promise behind its conditions.
func (p *part) body() []string {
	for _, q := range p.inside {
		if q.kind != "require" && q.kind != "ensure" && q.kind != "decreases" {
			return p.all[len(p.all)-q.left-len(q.comment):]
		}
	}
	return nil
}

// shown gives the lines of a declaration of spec.sa, without what other modules
// cannot use.
func (d *exports) shown(p *part, owner string) []string {
	name := owner + p.name
	out := slices.Clone(p.comment)
	if p.asks != "" {
		out = append(out, p.indented(p.asks)...)
	}
	switch {
	case p.kind == "type":
		out = append(out, p.head...)
		had := len(out)
		for _, q := range p.inside {
			if q.kind == "fn" && !d.module.open[name+"."+q.name] && !p.operates(q.name) && !Compiled(d.module.path) {
				continue
			}
			if q.apart {
				out = append(out, "")
			}
			q.asks = asksMore(p, q)
			out = append(out, d.shown(q, name+".")...)
		}
		if len(p.inside) > 0 && len(out) == had {
			out[had-1] = strings.TrimSuffix(out[had-1], ":")
		}
		return append(out, d.fields(name)...)
	case Compiled(d.module.path) && owner != "":
		return slices.Concat(out, strings.Split(AsCode(p.name, strings.Join(p.head, "\n")), "\n"), p.all[len(p.head):])
	case p.kind != "fn" || !d.runs[name] || signs[p.name] != "":
		return append(out, p.all...)
	}
	if d.mayDiffer(p, name) {
		out = append(out, p.indented("# It may give something else each time.")...)
	}
	impl := d.impls[name]
	if impl == nil {
		return append(out, p.all...) // the system does it
	}
	if looks := d.looks[impl.pos]; looks != "" {
		out = append(out, p.indented(looks)...)
	}
	// Whoever calls it gives and gets what the impl says, on the terms of both.
	more := p.body()
	said := slices.Clone(p.all[len(p.head) : len(p.all)-len(more)])
	for _, q := range impl.inside {
		if line := p.within(impl, q.all); q.kind == "ensure" && !strings.Contains(strings.Join(said, "\n"), strings.Join(line, "\n")) {
			said = append(said, line...)
		}
	}
	head := withValues(p.head, p.within(impl, impl.head))
	last := len(head) - 1
	head[last] = answers(p.head[len(p.head)-1], strings.TrimSuffix(head[last], ":"))
	if len(said)+len(more) > 0 {
		head[last] += ":"
	}
	return slices.Concat(out, head, said, more)
}

// bracketed finds the type parameters in the head of a declaration, with what each asks for.
var bracketed = regexp.MustCompile(`^\s*(?:pub )?(?:opaque )?(?:type|fn) \w+\[([^\]]*)\]`)

// asksMore says for which types alone a type has a method, whose brackets ask more of a type
// parameter of the type.
func asksMore(of, method *part) string {
	read := func(p *part) (names []string, asks map[string]string) {
		asks = map[string]string{}
		if m := bracketed.FindStringSubmatch(strings.Join(p.head, " ")); m != nil {
			for q := range strings.SplitSeq(m[1], ",") {
				name, more, _ := strings.Cut(q, ":")
				name = strings.TrimSpace(name)
				names, asks[name] = append(names, name), strings.TrimSpace(more)
			}
		}
		return names, asks
	}
	_, has := read(of)
	names, asks := read(method)
	var out []string
	for _, n := range names {
		if _, own := has[n]; !own {
			continue
		}
		var says []string
		for q := range strings.SplitSeq(asks[n], "+") {
			if q = strings.TrimSpace(q); q == cloneWord {
				says = append(says, "can be copied")
			} else {
				says = append(says, "implements "+q)
			}
		}
		out = append(out, n+" "+strings.Join(says, " and "))
	}
	if out == nil {
		return ""
	}
	return "# It is there only where " + strings.Join(out, " and ") + "."
}

// withValues gives the parameters of an impl the values that the promise says for
// calls without them.
func withValues(promise, impl []string) []string {
	values := map[string]string{}
	name := func(q string) string {
		of, _, _ := strings.Cut(q, ":")
		return strings.TrimPrefix(of, "move ")
	}
	text := strings.Join(promise, "\n")
	for _, at := range parametersIn(text) {
		if q := text[at[0]:at[1]]; at[2] > 0 {
			values[name(q)] = text[at[2]:at[1]]
		}
	}
	text = strings.Join(impl, "\n")
	for _, at := range slices.Backward(parametersIn(text)) {
		if value := values[name(text[at[0]:at[1]])]; value != "" {
			text = text[:at[1]] + " " + value + text[at[1]:]
		}
	}
	return strings.Split(text, "\n")
}

// parametersIn finds the parameters in the head of a function: where each begins and
// ends, and where its value begins, or 0.
func parametersIn(text string) (out [][3]int) {
	depth, quoted := 0, byte(0)
	at := [3]int{}
	end := func(i int) {
		q := text[at[0]:i]
		at[1] = at[0] + len(strings.TrimRight(q, " \n"))
		at[0] += len(q) - len(strings.TrimLeft(q, " \n"))
		if at[0] < at[1] {
			out = append(out, at)
		}
		at = [3]int{i + 1}
	}
	for i := 0; i < len(text); i++ {
		switch ch := text[i]; {
		case quoted != 0:
			if ch == '\\' {
				i++
			} else if ch == quoted {
				quoted = 0
			}
		case ch == '"' || ch == '\'':
			quoted = ch
		case ch == '(' && depth == 0:
			depth, at = 1, [3]int{i + 1}
		case ch == '(' || ch == '[':
			depth++
		case ch == ')' || ch == ']':
			if depth--; depth == 0 && ch == ')' {
				end(i)
				return out
			}
		case ch == ',' && depth == 1:
			end(i)
		case ch == '=' && depth == 1 && at[2] == 0:
			at[2] = i
		}
	}
	return out
}

// answers gives the types behind the arrow of an impl the names that the promise has
// for them, because its ensure lines speak of these.
func answers(promise, impl string) string {
	const arrow = "-> "
	// each gives what stands behind an arrow, one text for each value, and what
	// is ahead of them and behind.
	each := func(line string) (before string, of []string, after string) {
		i := strings.LastIndex(line, " "+arrow)
		if i < 0 {
			return line, nil, ""
		}
		i += 1 + len(arrow)
		if line[i:] == "" || line[i] != '(' {
			return line[:i], []string{line[i:]}, ""
		}
		depth, from := 0, i+1
		for k := i; k < len(line); k++ {
			switch line[k] {
			case '(', '[':
				depth++
			case ')', ']':
				if depth--; depth == 0 {
					return line[:i+1], append(of, line[from:k]), line[k:]
				}
			case ',':
				if depth == 1 {
					of, from = append(of, line[from:k]), k+2
				}
			}
		}
		return line, nil, ""
	}
	_, said, _ := each(promise)
	if len(said) == 0 { // it stands on a later line
		return impl
	}
	before, of, after := each(impl)
	for i := range of {
		if name, _, ok := strings.Cut(said[min(i, len(said)-1)], ": "); ok && len(said) == len(of) && !strings.Contains(of[i], ": ") {
			of[i] = name + ": " + of[i]
		}
	}
	return before + strings.Join(of, ", ") + after
}

// fields gives the fields of the impl of a type that other modules can read.
func (d *exports) fields(name string) (out []string) {
	p := d.impls[name]
	if p == nil {
		return nil
	}
	for _, q := range p.inside {
		if q.kind == "" && q.public {
			out = append(append(out, q.comment...), q.all...)
		}
	}
	if out != nil {
		out = slices.Concat([]string{""}, p.head, out)
	}
	return out
}

// part is a declaration, or a line within one, with the lines of text it has.
type part struct {
	kind    string // the word that says what it is, and "" for a field
	name    string
	public  bool
	pos     core.Pos
	comment []string // what is said right above it
	apart   bool     // whether there is an empty line above that
	head    []string // the lines ahead of its block
	all     []string // with the block
	left    int      // how many lines of the declaration that it is in begin with it
	inside  []*part
	asks    string // for which types alone its type has it
}

// operates says that a method is there for an operator, which others can use
// although the interface does not say what it takes and gives.
func (p *part) operates(method string) bool {
	return method != comes && signs[method] != "" && slices.ContainsFunc(p.head, func(line string) bool { return strings.Contains(line, " implements ") })
}

// indented gives a line the place of this declaration.
func (p *part) indented(line string) []string { return []string{indentOf(p.head[0]) + line} }

// within moves lines of q to where this declaration stands.
func (p *part) within(q *part, lines []string) []string {
	var out []string
	for _, l := range lines {
		if l != "" {
			l = indentOf(p.head[0]) + strings.TrimPrefix(l, indentOf(q.head[0]))
		}
		out = append(out, l)
	}
	return out
}

func indentOf(line string) string { return line[:len(line)-len(strings.TrimLeft(line, " "))] }

// parts takes a file apart along the lines that begin a declaration, a member
// or a statement.
func (o *Outline) parts(lines []string) []*part {
	at := slices.Sorted(maps.Keys(o.Lines))
	end := len(o.Words) - 1 // the last word marks the end of the file
	// until gives the number of the line that the word ahead of i ends on.
	until := func(i int) int { return o.Words[i-1].Pos.Line + strings.Count(o.Words[i-1].Text, "\n") }
	var read func(k, depth int) ([]*part, int)
	read = func(k, depth int) (out []*part, next int) {
		for k < len(at) && o.Lines[at[k]] >= depth {
			first := at[k]
			p := &part{}
			p.is(o.Words[first:])
			behind := end // the first word that is not in the head
			if k+1 < len(at) {
				behind = at[k+1]
			}
			from, head := o.Words[first].Pos.Line, until(behind)
			p.inside, k = read(k+1, o.Lines[first]+1)
			behind = end
			if k < len(at) {
				behind = at[k]
			}
			to := until(behind)
			p.head, p.all = lines[from-1:head], lines[from-1:to]
			for _, q := range p.inside {
				q.left = to - q.left + 1
			}
			p.left = from
			above := from - 1
			for above > 0 && strings.HasPrefix(strings.TrimLeft(lines[above-1], " "), "#") {
				above--
			}
			p.comment, p.apart = lines[above:from-1], above > 0 && lines[above-1] == ""
			out = append(out, p)
		}
		return out, k
	}
	out, _ := read(0, 0)
	return out
}

// is reads the first words of a declaration.
func (p *part) is(words []Word) {
	i := 0
	if words[i].Text == "pub" {
		p.public = true
		i++
	}
	p.pos = words[i].Pos
	for slices.Contains([]string{"extern", slow, opaque, "ghost"}, words[i].Text) && words[i+1].Kind == 'n' {
		i++
	}
	if Reserved(words[i].Text) {
		p.kind = words[i].Text
		i++
	}
	p.name = words[i].Text
	for i+2 < len(words) && words[i+1].Text == "." {
		p.name += "." + words[i+2].Text
		i += 2
	}
}
