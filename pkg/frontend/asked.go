package frontend

import (
	"slices"
	"strings"
	"sync"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/std"
)

// What the library asks of a type of a program has names of the library as well: a type that
// implements http.Handler has a method isRight, which was right before, and its parameters are
// called as in the interface.

// declaring reads what the library says of a module, without what that needs, or gives nil.
func declaring(path string) *module {
	path = strings.ReplaceAll(path, "::", "/")
	read, _ := declarations.LoadOrStore(path, sync.OnceValue(func() (m *module) {
		var bad *core.Diagnostic
		defer core.Catch(&bad)
		files := std.Module(path)
		if files == nil {
			return nil
		}
		of := &module{path: path, shown: true}
		of.read(map[string]string{path + "/" + specFile: files[path+"/"+specFile]})
		return of
	}))
	return read.(func() *module)()
}

var declarations sync.Map // of string to func() *module

// declaredBy says that a module of the library offers a name now. One of a type has its name
// ahead, as in Request.path.
func declaredBy(path, name string) bool {
	m := declaring(path)
	if m == nil {
		return false
	}
	if _, ok := m.open[name]; ok || m.cases[name] != "" {
		return true
	}
	return len(m.namesOf(name)) > 0
}

// namesOf gives the parameters of a function or a method in the order of the file, or none.
func (m *module) namesOf(name string) (out []core.Param) {
	for _, d := range m.defs {
		if d.Name == name {
			return d.Params
		}
	}
	for _, s := range m.specs {
		if s.Name == name {
			return s.Params
		}
	}
	if f := m.fnNamed(name); f != nil {
		return f.Params
	}
	return nil
}

func takesSelf(path, name string) bool {
	m := declaring(path)
	if m == nil {
		return true
	}
	ps := m.namesOf(name)
	return len(ps) > 0 && ps[0].Name == "self"
}

// asks is an interface of the library that a type of a file implements.
type asks struct {
	path string // of the module
	of   *interfaceDecl
}

// implementing finds the interfaces of the library that the types of a module implement.
func implementing(texts []string) map[string][]asks {
	out := map[string][]asks{}
	for _, src := range texts {
		toks := words(src)
		uses := pathsOf(toks)
		for i, t := range toks {
			if !t.newline || t.kind != 'n' || t.pos.Col != 1 {
				continue
			}
			at := i
			if t.text == "pub" {
				at++
			}
			if at+1 >= len(toks) || toks[at].text != "type" && toks[at].text != "impl" {
				continue
			}
			name := toks[at+1].text
			for at++; at < len(toks) && !toks[at].newline && toks[at].text != "implements"; at++ {
			}
			for ; at+3 < len(toks) && !toks[at+1].newline && !toks[at].is(":"); at++ {
				if path := uses[toks[at+1].text]; path != "" && toks[at+2].is(".") {
					if of, in := interfaceNow(path, toks[at+3].text); of != nil {
						out[name] = append(out[name], asks{in, of})
					}
				}
			}
		}
	}
	return out
}

// interfaceNow finds an interface of the library by the name that a file has for it, which may
// be the one of before, and the module that has it now.
func interfaceNow(path, name string) (*interfaceDecl, string) {
	if r, ok := std.Now("", path); ok && r.New != "" {
		path = r.New
	}
	names := []string{name}
	if r, ok := std.Now(path, name); ok {
		if in, now, away := r.Elsewhere(); away {
			path, names = in, []string{now}
		} else {
			names = append(names, r.New)
		}
	}
	m := declaring(path)
	if m == nil {
		return nil, ""
	}
	for _, d := range m.interfaces {
		if slices.Contains(names, d.name) {
			return d, path
		}
	}
	return nil, ""
}

// wants gives the parameters of a method that the interface asks for, or none.
func (d *interfaceDecl) wants(name string) []core.Param {
	for _, f := range d.fns {
		if f.Name == name {
			return f.Params
		}
	}
	for _, f := range d.defs {
		if f.Name == name {
			return f.Params
		}
	}
	return nil
}

// now gives the name that the interface has for a method of before.
func (a asks) now(name string) string {
	olds := []string{a.of.name}
	if r, ok := std.Before(a.path, a.of.name); ok {
		olds = append(olds, r.Old)
	}
	for _, old := range olds {
		if r, ok := std.Now(a.path, old+"."+name); ok {
			if _, now, ok := strings.Cut(r.New, "."); ok && a.of.wants(now) != nil {
				return now
			}
		}
	}
	return ""
}

// change puts a text in the place of another one, which stands between two offsets.
type change struct {
	from, to int
	now      string
}

func changed(src string, all []change) string {
	slices.SortFunc(all, func(a, b change) int { return a.from - b.from })
	var b strings.Builder
	done := 0
	for _, c := range all {
		b.WriteString(src[done:c.from])
		b.WriteString(c.now)
		done = c.to
	}
	return b.String() + src[done:]
}

// read is a text with its words, or none if they cannot be read.
type read struct {
	src    string
	toks   []token
	starts []int
}

func readWords(src string) *read {
	r := &read{src: src, starts: []int{0}}
	for i := range len(src) {
		if src[i] == '\n' {
			r.starts = append(r.starts, i+1)
		}
	}
	func() {
		var bad *core.Diagnostic
		defer core.Catch(&bad)
		r.toks = lex("", src)
	}()
	return r
}

func (r *read) offset(t token) int { return r.starts[t.pos.Line-1] + t.pos.Col - 1 }

func (r *read) put(t token, now string) change {
	return change{r.offset(t), r.offset(t) + len(t.raw), now}
}

// asAsked gives the methods of a file that an interface of the library asks for the names that
// they have there, and so their parameters. texts has all files of the module.
func asAsked(src string, texts []string) string {
	by := implementing(texts)
	if len(by) == 0 {
		return src
	}
	r := readWords(src)
	var all []change
	var of []asks
	for i, t := range r.toks {
		if t.kind == 'e' {
			break
		}
		if t.newline && t.pos.Col == 1 {
			of = nil
			at := i
			if t.text == "pub" {
				at++
			}
			if r.toks[at].text == "type" || r.toks[at].text == "impl" {
				of = by[r.toks[at+1].text]
			}
			continue
		}
		if len(of) == 0 || t.kind != 'n' || !slices.Contains([]string{"fn", "impl", "proof", "law"}, t.text) || r.toks[i+1].newline || !r.toks[i+2].is("(") {
			continue
		}
		for _, a := range of {
			name := r.toks[i+1].text
			if a.of.wants(name) == nil {
				if name = a.now(name); name == "" {
					continue
				}
				all = append(all, r.put(r.toks[i+1], name))
			}
			all = append(all, r.paramsAsAsked(i, a.of.wants(name))...)
			break
		}
	}
	return changed(src, all)
}

// paramsAsAsked renames the parameters of the method that begins at a word, and what speaks of
// them there. One stays if something else in the method has the new name.
func (r *read) paramsAsAsked(at int, wanted []core.Param) []change {
	end := at + 1
	for r.toks[end].kind != 'e' && !(r.toks[end].newline && r.toks[end].pos.Col <= r.toks[at].pos.Col && !r.toks[end].is(")")) {
		end++
	}
	var has []string
	for i, closing := at+3, behindClosing(r.toks, at+2)-1; i < closing; i++ {
		if t := r.toks[i]; t.opens() {
			i = behindClosing(r.toks, i) - 1
		} else if before := r.toks[i-1]; t.kind == 'n' && (before.is("(") || before.is(",") || modes[before.text]) && (t.text == "self" || r.toks[i+1].is(":")) {
			has = append(has, t.text)
		}
	}
	if len(has) != len(wanted) {
		return nil
	}
	within := r.src[r.offset(r.toks[at]):r.offset(r.toks[end-1])]
	taken := map[string]bool{}
	for _, t := range words(within) {
		taken[t.text] = true
	}
	to := map[string]string{}
	for n, p := range wanted {
		if has[n] != p.Name && !taken[p.Name] {
			to[has[n]] = p.Name
		}
	}
	return r.others(at, end, to)
}

// others gives names in the words between two places another one. A name behind a dot is that of
// a field, and one ahead of = in brackets that of an argument.
func (r *read) others(from, end int, to map[string]string) (out []change) {
	for i := from; i < end && r.toks[i].kind != 'e'; i++ {
		t := r.toks[i]
		if t.kind == 'w' {
			var b strings.Builder
			done := 0
			valuesIn(t.pos, t.text, func(from, upTo int) {
				value := readWords(t.text[from:upTo])
				b.WriteString(t.text[done:from])
				b.WriteString(changed(value.src, value.others(0, len(value.toks), to)))
				done = upTo
			})
			if now := b.String() + t.text[done:]; now != t.text {
				out = append(out, r.put(t, `f"`+now+`"`))
			}
			continue
		}
		now := to[t.text]
		if now == "" || t.kind != 'n' || i > 0 && r.toks[i-1].is(".") || i > 0 && i+1 < len(r.toks) && r.toks[i+1].is("=") && (r.toks[i-1].is("(") || r.toks[i-1].is(",")) {
			continue
		}
		out = append(out, r.put(t, now))
	}
	return out
}

// modes stand ahead of a parameter.
var modes = map[string]bool{"mut": true, "move": true, "ghost": true}
