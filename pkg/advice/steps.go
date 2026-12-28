package advice

import (
	"fmt"
	"maps"
	"path"
	"regexp"
	"slices"
	"strconv"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// What an interface promises is known by its laws alone, and check never uses these by itself:
// a call that stands nowhere could close a circle of proofs that nobody sees. So a claim such as
// that a loop has written so much takes a call of the law whose claim it is. The law speaks of a
// value as it was before, for which a proof has to keep it.

// law is one that an interface has.
type law struct {
	signature
	needs, shows []call
}

// laws gives those of the interface that has a declaration.
func (a *adviser) lawsOf(file string, line int) (out []law) {
	s := &source{file, strings.Split(a.text(file), "\n")}
	in := s.around(line)
	if len(in) == 0 {
		return nil
	}
	for _, p := range s.within(in[0]) {
		l := law{}
		var ok bool
		if l.signature, ok = signed(p.head); !ok || l.kind != "law" {
			continue
		}
		for _, x := range s.within(p) {
			says := strings.Join(strings.Fields(strings.Join(s.lines[x.from:x.to], " ")), " ")
			if needs, ok := strings.CutPrefix(says, "require "); ok {
				l.needs = append(l.needs, claims(needs)...)
			} else if shows, ok := strings.CutPrefix(says, "ensure "); ok {
				sides := split(shows, " implies ")
				l.shows = append(l.shows, claims(sides[len(sides)-1])...)
				for _, needs := range sides[:len(sides)-1] {
					l.needs = append(l.needs, claims(needs)...)
				}
			}
		}
		out = append(out, l)
	}
	return out
}

var (
	bounds = regexp.MustCompile(`\b[A-Z]\w*: ~?([\w.]+(?: \+ [\w.]+)*)`)
	uses   = regexp.MustCompile(`(?m)^use ([\w:]+?)(?: as (\w+))?$`)
)

// lawful says that something is wrong with a declaration that may change a value of which
// nothing is known but an interface, and that this has a law about what came of a change. The
// text tells it, so it takes no proof.
func (a *adviser) lawful(t trouble) bool {
	s := a.source(t.file)
	in := s.around(t.line)
	if len(in) == 0 || t.Code != "unproved" && t.Code != "too-much" && t.Code != "unread" {
		return false
	}
	head := ""
	for _, p := range in {
		if declared.MatchString(p.head) || strings.Contains(p.head, "impl ") {
			head += p.head + "\n"
		}
	}
	if !strings.Contains(head, "mut ") {
		return false
	}
	dir := path.Dir(t.file)
	for _, m := range bounds.FindAllStringSubmatch(head, -1) {
		for _, name := range strings.Split(m[1], " + ") {
			if a.grows(dir, name) {
				return true
			}
		}
	}
	return false
}

// grows says that an interface, as the files in a directory name it, has a law that shows a
// claim from others of the same kind.
func (a *adviser) grows(dir, name string) bool {
	module, name, outside := cut(name)
	at := []string{path.Join(dir, "spec.sa")}
	if outside {
		at = nil
		for _, file := range slices.Sorted(maps.Keys(a.files)) {
			if path.Dir(file) != dir {
				continue
			}
			for _, m := range uses.FindAllStringSubmatch(a.files[file], -1) {
				if of := strings.ReplaceAll(m[1], "::", "/"); m[2] == module || m[2] == "" && path.Base(of) == module {
					at = append(at, path.Join(of, "spec.sa"))
				}
			}
		}
	}
	for _, file := range slices.Compact(at) {
		s := &source{file, strings.Split(a.text(file), "\n")}
		for i, line := range s.lines {
			if !strings.HasPrefix(strings.TrimPrefix(line, "pub "), "interface "+name) {
				continue
			}
			return slices.ContainsFunc(a.lawsOf(file, i), func(l law) bool {
				return slices.ContainsFunc(l.shows, func(x call) bool {
					return slices.ContainsFunc(l.needs, func(y call) bool { return x.name == y.name })
				})
			})
		}
	}
	return false
}

// cut takes the module off a name.
func cut(name string) (module, of string, ok bool) {
	at := strings.LastIndexByte(name, '.')
	return name[:max(at, 0)], name[at+1:], at > 0
}

// text gives a file of the package or of what it uses, or "".
func (a *adviser) text(file string) string {
	if text := a.files[file]; text != "" || a.check.Source == nil {
		return text
	}
	return a.check.Source(file)
}

// claims gives what has to hold together, as far as each part is one call of a method.
func claims(text string) (out []call) {
	for _, says := range split(bare(text), " and ") {
		if all := parts(bare(says)); len(all) > 0 && strings.HasPrefix(bare(says), all[0].name+"(") && strings.HasSuffix(bare(says), ")") {
			if at := strings.LastIndexByte(all[0].name, '.'); at > 0 {
				out = append(out, call{all[0].name[at+1:], append([]string{all[0].name[:at]}, all[0].args...)})
			}
		}
	}
	return out
}

// takes finds what the parameters of a law are if a claim in it says the same as another one.
// What is no parameter alone may differ, since the prover finds out whether it is equal.
func (l law) takes(claim, other call, at map[string]string) bool {
	if claim.name != other.name || len(claim.args) != len(other.args) {
		return false
	}
	for i, p := range claim.args {
		if p != "self" && !slices.ContainsFunc(l.params, func(q param) bool { return q.name == p }) {
			continue
		}
		if other.args[i] == "" || at[p] != "" && at[p] != other.args[i] {
			return false
		}
		at[p] = other.args[i]
	}
	return true
}

// fact is a claim that is known, or that calls of laws show.
type fact struct {
	call
	steps []string
}

// claim is the same for what says the same at one place.
func (t trouble) claim() string {
	by := ""
	if t.by != nil {
		by = t.by.key()
	}
	return fmt.Sprint(t.file, t.line, by, t.Message)
}

const (
	mostLooks  = 2    // for steps for one claim, as what helps with others may show more
	mostWays   = 3    // to show one claim
	mostLooked = 4000 // facts that are compared for one claim
	mostShown  = 4    // facts that calls add at once
	longest    = 12   // calls that build on each other
)

// filled gives an expression with what its names stand for.
func filled(text string, at map[string]string) string {
	sum, beside := len(split(text, " + ")) > 1, split(text, " + ")
	return regexp.MustCompile(`\.?[A-Za-z_]\w*`).ReplaceAllStringFunc(text, func(name string) string {
		is := at[name]
		if is == "" {
			return name
		}
		if len(split(is, " ")) > 1 && !(slices.Contains(beside, name) && (!sum || len(split(is, " ")) == 2*len(split(is, " + "))-1)) {
			return "(" + is + ")"
		}
		return is
	})
}

// end is a list from the end of another one on, or up to that of a third.
var end = regexp.MustCompile(`^(.+)\[len\((.+?)\):(?:len\((.+)\))?\]$`)

// whole gives lists that follow each other, of which one may go on where the one ahead of it
// ends, in fewer words.
func whole(text string) string {
	var out []string
	for _, next := range split(text, " + ") {
		if m := end.FindStringSubmatch(next); m != nil && len(out) > 0 {
			last := len(out) - 1
			to := m[3]
			if to == "" {
				to = m[1]
			}
			if out[last] == m[2] {
				out[last] = to
				continue
			}
			if had := end.FindStringSubmatch(out[last]); had != nil && had[1] == m[1] && had[3] == m[2] {
				out[last] = strings.TrimSuffix(out[last], "len("+had[3]+")]") + strings.TrimPrefix(next, m[1]+"[len("+m[2]+"):")
				continue
			}
		}
		out = append(out, next)
	}
	return strings.Join(out, " + ")
}

// ways gives the calls of laws that show a claim from facts, the likeliest first. Where no call
// does it alone, it builds on what others show.
func ways(laws []law, claim call, facts []fact) (out [][]string) {
	looked := 0
	starts := func(x call) bool { // where the claim does, which is more than to be of the same value
		return slices.ContainsFunc(claim.args[1:], func(a string) bool { return a != "" && slices.Contains(x.args[1:], a) })
	}
	var use func(l law, needs []call, at map[string]string, steps []string, then func(at map[string]string, steps []string))
	use = func(l law, needs []call, at map[string]string, steps []string, then func(at map[string]string, steps []string)) {
		if len(needs) == 0 {
			args := []string{}
			for _, p := range l.params {
				if at[p.name] == "" {
					return
				} else if p.name != "self" {
					args = append(args, at[p.name])
				}
			}
			if text := at["self"] + "." + l.name + "(" + strings.Join(args, ", ") + ")"; at["self"] != "" && !slices.Contains(steps, text) {
				then(at, append(slices.Clip(steps), text))
			}
			return
		}
		for _, f := range facts {
			if looked++; looked > mostLooked {
				return
			}
			if len(f.steps) > 0 && len(needs) < len(l.needs) {
				continue // one after the other is what a proof finds easiest
			}
			if with := maps.Clone(at); l.takes(needs[0], f.call, with) {
				use(l, needs[1:], with, append(slices.Clip(steps), f.steps...), then)
			}
		}
	}
	for range longest {
		var more []fact
		for _, l := range laws {
			for _, shows := range l.shows {
				if at := map[string]string{}; l.takes(shows, claim, at) {
					use(l, l.needs, at, nil, func(_ map[string]string, steps []string) {
						if len(out) < mostWays {
							out = append(out, steps)
						}
					})
				}
				if len(l.needs) == 0 {
					continue
				}
				use(l, l.needs, map[string]string{}, nil, func(at map[string]string, steps []string) {
					x := fact{call{shows.name, nil}, steps}
					for _, a := range shows.args {
						x.args = append(x.args, whole(filled(a, at)))
					}
					same := func(y fact) bool { return y.name == x.name && slices.Equal(y.args, x.args) }
					if shows.name == claim.name && starts(x.call) && len(more) < mostShown && !slices.ContainsFunc(facts, same) && !slices.ContainsFunc(more, same) {
						more = append(more, x)
					}
				})
			}
		}
		if len(out) > 0 || len(more) == 0 {
			break
		}
		facts = append(slices.Clip(facts), more...)
	}
	return out
}

// earlier is what a variable held ahead of a call.
var earlier = regexp.MustCompile(`\{(\w+) (\d+)\}`)

// steps gives calls of the laws of an interface that show a claim, with names for what
// variables held before.
func (a *adviser) steps(t trouble) (out []idea) {
	if !a.laws || len(t.Said) == 0 || a.looked[t.claim()] >= mostLooks {
		return nil
	}
	var facts []fact
	for _, x := range t.Said[1:] {
		if len(x.Args) > 0 && slices.Contains(x.Args[1:], x.Args[0]) {
			continue // what is true of a value and itself brings nobody further
		}
		facts = append(facts, fact{call{x.Name, x.Args}, nil})
	}
	s := a.source(t.file)
	at, ok := s.shown(t)
	if !ok {
		return nil
	}
	for _, calls := range ways(a.lawsOf(t.Said[0].At.File, t.Said[0].At.Line-1), call{t.Said[0].Name, t.Said[0].Args}, facts) {
		if places := a.kept(s, t, at, calls); places != nil {
			out = append(out, idea{places: places, steps: true})
		}
	}
	return out
}

// spot is where the steps for a claim stand.
type spot struct {
	in     []piece // the blocks around it, from the outermost one on
	line   int
	indent int
}

// shown finds where the steps for something that is not proved stand.
func (s *source) shown(t trouble) (at spot, ok bool) {
	in := s.around(t.line)
	last := len(in) - 1
	if strings.Contains(t.Message, "the invariant holds ") {
		if t.by == nil {
			last-- // which is the loop, and not the invariant in it
		} else {
			last = slices.IndexFunc(in, func(p piece) bool { return p.body == t.line && loops(p) })
		}
		if last < 1 || !loops(in[last]) {
			return at, false
		}
		if p := in[last]; strings.Contains(t.Message, " after an iteration") {
			return spot{in[:last+1], p.to, p.indent + 4}, true
		}
		return spot{in[:last], in[last].from, in[last].indent}, true
	}
	switch {
	case t.by != nil || last < 0:
		return at, false
	case last == 0: // the end of the function
		return spot{in, in[0].to, in[0].indent + 4}, true
	}
	return spot{in[:last], in[last].from, in[last].indent}, !branches(in[last])
}

func loops(p piece) bool {
	return strings.HasPrefix(p.head, "for ") || strings.HasPrefix(p.head, "while ")
}

// branches says that nothing can stand ahead of a piece, as it goes on with another one.
func branches(p piece) bool {
	return strings.HasPrefix(p.head, "case ") || strings.HasPrefix(p.head, "elif ") || p.head == "else:"
}

// kept gives the lines for some calls, and ahead of them those that keep what it says of values
// from before, or nil if there is no place for these.
func (a *adviser) kept(s *source, t trouble, at spot, calls []string) (out []place) {
	text := strings.Join(calls, "\n")
	code := strings.Join(s.lines[at.in[0].from:at.in[0].to], "\n")
	proof := func(line, indent int, says ...string) place {
		lead := strings.Repeat(" ", indent)
		if g, _ := signed(at.in[0].head); g.kind != "proof" && g.kind != "lemma" && !slices.ContainsFunc(at.in, func(p piece) bool { return p.head == "proof:" }) {
			says = append([]string{"proof:"}, says...)
			for i := range says[1:] {
				says[i+1] = "    " + says[i+1]
			}
		}
		return place{file: s.name, line: line, text: lead + strings.Join(says, "\n"+lead)}
	}
	names, keeps, indents := map[string]string{}, map[int][]string{}, map[int]int{}
	marks := earlier.FindAllStringSubmatch(text, -1)
	slices.SortStableFunc(marks, func(a, b []string) int { // the first one first
		x, _ := strconv.Atoi(a[2])
		y, _ := strconv.Atoi(b[2])
		return y - x
	})
	for _, m := range marks {
		if names[m[0]] != "" {
			continue
		}
		nth, _ := strconv.Atoi(m[2])
		if nth >= len(t.calls) || t.calls[nth] < 0 {
			return nil
		}
		around, i := s.around(t.calls[nth]), 0
		for i < len(around) && i < len(at.in) && around[i].from == at.in[i].from {
			i++
		}
		if i == 0 || i == len(around) || around[i].from >= at.line || branches(around[i]) {
			return nil
		}
		line := around[i].from
		name := a.named(value{at.in[0].from, line, s.name, m[1]}, code)
		if name == "" {
			return nil
		}
		names[m[0]] = name
		keeps[line], indents[line] = append(keeps[line], name+" = "+m[1]), around[i].indent
	}
	for _, line := range slices.Sorted(maps.Keys(keeps)) {
		out = append(out, proof(line, indents[line], keeps[line]...))
	}
	text = earlier.ReplaceAllStringFunc(text, func(x string) string { return names[x] })
	return append(out, proof(at.line, at.indent, strings.Split(text, "\n")...))
}

// value is what a variable holds ahead of a line of a function.
type value struct {
	of, line   int
	file, name string
}

// named gives a value the same name in all ideas, and no other value of the function that name.
func (a *adviser) named(v value, code string) string {
	if name := a.names[v]; name != "" && !names(code, name) {
		return name
	}
	likely := []string{"before", "between"}
	for x, name := range a.names {
		if x.of == v.of && x.file == v.file && x != v {
			if code += " " + name; x.line == v.line && x.name != core.EffectsName {
				likely = nil // that is for one value of each place
			}
		}
	}
	likely = append(likely, v.name+"Before", v.name+"Between", v.name+"Earlier")
	if v.name == core.EffectsName {
		likely = []string{"did", "done", "didBefore", "didBetween", "didEarlier"}
	}
	a.names[v] = unused(likely, code)
	return a.names[v]
}
