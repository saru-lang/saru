package advice

import (
	"maps"
	"path"
	"regexp"
	"slices"
	"strings"
)

// ideas gives what may repair something, the likeliest first.
func (a *adviser) ideas(t trouble) []idea {
	s := a.source(t.file)
	in := s.around(t.line)
	if len(in) == 0 {
		return nil
	}
	switch {
	case t.ofEnds():
		return a.ends(s, in, t)
	case t.Code == "unimplemented-spec":
		return a.proofs(s, in, t)
	case t.Code == "unread" && t.by == nil:
		return a.keeps(s, in, t)
	case t.Code == "unproved" || t.Code == "too-much":
		out := slices.Concat(a.checks(s, in, t), a.steps(t), a.keeps(s, in, t), a.requires(s, in, t), a.calls(s, in, t))
		if g, ok := signed(in[0].head); ok && t.Measure != "" && len(clauses(s, in[0], "decreases")) == 0 {
			out = append([]idea{{places: ahead(s.name, in[0].body, pad(in[0])+"decreases "+t.Measure), of: s.name + in[0].head}}, out...)
		} else if ok && g.kind == "lemma" && len(clauses(s, in[0], "decreases")) == 0 {
			out = append(a.ends(s, in[:1], t), out...) // it may take an induction
		}
		return out
	}
	return nil
}

// ahead is text ahead of one line.
func ahead(file string, line int, text string) []place { return []place{{file, line, text, false}} }

func pad(p piece) string { return strings.Repeat(" ", p.indent+4) }

var (
	compared = regexp.MustCompile(`^(.*?)(<=|<|>=|>|!=)(.*)$`)
	minus    = regexp.MustCompile(`^(\w+) (?:-|//) (.+)$`)
	plus     = regexp.MustCompile(`^(\w+) \+ (.+)$`)
)

// ends says how a loop or a function that calls itself may come to its end.
func (a *adviser) ends(s *source, in []piece, t trouble) (out []idea) {
	p := in[len(in)-1]
	put := func(text string) {
		out = append(out, idea{places: ahead(s.name, p.body, pad(p)+"decreases "+text), of: s.name + p.head})
	}
	if cond, ok := strings.CutPrefix(p.head, "while "); ok {
		var body strings.Builder
		for _, x := range s.within(p) {
			body.WriteString(strings.Join(s.lines[x.from:x.to], "\n") + "\n")
		}
		for _, part := range split(strings.TrimSuffix(cond, ":"), " and ") {
			m := compared.FindStringSubmatch(part)
			if m == nil {
				continue
			}
			low, high := strings.TrimSpace(m[1]), strings.TrimSpace(m[3])
			if m[2][0] == '>' || m[2] == "!=" {
				low, high = high, low
			}
			put(less(high, low))
		}
		for _, v := range changed(body.String()) {
			if names(cond, v) {
				put("len(" + v + ")")
			}
		}
		return out
	}
	p = in[0]
	g, ok := signed(p.head)
	if !ok {
		return nil
	}
	text := strings.Join(s.lines[p.body:p.to], "\n")
	bound := func(name string) (all []string) {
		for _, m := range regexp.MustCompile(`\b`+name+` (?:<|<=|==|>=) (\w+(?:\([\w.]+\))?)`).FindAllStringSubmatch(text, -1) {
			all = append(all, m[1])
		}
		for _, m := range regexp.MustCompile(`(\w+(?:\([\w.]+\))?) (?:<|<=|==|>=) `+name+`\b`).FindAllStringSubmatch(text, -1) {
			all = append(all, m[1])
		}
		return all
	}
	var likely, less2, rest []string
	for _, args := range callsOf(text, g.name) {
		for i, arg := range args {
			if i >= len(g.params) {
				break
			}
			q := g.params[i]
			if m := minus.FindStringSubmatch(arg); m != nil && m[1] == q.name {
				likely = append(likely, q.name)
			} else if m := plus.FindStringSubmatch(arg); m != nil && m[1] == q.name {
				for _, b := range bound(q.name) {
					if b != "0" {
						less2 = append(less2, less(b, q.name))
					}
				}
				for _, l := range g.params {
					if l.listed() {
						less2 = append(less2, "len("+l.name+") - "+q.name)
					}
				}
			} else if strings.HasPrefix(arg, q.name+"[") {
				likely = append(likely, "len("+q.name+")")
			}
		}
	}
	for _, q := range g.params {
		if q.kind == "int" {
			rest = append(rest, q.name)
		} else if strings.HasPrefix(q.kind, "List") {
			rest = append(rest, "len("+q.name+")")
		}
	}
	for _, x := range slices.Concat(likely, less2, rest) {
		put(x)
	}
	return out
}

func less(high, low string) string {
	if low == "0" {
		return high
	}
	if len(split(low, " + ")) > 1 || len(split(low, " - ")) > 1 {
		low = "(" + low + ")"
	}
	return high + " - " + low
}

// callsOf gives the arguments of each call of a function.
func callsOf(text, name string) (out [][]string) {
	for _, at := range regexp.MustCompile(`\b`+regexp.QuoteMeta(name)+`(?:\[[^\](]*\])?\(`).FindAllStringIndex(text, -1) {
		depth := 1
		for i := at[1]; i < len(text); i++ {
			if depth += deepens(text[i : i+1]); depth == 0 {
				out = append(out, split(strings.Join(strings.Fields(text[at[1]:i]), " "), ","))
				break
			}
		}
	}
	return out
}

var sets = regexp.MustCompile(`(?m)^ *(\w+)(?:\[[^\n]*\]|\.\w+)* (?:[-+*%&|^]|//|<<|>>)?= |^ *(?:_ = )?(\w+)\.(?:push|append|put|add|remove|pop|clear|truncate|insert)\(|\bmut (\w+)`)

// changed names the variables that code changes.
func changed(text string) (out []string) {
	for _, m := range sets.FindAllStringSubmatch(text, -1) {
		if n := m[1] + m[2] + m[3]; !slices.Contains(out, n) {
			out = append(out, n)
		}
	}
	return out
}

var (
	version  = regexp.MustCompile(`'?\d*@\d+`)
	each     = regexp.MustCompile(`^all\(\(#1 < 0 or (.+?) <= #1 or (.+)\) for #1\)$`)
	overList = regexp.MustCompile(`^for (\w+), (\w+) in (.+):$`)
	overOnes = regexp.MustCompile(`^for (\w+) in ([\w.]+):$`)
	overInts = regexp.MustCompile(`^for (\w+) in range\((.+)\):$`)
)

// written gives a goal as somebody would write it, or "" if it takes other words.
func written(goal string) string {
	goal = version.ReplaceAllString(goal, "")
	if m := each.FindStringSubmatch(goal); m != nil {
		goal = "all(" + strings.ReplaceAll(m[2], "#1", "k") + " for k in range(" + m[1] + "))"
	}
	if strings.ContainsAny(goal, "#…~'") || strings.Contains(goal, ": ") {
		return ""
	}
	if strings.HasPrefix(goal, "(") && strings.HasSuffix(goal, ")") && len(split(goal, " ")) == 1 {
		goal = goal[1 : len(goal)-1]
	}
	return goal
}

// clauses gives what the lines with a word say, such as ensure.
func clauses(s *source, p piece, word string) (out []string) {
	for _, x := range s.within(p) {
		if says, ok := strings.CutPrefix(x.head, word+" "); ok && x.body == x.to {
			out = append(out, says)
		}
	}
	return out
}

// promise finds what a spec declares under a name.
func (a *adviser) promise(file, name string) (*source, piece, bool) {
	s := a.source(path.Join(path.Dir(file), "spec.sa"))
	for i := 0; i < len(s.lines); {
		if blank(s.lines[i]) {
			i++
			continue
		}
		p := s.piece(i)
		if g, ok := signed(p.head); ok && g.name == name {
			return s, p, true
		}
		i = p.to
	}
	return nil, piece{}, false
}

// answers gives what is promised of the result of a function.
func (a *adviser) answers(s *source, p piece, g signature) (out []string) {
	out = clauses(s, p, "ensure")
	if in, q, ok := a.promise(s.name, g.name); ok && in.name != s.name {
		out = append(out, clauses(in, q, "ensure")...)
		var args []string
		for _, x := range g.params {
			args = append(args, x.name)
		}
		if body := in.within(q); len(body) > 0 {
			if says, ok := strings.CutPrefix(body[len(body)-1].head, "return "); ok {
				out = append(out, "result == "+g.name+"("+strings.Join(args, ", ")+")", "result == "+says)
			}
		}
	}
	return out
}

// keeps gives what the loops around or ahead of a line may keep to.
func (a *adviser) keeps(s *source, in []piece, t trouble) (out []idea) {
	g, ok := signed(in[0].head)
	if !ok {
		return nil
	}
	all, values := s.all(in[0]), a.constants(s.name)
	valued := func(says string) string {
		for _, name := range slices.Sorted(maps.Keys(values)) {
			says = replaced(says, name, values[name])
		}
		return says
	}
	code := strings.Join(s.lines[in[0].body:in[0].to], "\n")
	goal := written(t.Raw)
	for _, p := range all {
		list, ints := overList.FindStringSubmatch(p.head), overInts.FindStringSubmatch(p.head)
		if p.from > t.line || list == nil && ints == nil && !strings.HasPrefix(p.head, "while ") && !strings.HasPrefix(p.head, "for ") {
			continue
		}
		if m := overOnes.FindStringSubmatch(p.head); m != nil {
			i := unused([]string{"i", "at", "place"}, code)
			if p.body == p.from+1 && i != "" { // only with a place can it say what is done
				head := strings.Repeat(" ", p.indent) + "for " + i + ", " + m[1] + " in " + m[2] + ":"
				out = append(out, idea{places: []place{{s.name, p.from, head, true}}})
				list = []string{"", i, m[1], m[2]}
			}
		}
		vars := changed(strings.Join(s.lines[p.body:p.to], "\n"))
		seen, starts := []string{}, []string{} // the numbers that begin at 0
		for _, v := range vars {
			if regexp.MustCompile(`(?m)^ *mut ` + v + `(?:: int)? = 0$`).MatchString(code) {
				starts = append(starts, v)
			}
		}
		put := func(says string) {
			if says != "" && !slices.Contains(seen, says) {
				seen = append(seen, says)
				out = append(out, idea{places: ahead(s.name, p.body, pad(p)+"invariant "+says)})
			}
		}
		if goal != "" && slices.ContainsFunc(vars, func(v string) bool { return names(goal, v) }) {
			put(renamed(goal, "k", code))
		}
		index, end := "", ""
		if list != nil {
			index, end = list[1], "len("+list[3]+")"
		} else if ints != nil {
			index, end = ints[1], ints[2]
			if parts := split(end, ","); len(parts) == 2 {
				end = parts[1]
			}
		}
		soFar := func(says string) string {
			if index == "" || index == "_" {
				return says
			}
			says = renamed(says, index, code)
			if end != "" {
				says = strings.ReplaceAll(says, end, index)
			}
			if known := valued(end); known != end {
				says = strings.ReplaceAll(says, known, index)
			}
			if of, ok := strings.CutPrefix(end, "len("); ok {
				of = strings.TrimSuffix(of, ")")
				return replaced(says, of, of+"[:"+index+"]")
			}
			return says
		}
		if goal != "" {
			if says := soFar(goal); says != goal && slices.ContainsFunc(vars, func(v string) bool { return names(says, v) }) {
				put(says)
			}
			for _, v := range vars {
				put(rest(goal, v, starts, g.params))
			}
		}
		// What one loop keeps to, one within it or around it may have to keep to as well.
		for _, q := range all {
			if q.from != p.from && (p.from < q.from && q.from < p.to || q.from < p.from && p.from < q.to) {
				for _, says := range clauses(s, q, "invariant") {
					if slices.ContainsFunc(vars, func(v string) bool { return names(says, v) }) {
						put(says)
					}
				}
			}
		}
		for _, says := range a.answers(s, in[0], g) {
			// What is promised unless it goes wrong is true of what is done so far.
			if ways := split(says, " or "); a.laws && len(ways) > 1 {
				ways = slices.DeleteFunc(ways, func(way string) bool { return names(way, "result") })
				if way := strings.Join(ways, " or "); slices.ContainsFunc(g.params, func(p param) bool { return p.mode == "mut" && strings.Contains(code, p.name+".") && names(way, p.name) }) {
					if end != "" && index != "" && index != "_" {
						way = strings.ReplaceAll(way, end, index)
					}
					put(way)
				}
			}
			for _, m := range regexp.MustCompile(`(?m)^ *return (.+)$`).FindAllStringSubmatch(code, -1) {
				if x := replaced(says, "result", m[1]); slices.ContainsFunc(vars, func(v string) bool { return names(m[1], v) }) {
					put(soFar(x))
					for _, part := range split(x, " and ") {
						put(soFar(part))
						put(part)
						put(rest(part, m[1], starts, g.params))
						if sides := split(part, " == "); len(sides) == 2 && index != "" && index != "_" && regexp.MustCompile(`(?m)^ *mut `+regexp.QuoteMeta(m[1])+`: List\[.*\] = \[\]$`).MatchString(code) {
							put(m[1] + " == " + sides[1] + "[:" + index + "]")
						}
					}
				}
				// A loop that has not found an answer knows that there is none so far.
				if sides := split(says, "result == "); len(sides) == 2 && index != "" && index != "_" {
					if m[1] == "false" {
						put("not (" + soFar(bare(sides[1])) + ")")
					} else if m[1] == "true" {
						put(soFar(bare(sides[1])))
					}
				}
			}
			if !names(says, "result") && slices.ContainsFunc(vars, func(v string) bool { return names(says, v) }) {
				put(soFar(says))
			}
		}
		for _, v := range vars {
			made := regexp.MustCompile(`(?m)^ *mut ` + v + `(?:: ([^=]+))? = (.+)$`).FindStringSubmatch(code)
			q := slices.IndexFunc(g.params, func(x param) bool { return x.name == v })
			switch {
			case q >= 0 && (g.params[q].listed()):
				put("len(" + v + ") == len(old(" + v + "))")
				if index != "" && index != "_" {
					put("all(" + v + "[k] == old(" + v + ")[k] for k in range(" + index + ", len(" + v + ")))")
				}
			case made != nil && slices.ContainsFunc(g.params, func(x param) bool { return x.name == made[2] }):
				// What is left has the same answer as all of it.
				for _, says := range a.answers(s, in[0], g) {
					for _, f := range parts(says) {
						if i := slices.Index(f.args, made[2]); i >= 0 {
							args := slices.Clone(f.args)
							args[i] = v
							put(f.name + "(" + strings.Join(args, ", ") + ") == " + f.name + "(" + strings.Join(f.args, ", ") + ")")
						}
					}
				}
				put(made[2] + " <= " + v)
			case made == nil:
			case strings.HasPrefix(made[1], "List") || strings.HasPrefix(made[2], "[") || strings.Contains(made[2], "List["):
				if made[2] == "[]" && index != "" && index != "_" {
					put("len(" + v + ") == " + index)
				} else if made[2] != "[]" {
					put("len(" + v + ") == len(" + made[2] + ")")
				}
			case regexp.MustCompile(`^\d+$`).MatchString(made[2]):
				put(made[2] + " <= " + v)
				if cond, ok := strings.CutPrefix(p.head, "while "); ok {
					for _, part := range split(strings.TrimSuffix(cond, ":"), " and ") {
						if m := compared.FindStringSubmatch(part); m != nil && strings.TrimSpace(m[1]) == v && m[2] == "<" {
							put(v + " <= " + strings.TrimSpace(m[3]))
						}
					}
				}
			}
		}
	}
	return out
}

// unused gives the first name that code does not have, or "".
func unused(of []string, code string) string {
	for _, name := range of {
		if !names(code, name) {
			return name
		}
	}
	return ""
}

// renamed gives what all and sums go over another name than that of a variable in use.
func renamed(says, name, code string) string {
	if !regexp.MustCompile(`\bfor `+name+` in `).MatchString(says) || !names(code, name) {
		return says
	}
	if other := unused([]string{"k", "q", "p", "at", "n"}, code+says); other != "" {
		return regexp.MustCompile(`\b`+name+`\b`).ReplaceAllString(says, other)
	}
	return says
}

// rest says of a value that is put together from left to right that it is all of it, together
// with what is left from a place on.
func rest(says, value string, places []string, params []param) string {
	sides := split(says, " == ")
	if len(sides) != 2 || len(places) == 0 {
		return ""
	}
	if bare(sides[1]) == value {
		sides[0], sides[1] = sides[1], sides[0]
	}
	all := bare(sides[1])
	if bare(sides[0]) != value || len(parts(all)) == 0 || parts(all)[0].name == "len" || !strings.HasSuffix(all, ")") {
		return ""
	}
	of, left := parts(all)[0], ""
	for _, at := range places {
		if i := slices.Index(of.args, "0"); i >= 0 {
			args := slices.Clone(of.args)
			args[i] = at
			left = of.name + "(" + strings.Join(args, ", ") + ")"
		} else if len(of.args) > 0 && slices.ContainsFunc(params, func(p param) bool { return p.name == of.args[0] && p.listed() }) {
			left = of.name + "(" + strings.Join(append([]string{of.args[0] + "[" + at + ":]"}, of.args[1:]...), ", ") + ")"
		}
	}
	if left == "" {
		return ""
	}
	return value + " + " + left + " == " + all
}

// constants gives the numbers that have names in the files beside one.
func (a *adviser) constants(file string) map[string]string {
	out := map[string]string{}
	for _, name := range slices.Sorted(maps.Keys(a.files)) {
		text := a.files[name]
		if path.Dir(name) == path.Dir(file) {
			for _, m := range regexp.MustCompile(`(?m)^(?:pub )?(?:const )?(\w+) = (\d[\d_]*)$`).FindAllStringSubmatch(text, -1) {
				out[m[1]] = strings.ReplaceAll(m[2], "_", "")
			}
		}
	}
	return out
}

// claimsItself says that a goal is what a function says of its answer or of its own steps, and no
// need of something that it calls. Whoever calls it could not know that either, unless an assert
// speaks of nothing but the numbers and lengths that are given.
func claimsItself(message, kind, goal string) bool {
	if strings.Contains(message, " the assertion holds") {
		return kind != "fn" || slices.ContainsFunc(applied.FindAllString(goal, -1), func(f string) bool { return f != "len(" })
	}
	return slices.ContainsFunc([]string{"a promise of ", "a check of def ", "a check of spec ", "the invariant holds after"},
		func(what string) bool { return strings.Contains(message, "that "+what) })
}

var applied = regexp.MustCompile(`[\w.]+\(`)

// requires gives what a function of the code itself may ask of whoever calls it.
func (a *adviser) requires(s *source, in []piece, t trouble) (out []idea) {
	if x := a.lacks[unit{s.name, in[0].from}]; x != nil {
		if of := a.source(x.File).around(x.Line - 1); len(of) > 0 {
			return []idea{{places: ahead(x.File, of[0].body, pad(of[0])+x.Text)}}
		}
		return nil
	}
	g, ok := signed(in[0].head)
	if !ok || g.kind != "fn" && g.kind != "lemma" {
		return nil
	}
	own := claimsItself(t.Message, g.kind, t.Raw) // to ask for that itself would say nothing
	put := func(says string) {
		out = append(out, idea{places: ahead(s.name, in[0].body, pad(in[0])+"require "+says)})
	}
	free := func(says string) bool {
		return !slices.ContainsFunc(word.FindAllString(says, -1), func(w string) bool {
			return !slices.ContainsFunc(g.params, func(p param) bool { return p.name == w }) && !strings.Contains(says, w+"(") &&
				!strings.Contains(says, w+".") && !strings.Contains(says, "."+w) && !slices.Contains([]string{"and", "or", "not", "in", "for", "k", "range", "is", "old", "true", "false", "True", "False"}, w)
		})
	}
	goal := written(t.Raw)
	if goal != "" && !own && !strings.Contains(t.Raw, "@") && free(goal) {
		put(goal)
	}
	// An index goes over one list and reads another.
	if m := regexp.MustCompile(`^(\w+) < len\((\w+)\)$`).FindStringSubmatch(goal); m != nil && free("len("+m[2]+")") {
		for _, q := range g.params {
			if q.name != m[2] && (q.listed()) {
				put("len(" + q.name + ") == len(" + m[2] + ")")
			}
		}
	}
	// Where it is the number of a round, the last one tells.
	if sides := split(goal, " < "); len(sides) == 2 {
		for _, p := range in {
			if m := overInts.FindStringSubmatch(p.head); m != nil && names(sides[0], m[1]) {
				ends := split(m[2], ",")
				last := replaced(sides[0], m[1], ends[len(ends)-1])
				if last = last + " <= " + sides[1]; free(last) {
					put(last)
				}
			}
		}
	}
	text := strings.Join(s.lines[in[0].from:in[0].to], "\n")
	for _, m := range regexp.MustCompile(`\[(\w+):(\w+)(?: [+] 1)?\]`).FindAllStringSubmatch(text, -1) {
		if free(m[1]) && free(m[2]) && m[1] != m[2] && word.MatchString(m[2]) {
			put(m[1] + " <= " + m[2])
		}
	}
	for _, n := range g.params {
		if n.kind != "int" {
			continue
		}
		put("0 <= " + n.name)
		for _, q := range g.params {
			if !q.listed() {
				continue
			}
			for _, m := range regexp.MustCompile(`\b`+q.name+`\[([^\[\]]+)\]`).FindAllStringSubmatch(text, -1) {
				ends := split(m[1], ":")
				for _, end := range ends {
					if !names(end, n.name) || !free(end) {
						continue
					}
					if len(ends) == 1 {
						put(end + " < len(" + q.name + ")")
					} else {
						put(end + " <= len(" + q.name + ")")
					}
				}
			}
		}
	}
	return out
}

// lemmas gives the lemmas and laws that stand beside a file.
func (a *adviser) lemmas(file string) (out []signature) {
	for _, name := range slices.Sorted(maps.Keys(a.files)) {
		if path.Dir(name) != path.Dir(file) || path.Ext(name) != ".sa" {
			continue
		}
		s := a.source(name)
		for _, p := range s.tops() {
			if g, ok := signed(p.head); ok && (g.kind == "lemma" || g.kind == "law" || g.kind == "proof") {
				g.ends = len(clauses(s, p, "decreases")) > 0
				g.says, g.calls = strings.Join(clauses(s, p, "ensure"), " and "), called(strings.Join(s.lines[p.body:p.to], "\n"))
				out = append(out, g)
			}
		}
	}
	slices.SortStableFunc(out, func(a, b signature) int { return strings.Compare(a.name, b.name) })
	return out
}

func (s *source) tops() (out []piece) {
	for i := 0; i < len(s.lines); {
		if blank(s.lines[i]) {
			i++
			continue
		}
		p := s.piece(i)
		out = append(out, p)
		i = p.to
	}
	return out
}

// called names what a text calls.
func called(text string) (out []string) {
	for _, m := range regexp.MustCompile(`([\w.]+)\(`).FindAllStringSubmatch(text, -1) {
		if !slices.Contains(out, m[1]) {
			out = append(out, m[1])
		}
	}
	return out
}

const mostCalls = 4 // of one lemma

// uses gives calls of the lemmas beside a file that a proof with some parameters may need.
// The likeliest say something of the same functions as the claim.
func (a *adviser) uses(file, by, claim string, has []param) (out []string) {
	all := a.lemmas(file)
	leads := map[string]bool{by: true} // to what the calls stand in
	for again := true; again; {
		again = false
		for _, g := range all {
			if !leads[g.name] && slices.ContainsFunc(g.calls, func(n string) bool { return leads[n] }) {
				leads[g.name], again = true, true
			}
		}
	}
	about := parts(claim)
	of := func(f call) bool {
		return !slices.Contains([]string{"len", "all", "any", "range", "sum"}, f.name) && slices.ContainsFunc(about, func(x call) bool { return alike(x.name, f.name) })
	}
	shared := func(g signature) (n int) {
		for _, f := range parts(g.says) {
			if of(f) {
				n++
			}
		}
		return n
	}
	slices.SortStableFunc(all, func(a, b signature) int { return shared(b) - shared(a) })
	for _, g := range all {
		if leads[g.name] && (g.name != by || !g.ends) || g.kind == "proof" || shared(g) == 0 {
			continue
		}
		n := len(out)
		put := func(at map[string]string) {
			for _, args := range g.filled(at, has) {
				if x := g.name + "(" + strings.Join(args, ", ") + ")"; !slices.Contains(out, x) && len(out)-n < mostCalls {
					out = append(out, x)
				}
			}
		}
		if g.name == by {
			for _, args := range g.smaller() {
				out = append(out, g.name+"("+strings.Join(args, ", ")+")")
			}
			continue
		}
		for _, f := range parts(g.says) {
			for _, x := range about {
				at := map[string]string{}
				if of(f) && alike(f.name, x.name) && matches(f.name+"("+strings.Join(f.args, ", ")+")", f.name+"("+strings.Join(x.args, ", ")+")", g.params, at) {
					put(at)
				}
			}
		}
		put(nil)
	}
	return out
}

// smaller gives the arguments of a call of a lemma in its own proof.
func (g signature) smaller() (out [][]string) {
	for i, p := range g.params {
		less := ""
		switch {
		case p.kind == "int":
			less = p.name + " - 1"
		case p.listed():
			less = p.name + "[1:]"
		default:
			continue
		}
		var args []string
		for k, q := range g.params {
			if k == i {
				args = append(args, less)
			} else {
				args = append(args, q.name)
			}
		}
		out = append(out, args)
	}
	return out
}

// filled gives arguments for a lemma of which some are known.
func (g signature) filled(known map[string]string, has []param) [][]string {
	ways := [][]string{nil}
	for _, p := range g.params {
		var fits []string
		if x := known[p.name]; x != "" {
			fits = []string{x}
		} else {
			for _, h := range has {
				if h.name == p.name && h.kind == p.kind {
					fits = append([]string{h.name}, fits...)
				} else if h.kind == p.kind {
					fits = append(fits, h.name)
				}
			}
			if p.kind == "int" {
				for _, h := range has {
					if h.listed() {
						fits = append(fits, "len("+h.name+")")
					}
				}
				fits = append(fits, "0")
			}
		}
		var more [][]string
		for _, w := range ways {
			for _, f := range fits {
				if len(more) < mostCalls {
					more = append(more, append(slices.Clone(w), f))
				}
			}
		}
		ways = more
	}
	return ways
}

// calls gives calls of lemmas ahead of a claim.
func (a *adviser) calls(s *source, in []piece, t trouble) (out []idea) {
	g, ok := signed(in[0].head)
	if !ok {
		return nil
	}
	at, proof := in[len(in)-1], g.kind == "proof" || g.kind == "lemma"
	for _, p := range in {
		proof = proof || p.head == "proof:"
	}
	line := at.from
	if len(in) == 1 { // a promise as a whole, which the end of the body has to show
		line = in[0].to
		at.indent = in[0].indent + 4
		if !proof {
			return nil
		}
	}
	lead := strings.Repeat(" ", at.indent)
	known := "len True False true false " + strings.Join(s.lines[in[0].from:at.to], "\n")
	for _, call := range a.uses(s.name, g.name, a.claim(s, at, t), g.params) {
		if slices.ContainsFunc(word.FindAllString(call[strings.IndexByte(call, '(')+1:], -1), func(w string) bool { return !names(known, w) }) {
			continue
		}
		text := lead + call
		if !proof {
			text = lead + "proof:\n" + lead + "    " + call
		}
		out = append(out, idea{places: ahead(s.name, line, text)})
	}
	return out
}

// claim gives what is said around something that is not proved, in the words of the code.
func (a *adviser) claim(s *source, at piece, t trouble) string {
	goal := version.ReplaceAllString(t.Raw, "")
	return goal + " " + strings.Join(s.lines[max(at.from-3, 0):at.body], " ")
}

// proofs gives the proof of a law that has none.
func (a *adviser) proofs(s *source, in []piece, t trouble) (out []idea) {
	g, ok := signed(in[0].head)
	if !ok || g.kind != "law" {
		return nil
	}
	file := ""
	for _, name := range slices.Sorted(maps.Keys(a.files)) {
		if path.Dir(name) == path.Dir(s.name) && path.Ext(name) == ".sa" && path.Base(name) != "spec.sa" && (file == "" || name < file) {
			file = name
		}
	}
	if file == "" {
		return nil
	}
	head := regexp.MustCompile(`^(pub )?law `).ReplaceAllString(strings.Join(s.lines[in[0].from:in[0].body], "\n"), "proof ")
	put := func(body string) {
		end := len(a.source(file).lines)
		out = append(out, idea{places: ahead(file, end, "\n"+head+"\n    "+body), of: "proof " + g.name})
	}
	put("pass")
	for _, call := range a.uses(file, g.name, strings.Join(clauses(s, in[0], "ensure"), " "), g.params) {
		put(call)
	}
	return out
}
