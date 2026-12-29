package frontend

import (
	"maps"
	"regexp"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// How much of a function, a lemma or a proof with a mistake others can still go by.
const (
	noCode    = iota + 1 // all but its code, which nothing in spec.sa says
	noMeaning            // what it promises
	nothingOf            // nothing, so it is taken for not there
)

// mostRounds is how often a package is read to find who needs what has a mistake.
const mostRounds = 30

// Others gives the program without the functions, lemmas and proofs that have one of these
// mistakes. Others may still go by what these promise, and one that needs more of them is left out
// as well. The program is there to prove what is left and not to be run or believed, as something
// in the package is wrong. It is nil where a mistake is elsewhere, such as in a type.
func (b *Broken) Others(wrong []*core.Diagnostic) *core.Program {
	root, read, proofs := b.root, b.found, map[string]bool{}
	s := &mistakes{clear: map[string]bool{}, meant: map[core.Pos]bool{}, files: root.Files, unused: map[string][]*core.Diagnostic{}, without: map[core.Pos]int{}, asMeant: read.asMeant}
	for range mostRounds {
		had := maps.Clone(s.without)
		for _, d := range wrong {
			if _, own := root.Files[d.Pos.File]; !own {
				return nil
			}
			if read.clear[d.Error()] {
				continue // it is read as it was meant
			}
			f := read.functionAt(d.Pos)
			if f == nil {
				if d.Code == unimplemented || slices.ContainsFunc(read.unread, func(o *core.Diagnostic) bool { return o.Pos == d.Pos }) {
					continue // there is no code, or it is not there at all
				}
				return nil
			}
			// It may have several mistakes, and each reading leaves out more of it only once.
			switch had[f.at] {
			case nothingOf:
				return nil
			case 0:
				if d.Code != unimplemented {
					s.without[f.at] = noMeaning
				} else if s.without[f.at] == 0 {
					s.without[f.at] = noCode
				}
			default:
				s.without[f.at] = nothingOf
			}
		}
		s.left, s.lost = nil, nil
		prog, trying, bad := load(root, b.lib, proofs, s, b.among)
		if bad == nil {
			return prog
		}
		wrong = nil
		if trying != "" {
			proofs[trying] = true
			continue
		}
		wrong = append(wrong, bad)
		if of := unknown.FindStringSubmatch(bad.Message); of != nil {
			wrong = append(wrong, read.speaking(of[1]+of[2], bad.Pos, s.without)...)
		}
	}
	return nil
}

// function is one that a package declares.
type function struct {
	name string
	at   core.Pos
}

// functionAt gives the function, lemma or proof that a place is in.
func (s *mistakes) functionAt(at core.Pos) (in *function) {
	for i, f := range s.functions {
		if f.at.File == at.File && f.at.Line <= at.Line && (in == nil || f.at.Line > in.at.Line) && s.sameDeclaration(f.at, at) {
			in = &s.functions[i]
		}
	}
	return
}

// leftAside is the code of a mistake that comes from one in what is spoken of.
const leftAside = "left-out"

var unknown = regexp.MustCompile(`^(?:what (\S+) gives is not known|there is no \w+ named (\S+))`)

// speaking finds the functions, lemmas and proofs that call one by its name, but for that of a
// mistake and those that are left out already. So one reading is enough for all of them.
func (s *mistakes) speaking(name string, but core.Pos, without map[core.Pos]int) (out []*core.Diagnostic) {
	if s.functionAt(but) == nil {
		return nil
	}
	call := regexp.MustCompile(`(^|\W)` + regexp.QuoteMeta(name) + `\(`)
	seen := map[core.Pos]bool{s.functionAt(but).at: true}
	for file, text := range s.files {
		for i, line := range strings.Split(text, "\n") {
			if !call.MatchString(line) {
				continue
			}
			if f := s.functionAt(core.Pos{File: file, Line: i + 1}); f != nil && f.name != name && without[f.at] == 0 && !seen[f.at] {
				seen[f.at] = true
				out = append(out, &core.Diagnostic{Pos: f.at, Code: leftAside})
			}
		}
	}
	return
}
