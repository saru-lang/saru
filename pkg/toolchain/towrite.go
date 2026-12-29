package toolchain

import (
	"fmt"
	"maps"
	"path"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/advice"
	"github.com/saru-lang/saru/pkg/cache"
	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/verify"
	"github.com/saru-lang/saru/std"
)

// ToWrite is something that spec.sa asks for and that is not written yet.
type ToWrite struct {
	Name string   `json:"name"`
	Pos  core.Pos `json:"position"`
	Why  string   `json:"why"`
	// head begins the proof of a law of an interface.
	head string
}

const (
	specFile = "spec.sa"

	// unimplemented is the code of what says that a promise has no code or proof.
	unimplemented = "unimplemented-spec"
)

// mostStandIns is how often a package is read with stand-ins. What a type lacks comes first, and
// then what the functions of its values lack, so it takes few.
const mostStandIns = 6

// stillNeeds says all that spec.sa needs and that is not there yet, and how that begins. It puts a
// stand-in in the place of what is missing, so that the rest is judged as if that were written.
// comes has what is wrong only as long as it is not.
func stillNeeds(root *frontend.Package, wrong []*core.Diagnostic) (out []ToWrite, begins string, comes []*core.Diagnostic, err error) {
	if !slices.ContainsFunc(wrong, func(d *core.Diagnostic) bool { return d.Code == unimplemented || path.Base(d.Pos.File) == specFile }) {
		return nil, "", nil, nil
	}
	n := &needed{root: root, now: *root, found: map[place]*frontend.ToWrite{}, parts: map[string][]*advice.Part{}, asked: map[string]bool{}, wants: map[string]map[string]bool{}}
	for range mostStandIns {
		if n.last = frontend.StillNeeds(&n.now, std.Module); !n.learns() {
			break
		}
	}
	// What is wrong with a promise in any case is no reason to write an impl.
	always := func(d *core.Diagnostic) bool {
		return slices.ContainsFunc(n.last.Wrong, func(o *core.Diagnostic) bool { return o.Pos == d.Pos && o.Message == d.Message })
	}
	for i, d := range wrong {
		if w := n.at(d); w != nil && !always(d) { // code calls it, which a check says of the line alone
			d = &core.Diagnostic{Pos: w.Pos, Code: unimplemented, Message: fmt.Sprintf("%s needs an impl with a body, because code cannot run what its promise says in line %d: %s", w.Name, w.Line, d.Message)}
			wrong[i] = d
		}
		if w := n.found[place{Pos: d.Pos}]; w != nil && d.Code == unimplemented {
			if strings.HasPrefix(w.Why, cannotRun+frontend.OfAllNumbers) {
				wrong[i] = n.called(w)
				continue
			}
			n.asked[w.Name] = true
		}
		if d.Code == "private" && strings.Contains(d.Message, hasToKnow) && !always(d) {
			comes = append(comes, d)
		}
	}
	for _, d := range n.last.Wrong {
		if w := n.at(d); w != nil {
			n.parts[w.Pos.File] = slices.DeleteFunc(n.parts[w.Pos.File], func(p *advice.Part) bool { return p.At == w.Pos })
		}
	}
	if len(n.parts) == 0 {
		return nil, "", nil, nil
	}
	if err := n.proves(); err != nil {
		return nil, "", nil, err
	}
	out, begins = n.said()
	return out, begins, comes, nil
}

// eachProof puts in the place of what says that a type lacks the proof of a law of its interface
// one for each such proof that is to be written, and how it begins.
func eachProof(wrong []*core.Diagnostic, needed []ToWrite) (out []*core.Diagnostic) {
	for _, d := range wrong {
		had := len(out)
		for _, w := range needed {
			if _, name, _ := strings.Cut(w.Name, "."); w.head != "" && w.Pos == d.Pos && d.Code == "missing-method" && strings.Contains(d.Message, " needs proof ") {
				out = append(out, &core.Diagnostic{Pos: d.Pos, Code: d.Code, Message: d.Message[:strings.Index(d.Message, " needs proof ")] + " needs proof " + name, Write: w.head + ":"})
			}
		}
		if len(out) == had {
			out = append(out, d)
		}
	}
	return out
}

// place is where a spec asks for something. A type that implements an interface asks for the proof
// of each law of it at one place, so these have their names too.
type place struct {
	core.Pos
	proof string
}

func spotOf(w *frontend.ToWrite) place {
	if w.Head == "" {
		return place{Pos: w.Pos}
	}
	return place{w.Pos, w.Name}
}

func of(p *advice.Part) place {
	if p.Head == "" {
		return place{Pos: p.At}
	}
	return place{p.At, p.Name}
}

// needed is what the specs of a package need, as far as it is found.
type needed struct {
	root *frontend.Package
	now  frontend.Package // with stand-ins for all that
	last *frontend.Needs
	// asked names the functions that code calls already.
	asked map[string]bool
	// found has it by its place in a spec, and parts by the file with the spec.
	found map[place]*frontend.ToWrite
	parts map[string][]*advice.Part
	// wants has what wanted gives, by the file with the spec.
	wants map[string]map[string]bool
}

// at gives the function that code cannot run because of a mistake.
func (n *needed) at(d *core.Diagnostic) *frontend.ToWrite {
	for _, w := range n.found {
		if w.Pos.File == d.Pos.File && w.Line == d.Pos.Line && d.Code != unimplemented && w.Why == cannotRun+d.Message {
			return w
		}
	}
	return nil
}

// called says of a function that speaks of all numbers where code calls it, which nobody can mend by
// writing an impl.
func (n *needed) called(w *frontend.ToWrite) *core.Diagnostic {
	at, by := advice.CodeCalls(n.root.Files, w.Pos.File, w.Name)
	if at.Line == 0 {
		at, by = w.Pos, w.Name
	}
	if by != w.Name {
		by += " leads to " + w.Name + ", which"
	}
	return &core.Diagnostic{Pos: at, Code: "ghost", Message: fmt.Sprintf("%s speaks of all numbers there are in line %d of %s, so only promises and proofs can call it, and code does here; let code go over a list or a range", by, w.Line, path.Base(w.Pos.File))}
}

const (
	cannotRun = "cannot run: "
	// hasToKnow is in the mistake that a type is hidden whose values others see. An impl of the type
	// that begins with pub settles it.
	hasToKnow = " has to know "
)

// learns takes what the last reading has found, and says whether it was anything new.
func (n *needed) learns() (more bool) {
	for _, w := range n.last.Write {
		if path.Base(w.Pos.File) != specFile {
			continue
		}
		had := n.found[spotOf(w)]
		if had == nil {
			had, more = w, true
			n.found[spotOf(w)] = w
			n.parts[w.Pos.File] = append(n.parts[w.Pos.File], &advice.Part{Name: w.Name, At: w.Pos, Type: w.Type, Head: w.Head})
		}
		if w.Line > 0 && (had == w || had.Line == 0) {
			had.Line, had.Why = w.Line, cannotRun+w.Why
		}
		if len(w.Marks) > 0 {
			for _, p := range n.parts[w.Pos.File] {
				if p.At == w.Pos {
					p.Marks, p.Shows = w.Marks, w.Shows
				}
			}
		}
	}
	for _, d := range n.last.Wrong {
		for _, p := range n.parts[path.Join(path.Dir(d.Pos.File), specFile)] {
			if d.Code == "private" && !p.Opens && strings.Contains(d.Message, hasToKnow+p.Name+",") {
				p.Opens, more = true, true
			}
		}
	}
	if more {
		n.now.Files = maps.Clone(n.root.Files)
		for file, parts := range n.parts {
			n.now.Files[path.Join(path.Dir(file), frontend.StandIns)] = advice.Block(n.root.Files, parts, func(head string) string {
				if strings.Contains(head, "->") {
					return "return 0"
				}
				return "pass"
			}, func(of string) []string { return []string{"represents self.held", "held: " + of} })
		}
	}
	return more
}

// said gives what is needed in the order of the specs. A function that no code would call is not.
func (n *needed) said() (out []ToWrite, begins string) {
	var blocks []string
	for _, file := range slices.Sorted(maps.Keys(n.parts)) {
		wanted := n.wanted(file)
		parts := slices.DeleteFunc(slices.Clone(n.parts[file]), func(p *advice.Part) bool { return n.found[of(p)].Line > 0 && !wanted[p.Name] })
		slices.SortStableFunc(parts, func(a, b *advice.Part) int { return a.At.Line - b.At.Line })
		for _, p := range parts {
			w := n.found[of(p)]
			why := w.Why
			if w.Line > 0 {
				why = fmt.Sprintf("line %d %s", w.Line, w.Why)
			}
			out = append(out, ToWrite{w.Name, w.Pos, why, w.Head})
		}
		nothing := func(string) []string { return nil }
		blocks = append(blocks, advice.Block(n.root.Files, parts, func(string) string { return "" }, nothing))
	}
	return out, strings.Join(blocks, "\n\n")
}

// proves tries to prove the functions that code would call as spec.sa has them, and notes those
// that it does not see to run for all that their require lets in. Such a one reads a part of a list
// that a promise may read, and code may not, or computes a number that has no room.
func (n *needed) proves() error {
	if n.last.Program == nil {
		return nil
	}
	at := map[core.Pos]bool{}
	for pos, name := range n.last.Code {
		if n.found[place{Pos: pos}] == nil && !n.last.Has[path.Dir(pos.File)][name] && n.wanted(pos.File)[name] {
			at[pos] = true
		}
	}
	if len(at) == 0 {
		return nil
	}
	kept, err := cache.Dir()
	if err != nil {
		return err
	}
	report, err := verify.Verify(n.last.Program, verify.Options{
		Proofs: cache.Proofs(kept), StdProved: true, Among: func(p core.Pos) bool { return at[p] },
	})
	if err != nil {
		return err
	}
	for _, d := range report.Failures {
		f := n.last.Program.Fn(d.Function)
		if f == nil || !at[f.Pos] || n.found[place{Pos: f.Pos}] != nil {
			continue
		}
		if says, ok := strings.CutPrefix(d.Message, "cannot prove that "); ok {
			if strings.HasPrefix(says, "the precondition of ") {
				says += " holds"
			}
			w := &frontend.ToWrite{Name: n.last.Code[f.Pos], Pos: f.Pos, Line: d.Pos.Line, Why: "runs only if " + says}
			n.found[place{Pos: f.Pos}] = w
			n.parts[f.Pos.File] = append(n.parts[f.Pos.File], &advice.Part{Name: w.Name, At: w.Pos})
		}
	}
	return nil
}

// wanted names the functions of a spec that code calls once it is written.
func (n *needed) wanted(spec string) map[string]bool {
	if n.wants[spec] == nil {
		n.wants[spec] = advice.Wanted(n.root.Files, spec, n.last.Has[path.Dir(spec)], n.asked)
	}
	return n.wants[spec]
}
