package toolchain

import (
	"cmp"
	"regexp"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// headed is a line that begins a declaration, with its name.
var headed = regexp.MustCompile(`^(?:pub |opaque |ghost )*(?:fn|impl|proof|lemma|law|type|interface|const) (\w+)`)

// left gives the mistakes in the files of a package that a person begins with: the first of
// each declaration, without what only says that another one with a mistake is missing.
func left(dir string, files map[string]string) (out []*core.Diagnostic) {
	_, all := formers(dir, files)
	type place struct {
		file string
		line int
	}
	all = slices.DeleteFunc(all, func(d *core.Diagnostic) bool { _, own := files[d.Pos.File]; return !own })
	slices.SortStableFunc(all, func(a, b *core.Diagnostic) int {
		return cmp.Or(cmp.Compare(a.Pos.File, b.Pos.File), a.Pos.Line-b.Pos.Line, a.Pos.Col-b.Pos.Col)
	})
	names := map[place]string{}
	in := func(d *core.Diagnostic) place {
		lines := strings.Split(files[d.Pos.File], "\n")
		for n := min(d.Pos.Line, len(lines)); n > 0; n-- {
			if m := headed.FindStringSubmatch(lines[n-1]); m != nil {
				names[place{d.Pos.File, n}] = m[1]
				return place{d.Pos.File, n}
			}
		}
		return place{d.Pos.File, 0}
	}
	of := map[place][]*core.Diagnostic{}
	var order []place
	for _, d := range all {
		p := in(d)
		if of[p] == nil {
			order = append(order, p)
		}
		of[p] = append(of[p], d)
	}
	follows := func(d *core.Diagnostic, at place) bool {
		if d.Code == "missing-return" || d.Code == "missing-method" && len(of[at]) > 1 {
			return true
		}
		return d.Code == "unknown-name" && slices.ContainsFunc(order, func(p place) bool {
			return p != at && names[p] != names[at] && names[p] != "" && regexp.MustCompile(`\b`+names[p]+`\b`).MatchString(d.Message)
		})
	}
	for _, p := range order {
		if i := slices.IndexFunc(of[p], func(d *core.Diagnostic) bool { return !follows(d, p) }); i >= 0 {
			out = append(out, of[p][i])
		}
	}
	if len(out) == 0 && len(all) > 0 {
		out = all[:1]
	}
	return out
}
