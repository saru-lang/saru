package toolchain

import (
	"fmt"
	"slices"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/packages"
)

// Change proves a package with the versions of a plan, and writes the plan down
// if nothing is wrong. Otherwise it changes no file, and says which packages do
// not work with which.
func Change(p *packages.Plan) (*Result, []string, error) {
	r, err := checkPackage(p.After, false, Options{})
	if err != nil {
		return nil, nil, err
	}
	if r.OK {
		return r, nil, p.Write()
	}
	said := broken(p, r)
	if p.Before != nil && slices.ContainsFunc(p.Changes, func(c packages.Change) bool { return c.Old != "" }) {
		was, err := checkPackage(p.Before, false, Options{First: true})
		if err != nil {
			return nil, nil, err
		}
		if !was.OK {
			said = append(said, "the check fails with the versions before as well")
		}
	}
	return r, said, nil
}

// broken names each package with something wrong in it, and what is new among
// the packages that it needs: itself, or else through others.
func broken(p *packages.Plan, r *Result) (out []string) {
	fresh := map[string]packages.Change{}
	for _, c := range p.Changes {
		fresh[c.Name()] = c
	}
	for _, d := range r.Diagnostics {
		of := owner(p.After, d.Pos.File)
		if of == nil {
			continue
		}
		name := packages.Called(of.Name)
		var found []string
		seen := map[*frontend.Package]bool{of: true}
		for level := []*frontend.Package{of}; len(level) > 0 && found == nil; {
			var next []*frontend.Package
			for _, q := range level {
				for _, need := range q.Needs {
					if seen[need] {
						continue
					}
					seen[need] = true
					next = append(next, need)
					if c, there := fresh[need.Name]; there {
						found = append(found, fmt.Sprintf("%s does not work with %s %s", name, c.Source, c.Version))
					}
				}
			}
			level = next
		}
		if _, there := fresh[of.Name]; there && found == nil {
			found = append(found, name+" does not pass the check by itself")
		}
		slices.Sort(found)
		for _, f := range found {
			if !slices.Contains(out, f) {
				out = append(out, f)
			}
		}
	}
	return out
}
