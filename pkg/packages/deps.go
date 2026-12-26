package packages

import (
	"fmt"
	"slices"
	"strings"
)

// Deps shows the packages that the one in dir needs as a tree, or who needs the
// one that is given by its name or its source. Each line has what was asked
// for, and what the package gets if that is something else.
func Deps(dir, what string) (string, error) {
	root, sums, err := open(dir)
	if err != nil {
		return "", err
	}
	g := newGraph(dir, root, sums)
	if _, err := g.load(root); err != nil {
		return "", err
	}
	var out strings.Builder
	if what != "" {
		err = g.needers(&out, root, what)
	} else if len(root.needs) == 0 {
		out.WriteString("this package needs no other\n")
	} else {
		g.tree(&out, node{local: true}, "", map[string]bool{})
	}
	return out.String(), err
}

func (g *graph) tree(out *strings.Builder, from node, indent string, shown map[string]bool) {
	shown[from.id] = true
	for _, e := range g.edges {
		if e.from != from.id {
			continue
		}
		fmt.Fprint(out, indent, e.asked)
		got := fetched(e.to.id)
		if _, there := g.replace[e.asked.Source]; there {
			fmt.Fprint(out, ", replaced by ", got.Place())
		} else if !e.to.local && got.Version != e.asked.Version {
			fmt.Fprint(out, ", gets ", got.Version)
		}
		again := shown[e.to.id] && slices.ContainsFunc(g.edges, func(f edge) bool { return f.from == e.to.id })
		if again {
			fmt.Fprint(out, ", whose packages are above")
		}
		fmt.Fprintln(out)
		if !again {
			g.tree(out, e.to, indent+"  ", shown)
		}
	}
}

func (g *graph) needers(out *strings.Builder, root *source, what string) error {
	for _, n := range root.needs {
		if n.Name == what {
			what = n.Source
			break
		}
	}
	var ids []string
	for _, e := range g.edges {
		if (e.asked.Source == what || fetched(e.to.id).Source == what) && !slices.Contains(ids, e.to.id) {
			ids = append(ids, e.to.id)
		}
	}
	if len(ids) == 0 {
		return fmt.Errorf("no package needs %s", what)
	}
	slices.Sort(ids)
	for _, id := range ids {
		fmt.Fprintln(out, Called(id))
		for _, e := range g.edges {
			if e.to.id != id {
				continue
			}
			asked := e.asked.Place()
			if e.asked.Source == fetched(id).Source && e.asked.Version != "" {
				asked = e.asked.Version
			}
			fmt.Fprintf(out, "  %s asks for %s\n", Called(e.from), asked)
		}
	}
	return nil
}
