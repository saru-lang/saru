package frontend

import (
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// A function that is given a nameless one, as each(xs, fn(x) = f(x)), was shown to
// end for whatever it is given, as long as that ends. So where f makes a nameless
// function that calls f again, the function in between has no part in the circle.
// What has to be shown is that each call within the nameless one gets smaller than
// the f that makes it, whatever its parameters are, and that is shown where it is
// made. One within another is made by whoever makes the outer one, so each is looked
// at once for each function that makes it, however deep they are.
//
// This holds only for functions that are lent. One that is kept is a value, which
// can come back to where it was made, and terms.go is about these.

// making begins what stands among the calls of a function that makes a nameless one,
// ahead of the name of its type.
const making = "making "

// calledOnly lists the functions of what is called, without the notes on what is made.
func calledOnly(calls []string) []string {
	return slices.DeleteFunc(slices.Clone(calls), func(n string) bool { return strings.HasPrefix(n, making) })
}

// isNameless says that a type is that of a nameless function, which no program can name.
func isNameless(t *core.Type) bool {
	return t.Kind == core.Named && (strings.HasPrefix(t.Name, "fn(") || strings.HasPrefix(t.Name, hidden("")))
}

// circles is an order of functions and the groups of those that lead to each other.
type circles struct {
	order []int
	group map[string]int
	calls map[string][]string
	// lent has the function of each type of nameless functions that are only lent.
	lent map[string]string
}

// made gives calls with the function of each nameless one that is made among them.
func (in circles) made(calls []string) []string {
	out := slices.Clone(calls)
	for i, n := range out {
		if of, ok := strings.CutPrefix(n, making); ok {
			out[i] = in.lent[of]
		}
	}
	return out
}

// given parts the groups that hold a nameless function that is lent: it belongs to
// those that make it and not to those that call it. apart is told of those in a circle.
func given(names []string, was circles, lent map[string]string, apart func(of, name string)) circles {
	is := map[string]bool{}
	for _, n := range lent {
		is[n] = true
	}
	parted := map[int]bool{}
	size := map[int]int{}
	for _, n := range names {
		size[was.group[n]]++
	}
	for n := range is {
		if g := was.group[n]; size[g] > 1 {
			parted[g] = true
		}
	}
	if len(parted) == 0 {
		return was
	}
	out := circles{group: map[string]int{}, calls: map[string][]string{}, lent: lent}
	for of, n := range lent {
		if parted[was.group[n]] {
			apart(of, n)
		}
	}
	for n, all := range was.calls {
		out.calls[n] = all
	}
	within := map[int][]int{}
	for _, i := range was.order {
		if g := was.group[names[i]]; parted[g] {
			within[g] = append(within[g], i)
		}
	}
	for g, members := range within {
		for _, i := range members {
			var calls []string
			for _, n := range was.calls[names[i]] {
				if of, made := strings.CutPrefix(n, making); made {
					n = lent[of]
				} else if is[n] && was.group[n] == g {
					continue
				}
				if n != "" {
					calls = append(calls, n)
				}
			}
			out.calls[names[i]] = calls
		}
	}
	groups := 0
	done := map[int]bool{}
	for _, i := range was.order {
		g := was.group[names[i]]
		if !parted[g] {
			if !done[g] {
				groups++
				done[g] = true
			}
			out.order, out.group[names[i]] = append(out.order, i), groups
			continue
		}
		if done[g] {
			continue
		}
		done[g] = true
		members := within[g]
		order, group := components(len(members), func(k int) string { return names[members[k]] }, out.calls)
		most := 0
		for _, k := range order {
			n := names[members[k]]
			out.order, out.group[n] = append(out.order, members[k]), groups+group[n]
			most = max(most, group[n])
		}
		groups += most
	}
	return out
}

// lentDefs and lentFns give the function of each type of nameless functions that are
// only lent, as promises have it and as code does.
func (c *checker) lentDefs() map[string]string {
	kept, out := map[string]bool{}, map[string]string{}
	for _, m := range c.mixing {
		for _, d := range m.defs {
			for _, x := range d.cases {
				kept[x.Name] = true
			}
		}
	}
	for _, d := range c.prog.Defs {
		if c.brief[d.Name] && !kept[d.Name] {
			out[d.Params[0].Type.Name] = d.Name
		}
	}
	return out
}

func (c *checker) lentFns() map[string]string {
	kept, out := map[string]bool{}, map[string]string{}
	for _, m := range c.mixing {
		for _, f := range m.fns {
			for _, x := range f.cases {
				kept[x.Name] = true
			}
		}
	}
	for _, f := range c.prog.Fns {
		if t, _ := c.source[ofCode+f.Name].(*fnDecl); t != nil && t.nameless && !kept[f.Name] {
			out[f.Params[0].Type.Name] = f.Name
		}
	}
	return out
}
