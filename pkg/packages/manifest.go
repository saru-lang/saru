package packages

import (
	"errors"
	"fmt"
	"path"
	"regexp"
	"runtime/debug"
	"slices"
	"strings"
	"unicode"

	"github.com/saru-lang/saru/pkg/frontend"
)

// Manifest is the file that says what a package is and what it needs, and
// formerManifest the one that did so before Saru 0.4.0.
const (
	Manifest       = "saru.toml"
	formerManifest = "saru.mod"
)

// The tables of the manifest, with the keys of the one whose keys are fixed.
const (
	aboutTable   = "package"
	needsTable   = "dependencies"
	replaceTable = "replace"
	nameKey      = "name"
	saruKey      = "saru"
)

// Need is a line of [dependencies]. A package on this machine has only a path.
type Need struct {
	Name, Source, Version string
}

func (n Need) local() bool { return outside(n.Source) }

// outside tells whether a path leaves the directory that it starts from, be it
// only to the one above it.
func outside(p string) bool { return p == ".." || strings.HasPrefix(p, "../") }

// Place is where the package is, with its version, as the manifest has it.
func (n Need) Place() string { return strings.TrimSpace(n.Source + " " + n.Version) }

func (n Need) String() string { return fmt.Sprintf("%s = %q", n.Name, n.Place()) }

func (n Need) id() string {
	if n.local() {
		return n.Source
	}
	return n.Source + "@" + n.Version
}

// key tells versions apart that may be used side by side: those that promise
// nothing to each other. Below 1.0.0 that is so for each second number.
func (n Need) key() string {
	v := numbers(n.Version)
	if v[0] == 0 {
		return fmt.Sprintf("%s@0.%d", n.Source, v[1])
	}
	return fmt.Sprintf("%s@%d", n.Source, v[0])
}

var (
	names    = regexp.MustCompile(`^[a-z][a-z0-9_]*$`)
	sources  = regexp.MustCompile(`^[a-z0-9][a-z0-9-]*(\.[a-z0-9-]+)+(/[A-Za-z0-9_][A-Za-z0-9._-]*)+$`)
	versions = regexp.MustCompile(`^(0|[1-9]\d{0,8})\.(0|[1-9]\d{0,8})\.(0|[1-9]\d{0,8})$`)
	digests  = regexp.MustCompile(`^sha256:[0-9a-f]{64}$`)
)

func checkName(name string) error {
	if !names.MatchString(name) || name == "std" || frontend.Reserved(name) {
		return fmt.Errorf("%q cannot be the name of a package: it takes small letters, digits and _, and no word of the language", name)
	}
	return nil
}

func checkVersion(version string) error {
	if !versions.MatchString(version) {
		return fmt.Errorf("%q is no version, as 1.2.0 is", version)
	}
	return nil
}

func (n Need) check() error {
	if err := checkName(n.Name); err != nil {
		return err
	}
	return n.checkPlace()
}

func (n Need) checkPlace() error {
	switch {
	case n.local():
		if n.Version != "" || path.Clean(n.Source) != n.Source || strings.ContainsAny(n.Source, "@\"\\ \t\r\n") {
			return errors.New("a package on this machine is given by its path alone, as in ../name")
		}
	case !sources.MatchString(n.Source):
		return fmt.Errorf("%q is no place of a package, as github.com/owner/name or ../name is", n.Source)
	default:
		return checkVersion(n.Version)
	}
	return nil
}

// manifest is what the file of a package says.
type manifest struct {
	*document
	name    string          // what others call the package if they choose no name
	saru    string          // the version of Saru that it was written for
	needs   []Need          // what the package needs itself
	replace map[string]Need // what stands in the place of packages, by their sources
}

// parse reads a manifest. now is the version of this saru, if it has one.
func parse(text, now string) (*manifest, error) {
	d, err := readTOML(text)
	if err != nil {
		return nil, err
	}
	m := &manifest{document: d, replace: map[string]Need{}}
	fail := func(e *entry, err error) error { return misplaced(e.line, e.from, "%v", err) }
	// This comes first, because a newer file may have more than is known here.
	if e := d.find(aboutTable, saruKey); e != nil {
		if err := checkVersion(e.value); err != nil {
			return nil, fail(e, err)
		}
		if m.saru = e.value; now != "" && Compare(now, m.saru) < 0 {
			return nil, fail(e, fmt.Errorf("the package was written for Saru %s, and this is Saru %s: it takes a newer one", m.saru, now))
		}
	}
	for _, t := range d.order {
		if t != aboutTable && t != needsTable && t != replaceTable {
			return nil, misplaced(d.tables[t], 0, "there is no table %q: the tables are [%s], [%s] and [%s]", t, aboutTable, needsTable, replaceTable)
		}
	}
	for i := range d.entries {
		e := &d.entries[i]
		source, version, _ := strings.Cut(e.value, " ")
		n := Need{Name: e.key, Source: source, Version: version}
		switch {
		case e.table == needsTable:
			if err := checkName(n.Name); err != nil {
				return nil, misplaced(e.line, e.at, "%v", err)
			}
			if err := n.checkPlace(); err != nil {
				return nil, fail(e, err)
			}
			m.needs = append(m.needs, n)
		case e.table == replaceTable:
			if !sources.MatchString(e.key) {
				return nil, misplaced(e.line, e.at, "%q is no source of a package, as github.com/owner/name is", e.key)
			}
			n.Name = ""
			if err := n.checkPlace(); err != nil {
				return nil, fail(e, err)
			}
			m.replace[e.key] = n
		case e.key == nameKey:
			if err := checkName(e.value); err != nil {
				return nil, fail(e, err)
			}
			m.name = e.value
		case e.key != saruKey:
			return nil, misplaced(e.line, e.at, "[%s] has no key %q: its keys are %s and %s", aboutTable, e.key, nameKey, saruKey)
		}
	}
	return m, nil
}

// with gives the text of the manifest with a need in it.
func (m *manifest) with(n Need) string {
	d := m.document
	if len(m.order) == 0 && len(m.entries) == 0 && Version() != "" {
		// The file is new, or has only comments.
		d, _ = readTOML(d.set(aboutTable, saruKey, Version()))
	}
	return d.set(needsTable, n.Name, n.Place())
}

// Version is that of this saru, or "" if it is not a released one.
func Version() string {
	info, ok := debug.ReadBuildInfo()
	if !ok {
		return ""
	}
	v := strings.TrimPrefix(info.Main.Version, "v")
	if !versions.MatchString(v) {
		return ""
	}
	return v
}

// newForm writes a former manifest as Manifest has it. A line that makes no sense
// becomes a comment.
func newForm(text, now string) string {
	out := []string{"[" + needsTable + "]"}
	if now != "" {
		out = slices.Insert(out, 0, "["+aboutTable+"]", fmt.Sprintf("%s = %q", saruKey, now), "")
	}
	text = strings.Map(func(r rune) rune {
		if r == '\n' || r == '\t' || unicode.IsPrint(r) {
			return r
		}
		return -1
	}, text)
	for _, line := range strings.Split(strings.TrimSpace(text), "\n") {
		said, note, noted := strings.Cut(line, "#")
		f := strings.Fields(said)
		if len(f) == 0 {
			out = append(out, strings.TrimSpace(line))
			continue
		}
		if len(f) == 3 || len(f) == 4 {
			n := Need{Name: f[0], Source: f[2], Version: strings.Join(f[3:], "")}
			if f[1] == "=" && n.check() == nil {
				if noted {
					note = " #" + note
				}
				out = append(out, n.String()+note)
				continue
			}
		}
		out = append(out, "# "+line)
	}
	return strings.Join(out, "\n") + "\n"
}
