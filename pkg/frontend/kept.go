package frontend

import (
	"crypto/sha256"
	"fmt"
	"maps"
	"reflect"
	"slices"
	"sync"
	"sync/atomic"

	"github.com/saru-lang/saru/pkg/core"
)

// A process that loads several programs reads a module of the standard library once.
// What was read is never changed: each program gets declarations of its own, and
// shares the expressions, the statements and the types in them.

// keptModule is a module as it was read, before it is joined with anything.
type keptModule struct {
	once  sync.Once
	is    atomic.Pointer[module] // there once files is, for KeptAsRead, which does not wait
	files map[string]string
	diag  *core.Diagnostic
}

// everKept has them by all that reading depends on.
var everKept sync.Map // of [sha256.Size]byte to *keptModule

// readKept does what read does for a module of the standard library.
func (m *module) readKept(files map[string]string) {
	h := sha256.New()
	fmt.Fprintf(h, "%q %v\n", m.path, m.shown)
	for _, n := range slices.Sorted(maps.Keys(files)) {
		fmt.Fprintf(h, "%q %d\n%s", n, len(files[n]), files[n])
	}
	found, _ := everKept.LoadOrStore([sha256.Size]byte(h.Sum(nil)), &keptModule{})
	k := found.(*keptModule)
	k.once.Do(func() { k.read(m, files) })
	if k.diag != nil {
		d := *k.diag
		panic(&d)
	}
	m.takes(k.is.Load())
}

func (k *keptModule) read(m *module, files map[string]string) {
	defer core.Catch(&k.diag)
	k.files = files
	is := &module{path: m.path, shown: m.shown}
	is.read(k.files)
	k.is.Store(is)
}

// KeptAsRead says whether some module that is kept is not as it was read, which would
// make one program depend on those that were loaded before. It reads all again, so it
// is for tests and for cmd/provestd.
func KeptAsRead() error {
	var out error
	everKept.Range(func(_, found any) bool {
		k := found.(*keptModule)
		is := k.is.Load()
		if is == nil {
			return true
		}
		again := &module{path: is.path, shown: is.shown}
		again.read(k.files)
		if !reflect.DeepEqual(again, is) {
			out = fmt.Errorf("something has changed what was read of %s", is.path)
		}
		return out == nil
	})
	everDeclared.Range(func(spec, names any) bool {
		if !slices.Equal(names.([]string), namesIn(spec.(string))) {
			out = fmt.Errorf("something has changed the names that a home declares: %q", names)
		}
		return out == nil
	})
	return out
}

// takes gives m what another module has read. Nothing of it is shared but what no
// declaration is changed in.
func (m *module) takes(from *module) {
	own := func(d decl) decl {
		d.mod, d.params, d.with = m, slices.Clone(d.params), maps.Clone(d.with)
		return d
	}
	types := func(ds []*typeDecl) []*typeDecl {
		return each(ds, func(d *typeDecl) {
			t := *d.TypeDecl
			t.Logic, t.Machine = variants(t.Logic), variants(t.Machine)
			t.Speaks, t.Always = slices.Clone(t.Speaks), slices.Clone(t.Always)
			d.decl, d.TypeDecl, d.implements = own(d.decl), &t, slices.Clone(d.implements)
		})
	}
	defs := func(ds []*defDecl) []*defDecl {
		return each(ds, func(d *defDecl) {
			f := *d.Def
			f.Params, f.Checks, f.Decreases = slices.Clone(f.Params), slices.Clone(f.Checks), slices.Clone(f.Decreases)
			d.decl, d.Def, d.requires = own(d.decl), &f, slices.Clone(d.requires)
		})
	}
	fns := func(ds []*fnDecl) []*fnDecl {
		return each(ds, func(d *fnDecl) {
			f := *d.Fn
			f.Params, f.From = slices.Clone(f.Params), slices.Clone(f.From)
			f.Requires, f.Ensures, f.Decreases = slices.Clone(f.Requires), slices.Clone(f.Ensures), slices.Clone(f.Decreases)
			f.Body, f.On = slices.Clone(f.Body), maps.Clone(f.On)
			d.decl, d.Fn = own(d.decl), &f
		})
	}
	m.logic, m.machine, m.extended = types(from.logic), types(from.machine), types(from.extended)
	m.defs, m.fns, m.contracts = defs(from.defs), fns(from.fns), fns(from.contracts)
	m.specs = each(from.specs, func(d *specDecl) {
		s := *d.Spec
		s.Params, s.Requires, s.Checks, s.Decreases = slices.Clone(s.Params), slices.Clone(s.Requires), slices.Clone(s.Checks), slices.Clone(s.Decreases)
		d.decl, d.Spec, d.written, d.promised = own(d.decl), &s, slices.Clone(d.written), slices.Clone(d.promised)
	})
	m.interfaces = each(from.interfaces, func(d *interfaceDecl) {
		d.decl, d.defs, d.fns = own(d.decl), defs(d.defs), fns(d.fns)
	})
	m.consts, m.typed, m.made = maps.Clone(from.consts), maps.Clone(from.typed), maps.Clone(from.made)
	m.open, m.runs, m.pubs, m.cases = maps.Clone(from.open), maps.Clone(from.runs), maps.Clone(from.pubs), maps.Clone(from.cases)
	m.uses, m.seen, m.embedded, m.hasText = maps.Clone(from.uses), maps.Clone(from.seen), maps.Clone(from.embedded), from.hasText
	m.asked, m.named = maps.Clone(from.asked), maps.Clone(from.named)
}

// each copies what the elements of a list point to and has change make the copies
// independent.
func each[T any](from []*T, change func(*T)) []*T {
	if from == nil {
		return nil
	}
	out := make([]*T, len(from))
	for i, x := range from {
		c := *x
		change(&c)
		out[i] = &c
	}
	return out
}

func variants(from []core.Variant) []core.Variant {
	out := slices.Clone(from)
	for i := range out {
		out[i].Fields = slices.Clone(out[i].Fields)
	}
	return out
}
