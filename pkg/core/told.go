package core

import (
	"slices"
	"strings"
)

// Two values are equal if what they stand for is, in code as in promises. So where a type
// says with represents what its values stand for, a program looks at the fields that this is
// made of and at no others: two maps with the same entries are equal, whatever tables they
// have beside these.

// Told is a part of a value that tells what the value stands for: the field to which Path
// leads through records. With Each it is, of each element of the list there, the field to
// which that leads.
type Told struct {
	Path []int
	Each []int
}

// Telling says which parts tell what a value of the type d stands for. It is ByAll if these
// are all its parts, each for itself, and Unclear if what it stands for is computed, so that
// comparing it would take that.
func (p *Program) Telling(d *TypeDecl) ([]Told, Telling) {
	if d.Model == nil || partByPart(d) {
		return nil, ByAll
	}
	if !d.Struct {
		return nil, Unclear
	}
	if d.told != nil {
		return d.told.parts, d.told.how
	}
	r, out := &reading{prog: p}, []Told{}
	if s := r.of(d.Model, map[string]*seenPart{"self": {}}); s != nil && s.all(&out) {
		return out, ByParts
	}
	return nil, Unclear
}

// Shows gives the type of the part of a value of type t for which e stands, which is an argument
// of what the value stands for: that of a field, or of the list of a field of each element of a
// list. It is nil if e stands for no such part.
func (p *Program) Shows(t *Type, e *Expr) *Type {
	r, parts := &reading{prog: p}, []Told{}
	s := r.of(Unmeant(e), map[string]*seenPart{"self": {}})
	if s == nil || !s.all(&parts) || len(parts) != 1 || len(parts[0].Path) == 0 {
		return nil
	}
	of := p.At(t, parts[0].Path)
	if parts[0].Each != nil {
		of = &Type{Kind: Vec, Elem: p.At(of.Elem, parts[0].Each)}
	}
	return of
}

// Tell finds it for all types, as many ask for it at once later.
func (p *Program) Tell() {
	for _, d := range p.Types {
		if d.told == nil {
			parts, how := p.Telling(d)
			d.told = &told{parts, how}
		}
	}
}

type Telling int

const (
	ByAll Telling = iota
	ByParts
	Unclear
)

type told struct {
	parts []Told
	how   Telling
}

// Tells says that a value of type t is or has one of which a program compares some fields only.
func (p *Program) Tells(t *Type) bool {
	return p.Holds(t, func(t *Type) bool {
		if t.Kind != Named {
			return false
		}
		_, how := p.Telling(p.Type(t.Name))
		return how == ByParts
	})
}

// Unclear gives the type of a value within one of type t that no program can compare, or nil.
func (p *Program) Unclear(t *Type) *Type { return p.unclear(t, map[string]bool{}) }

func (p *Program) unclear(t *Type, seen map[string]bool) *Type {
	if t.Elem != nil {
		return p.unclear(t.Elem, seen)
	}
	if t.Kind != Named || seen[t.Name] {
		return nil
	}
	seen[t.Name] = true
	d := p.Type(t.Name)
	parts, how := p.Telling(d)
	switch how {
	case Unclear:
		return t
	case ByParts:
		for _, x := range parts {
			of := p.At(t, x.Path)
			if x.Each != nil {
				of = p.At(of.Elem, x.Each)
			}
			if u := p.unclear(of, seen); u != nil {
				return u
			}
		}
		return nil
	}
	for _, v := range d.Machine {
		for _, f := range v.Fields {
			if u := p.unclear(f.Type, seen); u != nil && !f.Ghost {
				return u
			}
		}
	}
	return nil
}

// At gives the type of the field of a t to which a path leads. A nameless function that is
// kept is no type of code, and has the fields that promises see.
func (p *Program) At(t *Type, path []int) *Type {
	for _, i := range path {
		of := p.Type(t.Name).Machine
		if of == nil {
			of = p.Type(t.Name).Logic
		}
		t = of[0].Fields[i].Type
	}
	return t
}

// partByPart says that a value stands for one of the same case that holds what its parts stand
// for, as the checker says of a type whose fields have such a type.
func partByPart(d *TypeDecl) bool {
	e := d.Model
	if e.Kind == Call {
		return e.Name == Meaning+d.Name
	}
	return e.Kind == Case && e.Args[0].Kind == Var && e.Args[0].Name == "self" && len(e.Arms) == len(d.Logic) &&
		!slices.ContainsFunc(e.Arms, func(a *Arm) bool {
			r := a.Result
			return r.Kind != Make || r.Variant != a.Variant || !slices.EqualFunc(r.Args, a.Binds, func(x *Expr, bound string) bool {
				x = Unmeant(x)
				return x.Kind == Var && x.Name == bound
			})
		})
}

// Fills gives what stands in e in the place of self in what, if the two say the same but for
// that, or nil.
func (e *Expr) Fills(what *Expr) (self *Expr) {
	var fills func(e, what *Expr) bool
	fills = func(e, what *Expr) bool {
		if what.Kind == Var && what.Name == "self" {
			if self == nil {
				self = e
			}
			return alike(self, e)
		}
		return likewise(e, what) && slices.EqualFunc(e.Args, what.Args, fills)
	}
	if !fills(e, what) {
		return nil
	}
	return self
}

// Unmeant gives the value of which e says what it stands for, or e.
func Unmeant(e *Expr) *Expr {
	for e.Kind == Model || e.Kind == Call && strings.HasPrefix(e.Name, Meaning) {
		e = e.Args[0]
	}
	if e.Kind == Call && strings.HasPrefix(e.Name, "["+Meaning) && ofWhole(e) {
		return Unmeant(e.Args[1])
	}
	return e
}

// ofWhole says that a def which goes over the start of a list is called for all of it.
func ofWhole(e *Expr) bool {
	return len(e.Args) == 2 && e.Args[0].Kind == Len && alike(e.Args[0].Args[0], e.Args[1])
}

// alike says that two expressions are the same word for word.
func alike(a, b *Expr) bool { return likewise(a, b) && slices.EqualFunc(a.Args, b.Args, alike) }

func likewise(a, b *Expr) bool {
	return a.Kind == b.Kind && a.Name == b.Name && a.Variant == b.Variant && a.Index == b.Index && len(a.Arms)+len(b.Arms) == 0 &&
		(a.Num == nil) == (b.Num == nil) && (a.Num == nil || a.Num.Cmp(b.Num) == 0)
}

// reading follows what a value stands for back to its fields.
type reading struct {
	prog  *Program
	depth int
}

// seenPart is what an expression is made of: the field at a path, or of each element of the
// list there the field at another, or a record of these.
type seenPart struct {
	path   []int
	each   []int
	made   []*seenPart
	record bool
}

func (s *seenPart) all(out *[]Told) bool {
	if !s.record {
		*out = append(*out, Told{s.path, s.each})
		return true
	}
	for _, x := range s.made {
		if x == nil || !x.all(out) {
			return false
		}
	}
	return true
}

func (r *reading) of(e *Expr, at map[string]*seenPart) *seenPart {
	if r.depth++; r.depth > 1000 {
		return nil
	}
	switch e.Kind {
	case Var:
		return at[e.Name]
	case Num, Truth, Real, Text:
		return &seenPart{record: true} // the same for all
	case Model:
		return r.meant(r.of(e.Args[0], at), e.Args[0].Type)
	case Field:
		s := r.of(e.Args[0], at)
		switch {
		case s == nil || s.each != nil || !r.prog.Type(e.Args[0].Type.Name).Struct:
			return nil
		case s.record:
			return s.made[e.Index]
		}
		return &seenPart{path: append(slices.Clip(s.path), e.Index)}
	case Make:
		if !r.prog.Type(e.Type.Name).Struct && len(e.Args) > 0 {
			return nil
		}
		out := &seenPart{record: true}
		for _, a := range e.Args {
			x := r.of(a, at)
			if x == nil {
				return nil
			}
			out.made = append(out.made, x)
		}
		return out
	case Call:
		if x := Unmeant(e); x != e {
			return r.of(x, at)
		}
		way := r.ofEach(e)
		if way == nil {
			return nil
		}
		s := r.of(e.Args[1], at)
		if s == nil || s.record || s.each != nil {
			return nil
		}
		return &seenPart{path: s.path, each: way}
	}
	return nil
}

// meant gives what the value s of type t stands for.
func (r *reading) meant(s *seenPart, t *Type) *seenPart {
	if s == nil || t.Kind != Named {
		return s
	}
	d := r.prog.Type(t.Name)
	if d.Model == nil || partByPart(d) {
		return s
	}
	return r.of(d.Model, map[string]*seenPart{"self": s})
}

// ofEach gives the way to the field that [x.a.b for x in xs] takes of each element, or nil if
// a call is no such list.
func (r *reading) ofEach(e *Expr) (way []int) {
	d := r.prog.Def(e.Name)
	if d == nil || !d.Gathers || !ofWhole(e) || d.Body == nil || d.Body.Kind != Cond || len(d.Params) != 2 {
		return nil
	}
	both := d.Body.Args[2]
	if d.Body.Args[1].Kind != ListOf || len(d.Body.Args[1].Args) > 0 || both.Kind != Concat || both.Args[0].Kind != Call || both.Args[0].Name != d.Name || both.Args[1].Kind != ListOf || len(both.Args[1].Args) != 1 {
		return nil
	}
	way = []int{}
	x := Unmeant(both.Args[1].Args[0])
	for ; x.Kind == Field; x = Unmeant(x.Args[0]) {
		if !r.prog.Type(x.Args[0].Type.Name).Struct || r.prog.Type(x.Args[0].Type.Name).Model != nil {
			return nil
		}
		way = append([]int{x.Index}, way...)
	}
	last := func(i *Expr) bool {
		return i.Kind == Sub && i.Args[0].Kind == Var && i.Args[0].Name == d.Params[0].Name && i.Args[1].Kind == Num && i.Args[1].Num.IsInt64() && i.Args[1].Num.Int64() == 1
	}
	if x.Kind != Index || x.Args[0].Kind != Var || x.Args[0].Name != d.Params[1].Name || !last(x.Args[1]) || !last(both.Args[0].Args[0]) {
		return nil
	}
	return way
}
