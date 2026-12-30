package frontend

import (
	"fmt"
	"maps"
	"math/big"
	"slices"
	"sort"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

func sortNames(ns []string) { sort.Strings(ns) }

// outermost checks an expression that is a whole statement or its right-hand
// side, the only place where a call may change its arguments.
func (c *checker) outermost(e *core.Expr, want *core.Type) *core.Expr {
	c.top = true
	return c.value(e, want)
}

// place checks an expression that names a location without taking its value.
func (c *checker) place(e *core.Expr) *core.Expr { return behind(c.spot(e)) }

// behind gives the value that a view shows, and any other value as it is.
func behind(e *core.Expr) *core.Expr {
	if e.Type.Kind != core.Lent {
		return e
	}
	return &core.Expr{Kind: core.Shown, Pos: e.Pos, Type: e.Type.Elem, Args: []*core.Expr{e}}
}

// spot is place for what may itself be a view.
func (c *checker) spot(e *core.Expr) *core.Expr {
	if e.Type != nil {
		return e
	}
	e = c.found(e)
	c.entire(e, "was moved")
	return e
}

// found is spot for a place of which a part may have moved away.
func (c *checker) found(e *core.Expr) *core.Expr {
	if e.Type != nil {
		return e
	}
	if c.named(e, true); e.Kind == core.Text { // a constant text
		return c.hoist(c.value(e, nil))
	}
	switch e.Kind {
	case core.Var:
		b := c.lookup(e)
		if b.ghost {
			core.Fail(e.Pos, "ghost", "%s exists only in proofs", plain(e.Name))
		}
		e.Name, e.Type = b.id, b.typ
	case core.Field:
		e.Args[0] = behind(c.found(e.Args[0]))
		c.field(e, true)
	case core.Index:
		e.Args[0] = c.place(c.bytesOf(e.Args[0]))
		if !e.Args[0].Type.IsSeq() {
			noPositions(e.Pos, e.Args[0].Type, "positions")
			c.noElements(e.Pos, e.Args[0].Type)
			core.Fail(e.Pos, "type", "%s has no elements", e.Args[0].Type)
		}
		e.Args[1] = c.value(e.Args[1], word64)
		e.Type = e.Args[0].Type.Elem
	case core.Call, core.Method, core.SliceOf, core.With:
		return c.hoist(c.value(e, nil))
	default:
		if _, method := operator(e); method != "" {
			return c.hoist(c.value(e, nil))
		}
		core.Fail(e.Pos, "type", "expected a variable, a field or an element; give the value a name first")
	}
	return e
}

func (c *checker) field(e *core.Expr, stored bool) {
	t := e.Args[0].Type
	var d *core.TypeDecl
	if t.Kind == core.Named {
		d = c.prog.Type(t.Name)
	}
	if c.mixes[t.Name] != nil {
		core.Fail(e.Pos, "type", "%s is an interface, so its methods are all that its values have", t)
	}
	if d == nil {
		c.aheadOfHome(e)
		core.Fail(e.Pos, "type", "%s has no fields%s", t, c.behind(e))
	}
	if !d.Struct {
		c.fieldOfCase(e, d, stored)
		return
	}
	fields := d.Logic[0].Fields
	if stored {
		fields = d.Machine[0].Fields
	}
	for i, f := range fields {
		if f.Name == e.Name {
			if m := c.made[t.Name].of; m.machine != nil {
				for _, g := range m.machine.Machine[0].Fields {
					if g.Name == f.Name {
						c.visible(e, m, g)
					}
				}
			}
			if stored && f.Ghost && !c.proof {
				core.Fail(e.Pos, "ghost", "%s exists only in proofs", plain(e.Name))
			}
			e.Index, e.Type = i, f.Type
			return
		}
	}
	core.Fail(e.Pos, "type", "%s has no field %s%s", t, e.Name, c.nowOf(t, e.Name)+c.behind(e))
}

// fieldOfCase checks a field that one case of a choice has. It has a value only
// where the choice is known to be that case.
func (c *checker) fieldOfCase(e *core.Expr, d *core.TypeDecl, stored bool) {
	cases, t := d.Logic, e.Args[0].Type
	if stored {
		cases = d.Machine
	}
	found := false
	var have []string
	for _, of := range cases {
		if slices.ContainsFunc(of.Fields, func(f core.Param) bool { return f.Name == e.Name }) {
			have = append(have, core.Plain(of.Name))
		}
	}
	known := -1
	if len(have) > 1 {
		if known = c.knownCase(e.Args[0]); known < 0 {
			x := asWritten(e.Args[0])
			core.Fail(e.Pos, "type", "several cases of %s have a field %s, so ask first which one it is: %s is %s and ahead of %s.%s, or if %s is %s, or use match",
				t, e.Name, x, have[0], x, e.Name, x, have[0])
		}
	}
	for v, of := range cases {
		if known >= 0 && v != known {
			continue
		}
		for i, f := range of.Fields {
			if f.Name != e.Name {
				continue
			}
			found = true
			c.visible(e, c.made[t.Name].of, f)
			e.Variant, e.Index, e.Type = v, i, f.Type
		}
	}
	if !found && known >= 0 {
		core.Fail(e.Pos, "type", "%s is known to be %s here, which has no field %s", asWritten(e.Args[0]), core.Plain(cases[known].Name), e.Name)
	}
	if !found {
		core.Fail(e.Pos, "type", "no case of %s has a field %s%s", t, e.Name, c.nowOf(t, e.Name)+c.behind(e))
	}
}

// value checks an expression that runs and yields a value of type want. A nil
// want accepts any type.
func (c *checker) value(e *core.Expr, want *core.Type) *core.Expr {
	top, looks := c.top, c.looks
	c.top, c.looks = false, false
	if e.Type != nil { // it was checked already
		return c.fit(peeked(e, want), want)
	}
	c.withType(e)
	c.named(e, true)
	c.applied(e)
	c.holds(e, want, true)
	if e.Kind == core.Method {
		// In x = ts.pop().wait(), the pop is as good as a statement of its own.
		c.top = top && awaits(e) && len(e.Args) == 1
		c.execMethod(e, want)
		c.top = false
	}
	of := want
	if want != nil && want.Kind == core.Lent {
		of = want.Elem
	}
	if e.Kind == core.Call && e.Name == atomicType {
		c.publishes(e, of)
		return c.fit(e, want)
	}
	c.constructor(e, of, true)
	// numbers checks two operands and gives the type they share.
	numbers := func() *core.Type {
		e.Args[0] = c.value(e.Args[0], nil)
		t := numeric(e, word64)
		if t == word64 {
			e.Args[1] = c.value(e.Args[1], nil)
			if e.Args[0].Type.Kind == core.U64 || e.Args[1].Type.Kind == core.U64 {
				t = long
			}
		}
		e.Args[0], e.Args[1] = c.fit(e.Args[0], t), c.value(e.Args[1], t)
		return t
	}
	switch e.Kind {
	case core.Num:
		if character(e) {
			if x := c.literalChar(e, of, true); x != nil {
				return c.fit(x, want)
			}
		}
		e.Type = literal(e)
	case core.Truth:
		e.Type = boolean
	case core.Text:
		if e = c.literalText(e, want, true); isString(e.Type) {
			return c.fit(e, want)
		}
	case core.Var, core.Field, core.Index:
		c.passing(e)
		e = c.place(e)
		if v := peeked(e, want); v != e {
			return c.fit(v, want)
		}
		if want != nil && want.Kind == core.Slice && isString(e.Type) {
			return c.fit(e, want)
		}
		c.moves(e)
	case core.SliceOf:
		e.Args[0] = c.place(c.bytesOf(e.Args[0]))
		if !e.Args[0].Type.IsSeq() {
			noPositions(e.Pos, e.Args[0].Type, "positions")
			c.noElements(e.Pos, e.Args[0].Type)
			core.Fail(e.Pos, "type", "%s has no elements", e.Args[0].Type)
		}
		still(e.Pos, e.Args[0].Type)
		e.Args[1], e.Args[2] = c.value(e.Args[1], word64), c.value(e.Args[2], word64)
		e.Type = &core.Type{Kind: core.Slice, Elem: e.Args[0].Type.Elem}
	case core.Neg:
		if x := c.operates(e); x != nil {
			e = x
			break
		}
		if x := e.Args[0]; x.Kind == core.Num && !word64.Has(x.Num) && word64.Has(new(big.Int).Neg(x.Num)) {
			// The least int is there, and without its sign it is not.
			e = &core.Expr{Kind: core.Num, Pos: e.Pos, Type: word64, Num: new(big.Int).Neg(x.Num)}
			break
		}
		e.Args[0] = c.value(e.Args[0], nil)
		e.Type = numeric(e, word64)
		e.Args[0] = c.fit(e.Args[0], e.Type)
	case core.Real:
		e.Type = float
	case core.Math:
		f := core.Functions[e.Name]
		arity(e, f.Params)
		stored := func(k core.TypeKind) *core.Type {
			if k == core.Int {
				return word64
			}
			return kind(k)
		}
		for i := range e.Args {
			want := stored(f.Takes)
			if e.Name == "ofBits" && e.Args[i].Kind != core.Num {
				// Only the lowest 64 bits count, which an i64 has as well.
				if e.Args[i] = c.value(e.Args[i], nil); e.Args[i].Type.Kind == core.I64 {
					continue
				}
			}
			e.Args[i] = c.value(e.Args[i], want)
		}
		e.Type = stored(f.Gives)
	case core.Not:
		e.Args[0] = c.value(e.Args[0], boolean)
		e.Type = boolean
	case core.Add, core.Sub, core.Mul, core.Div, core.Mod:
		if c.wraps(e) {
			break
		}
		if x := c.operates(e); x != nil {
			e = x
			break
		}
		e.Type = numbers()
	case core.BitAnd, core.BitOr, core.BitXor:
		if e.Type = numbers(); e.Type.Kind == core.Float {
			core.Fail(e.Pos, "type", "an f64 has no operations on bits; use f64.bits")
		}
	case core.Shl, core.Shr:
		if c.wraps(e) {
			break
		}
		e.Args[0], e.Args[1] = c.value(e.Args[0], nil), c.value(e.Args[1], word64)
		if e.Type = numeric(e, word64); e.Args[0].Type.Kind == core.U64 {
			e.Type = long
		}
		e.Args[0] = c.fit(e.Args[0], e.Type)
		c.shifted(e, true)
	case core.Lt, core.Le:
		if x := c.operates(e); x != nil {
			e = x
			break
		}
		numbers()
		e.Type = boolean
	case core.Eq, core.Ne:
		if k := e.Args[0].Kind; k == core.ListOf || k == core.Num || k == core.Real || undecided(e.Args[0]) {
			e.Args[0], e.Args[1] = e.Args[1], e.Args[0]
		}
		if t := c.follows(e.Args[0], e.Args[1], true); t != nil {
			e.Args[0] = c.value(e.Args[0], c.beheld(t))
		}
		e.Args[0] = c.look(e.Args[0])
		t := e.Args[0].Type
		still(e.Pos, t)
		c.single(e.Pos, t, "compared")
		c.whole(e.Pos, t, "compared")
		switch {
		case t.IsInt():
			numbers()
		case t.IsSeq() && e.Args[1].Kind == core.ListOf && len(e.Args[1].Args) == 0:
			// Comparing with [] is a question about the length.
			e.Args = []*core.Expr{{Kind: core.Len, Pos: e.Pos, Type: word64, Args: e.Args[:1]}, {Kind: core.Num, Pos: e.Pos, Type: word64, Num: new(big.Int)}}
		default:
			c.comparable(e)
			if e.Args[1].Type == nil && undecided(e.Args[1]) {
				e.Args[1] = c.value(e.Args[1], t)
			}
			if a := e.Args[1]; t.IsSeq() && a.Kind == core.ListOf {
				e.Args[1] = c.lend(a, &core.Type{Kind: core.Slice, Elem: t.Elem})
			} else if (isBytes(t) || isString(t)) && c.wording(a, true) || isChar(t) && character(a) {
				e.Args[1] = behind(c.value(a, c.beheld(t)))
			} else {
				e.Args[1] = c.look(a)
			}
			if a := e.Args[1].Type; isString(t) && isBytes(a) {
				e.Args[0] = bytesIn(e.Args[0], true)
				t = e.Args[0].Type
			} else if isBytes(t) && isString(a) {
				e.Args[1] = bytesIn(e.Args[1], true)
			}
			if !core.Same(t.Logic(), e.Args[1].Type.Logic()) {
				core.Fail(e.Pos, "type", "cannot compare %s with %s", t, e.Args[1].Type)
			}
			c.stands(t) // which is what the program compares
			c.stands(e.Args[1].Type)
		}
		e.Type = boolean
	case core.And, core.Or:
		c.middle(e)
		e.Args[0] = c.value(e.Args[0], boolean)
		before := maps.Clone(c.live)
		c.knowing(factsOf(e.Args[0], e.Kind == core.And), func() {
			c.steady(e.Pos, func() { e.Args[1] = c.value(e.Args[1], boolean) })
		})
		if slices.ContainsFunc(slices.Collect(maps.Keys(before)), func(name string) bool { return !c.live[name] }) {
			core.Fail(e.Pos, "moved", "the right side of and/or may not run, so it cannot move a value")
		}
		e.Type = boolean
	case core.Cond:
		e.Args[0] = c.value(e.Args[0], boolean)
		if want == nil {
			if want = c.follows(e.Args[1], e.Args[2], true); want == nil {
				want = c.follows(e.Args[2], e.Args[1], true)
			}
			want = lentText(want)
		}
		c.steady(e.Pos, func() {
			before := maps.Clone(c.live)
			c.knowing(factsOf(e.Args[0], true), func() { e.Args[1] = c.value(e.Args[1], want) })
			first := c.live
			c.live = before
			if t := e.Args[1].Type; c.prog.Owns(t) {
				core.Fail(e.Pos, "type", "within a statement, if chooses between values that can be copied; for %s write an if statement", t)
			}
			c.knowing(factsOf(e.Args[0], false), func() { e.Args[2] = c.value(e.Args[2], want) })
			maps.DeleteFunc(c.live, func(name string, _ bool) bool { return !first[name] })
		})
		a, b := e.Args[1].Type, e.Args[2].Type
		switch e.Type = a; {
		case core.Same(a, b):
		case a.IsInt() && b.IsInt() && (a.Kind == core.U64) == (b.Kind == core.U64):
			e.Type = word64
		case a.IsInt() && b.IsInt():
			e.Args[1], e.Args[2], e.Type = c.fit(e.Args[1], long), c.fit(e.Args[2], long), long
		default:
			core.Fail(e.Pos, "type", "one side is %s and the other %s", a, b)
		}
	case core.Len:
		arity(e, 1)
		e.Args[0] = c.look(c.bytesOf(e.Args[0]))
		if c.goesOverAll(e.Args[0].Type) != "" {
			e.Kind, e.Name = core.Method, "len"
			return c.fit(c.value(e, nil), want)
		}
		if !e.Args[0].Type.IsSeq() {
			noPositions(e.Pos, e.Args[0].Type, "len")
			t := e.Args[0].Type
			if t.Kind == core.Lent {
				t = t.Elem
			}
			if of := c.entry(t); of != nil && c.methodOf(of, "len") != nil {
				core.Fail(e.Pos, "type", "len is for lists, and a %s counts by a method: write %s.len()", t, asText(e.Args[0]))
			}
			core.Fail(e.Pos, "type", "%s has no length", t)
		}
		e.Type = word64
	case core.Hash:
		arity(e, 1)
		e.Args[0] = c.look(e.Args[0])
		still(e.Pos, e.Args[0].Type)
		c.single(e.Pos, e.Args[0].Type, "hashed")
		c.whole(e.Pos, e.Args[0].Type, "hashed")
		c.stands(e.Args[0].Type)
		e.Type = word64
	case core.Is:
		e.Args[0] = c.look(e.Args[0])
		c.test(e)
	case core.Make:
		fields := c.prog.Type(e.Type.Name).Machine[e.Variant].Fields
		arity(e, len(fields))
		for i, f := range fields {
			if f.Ghost {
				e.Args[i] = c.ghost(e.Args[i], f.Type)
				continue
			}
			if f.Mode == core.Ref {
				e.Args[i] = c.lend(e.Args[i], f.Type)
				continue
			}
			e.Args[i] = c.value(e.Args[i], f.Type)
		}
	case core.ListOf:
		if want == nil && len(e.Args) > 0 {
			of := c.followsAll(e.Args, true)
			if of == nil && c.wording(e.Args[0], true) {
				of = c.textType(e.Pos, stringType, true)
			}
			e.Args[0] = c.value(e.Args[0], of)
			want = &core.Type{Kind: core.Vec, Elem: e.Args[0].Type}
		}
		if want == nil {
			core.Fail(e.Pos, "type", "the element type of [] is not known here; write x: List[T] = []")
		}
		if !want.IsSeq() {
			core.Fail(e.Pos, "type", "expected %s, found a list", want)
		}
		e.Type = want
		for i := range e.Args {
			e.Args[i] = c.value(e.Args[i], want.Elem)
		}
		if want.Kind == core.Slice && !e.Table() {
			core.Fail(e.Pos, "type", "a view can look at a list of numbers written here, but this one is made when the program runs; keep it in a variable")
		}
	case core.Call:
		c.call(e, want, top)
	case core.Builtin:
		c.builtin(e, top)
	case core.With:
		return c.fit(c.renewed(e), want)
	case core.Table:
		return c.fit(c.writtenTable(e, of, true), want)
	case core.All, core.Any, core.Each:
		if x := c.hasIn(e); x != nil {
			return c.fit(c.value(x, nil), want)
		}
		if e.Move {
			return c.fit(c.takesInto(e, want), want)
		}
		if x := c.roundByRound(e, want); x != nil {
			return c.fit(x, want)
		}
		e = c.goesOver(e, want, false)
	case core.Total:
		core.Fail(e.Pos, "ghost", "sum adds numbers without bound, so it belongs in promises and proofs; code adds them in a loop, where each step has to fit")
	case core.Format:
		return c.fit(c.written(e, want), want)
	case core.Start:
		c.start(e)
	case core.Channel:
		c.channel(e)
	case core.Try:
		misplacedTry(e.Pos)
	case core.Borrow:
		core.Fail(e.Pos, "reference", "mut marks an argument that a call changes; it has no other use")
	default:
		core.Fail(e.Pos, "ghost", "this expression belongs in promises and proofs, not in code that runs")
	}
	if looks && e.Type.Kind == core.Lent {
		return e
	}
	return c.fit(e, want)
}

// moves takes a value that owns memory out of the place e, which has to be a variable
// that owns it.
func (c *checker) moves(e *core.Expr) {
	if !c.owns(e.Type) || c.takesCopy(e) {
		return
	}
	if e.Kind == core.Shown {
		if c.onlyMoves(e.Pos, e.Type, "this is a view, so it cannot be moved") {
			return
		}
		c.passesBy(func() {
			core.Fail(e.Pos, "moved", "this is a view, so it cannot be moved; write %s to copy the value", c.cloneOf(e.Pos))
		})
		return
	}
	if e.Kind != core.Var {
		c.movesPart(e)
		return
	}
	b := c.byID(e.Name)
	if b.mode != core.Own || b.bound {
		if c.onlyMoves(e.Pos, e.Type, plain(e.Name)+" is borrowed, so it cannot be moved") {
			return
		}
		if of := b.declared(); c.clones(of, map[string]bool{}) != nil {
			core.Fail(e.Pos, "moved", "%s is borrowed, so it cannot be moved, and a %s has one owner; take it with move %s", plain(e.Name), of.Shown(), plain(e.Name))
		}
		c.passesBy(func() {
			core.Fail(e.Pos, "moved", "%[1]s is borrowed, so it cannot be moved; write %[1]s.clone()", plain(e.Name))
		})
		return
	}
	if b.frozen {
		core.Fail(e.Pos, "borrowed", "%s cannot move while a match looks inside it", plain(e.Name))
	}
	e.Move = true
	delete(c.live, b.id)
}

// passesBy notes what fails and goes on, where somebody looks for all mistakes and this one leaves
// no doubt what is meant.
func (c *checker) passesBy(fails func()) {
	if c.mistakes == nil || c.shadowed {
		fails()
		return
	}
	var bad *core.Diagnostic
	func() {
		defer core.Catch(&bad)
		fails()
	}()
	c.mistakes.passes(bad)
}

// peeked gives a view of what is in some place, if one is wanted, and a view
// itself if nothing is said.
func peeked(e *core.Expr, want *core.Type) *core.Expr {
	if e.Kind == core.Shown && (want == nil || want.Kind == core.Lent) {
		return e.Args[0]
	}
	if k := e.Kind; want != nil && want.Kind == core.Lent && (k == core.Var || k == core.Field || k == core.Index || memoryless(e)) && core.Same(e.Type, want.Elem) {
		return &core.Expr{Kind: core.Borrow, Pos: e.Pos, Type: want, Args: []*core.Expr{e}}
	}
	if k := e.Kind; k != core.Var && k != core.Field && k != core.Index || want == nil || want.Kind != core.Slice || e.Type.Kind != core.Vec {
		return e
	}
	return &core.Expr{Kind: core.Borrow, Pos: e.Pos, Type: &core.Type{Kind: core.Slice, Elem: e.Type.Elem}, Args: []*core.Expr{e}}
}

// memoryless says that e makes a value that holds no memory, such as None. A
// view of it is as good as the value.
func memoryless(e *core.Expr) bool {
	return e.Kind == core.Make && !slices.ContainsFunc(e.Args, func(a *core.Expr) bool { return a.Type.Elem != nil || a.Type.Kind == core.Named && !memoryless(a) })
}

// fit requires a value to have the wanted type, or to be a number that can be
// stored as one.
func (c *checker) fit(e *core.Expr, want *core.Type) *core.Expr {
	e = peeked(e, want)
	if want == nil || core.Same(e.Type, want) || want.Kind == core.I64 && e.Type.Narrow() > 0 || e.Type.Narrow() > 0 && e.Type.Narrow() < want.Unsigned() {
		return e
	}
	if x := c.given(e, want, true); x != nil {
		return x
	}
	if x := c.asBytes(e, want, true); x != nil {
		return x
	}
	if want.IsInt() && e.Type.IsInt() {
		return &core.Expr{Kind: core.Fit, Pos: e.Pos, Type: want, Args: []*core.Expr{e}}
	}
	if e.Type.Kind == core.Lent && core.Same(e.Type.Elem, want) || e.Type.Kind == core.Slice && want.Kind == core.Vec && core.Same(e.Type.Elem, want.Elem) {
		if c.copies && c.clones(want, map[string]bool{}) == nil {
			return c.copyOf(behind(e))
		}
		core.Fail(e.Pos, "type", "expected %s, found a view of one; write %s to copy the value", want, c.cloneOf(e.Pos))
	}
	if all := c.copiesAll(e, want); all != nil {
		return all
	}
	c.wantsViews(e.Pos, e.Type, want)
	core.Fail(e.Pos, "type", "expected %s, found %s", want, e.Type)
	return nil
}

// wraps checks what is computed modulo 2^64, as (a + b) % 2^64 is, and the
// upper half of a product, a * b // 2^64 or a * b >> 64. No part of it has to
// fit in a word.
func (c *checker) wraps(e *core.Expr) bool {
	x, by := e.Args[0], e.Args[1]
	c.named(by, true)
	if by.Kind != core.Num || by.Type != nil {
		return false
	}
	whole := new(big.Int).Lsh(big.NewInt(1), 64)
	switch {
	case e.Kind == core.Shr && by.Num.Cmp(big.NewInt(64)) == 0:
		e.Kind = core.Div
		e.Args[1] = &core.Expr{Kind: core.Num, Pos: by.Pos, Num: whole}
	case e.Kind != core.Div && e.Kind != core.Mod || e.Name == "/" || by.Num.Cmp(whole) != 0:
		return false
	}
	if e.Kind == core.Div {
		if x.Kind != core.Mul {
			core.Fail(e.Pos, "type", "only a product of two words has more than 64 bits, as in a * b // 0x10000000000000000")
		}
		x.Args[0], x.Args[1] = c.value(x.Args[0], long), c.value(x.Args[1], long)
		x.Type, x.Wraps = long, true
	} else {
		e.Args[0] = c.wrapped(x)
	}
	e.Args[1].Type, e.Args[1].Wraps = long, true
	e.Type, e.Wraps = long, true
	return true
}

func (c *checker) wrapped(e *core.Expr) *core.Expr {
	c.named(e, true)
	switch e.Kind {
	case core.Num:
	case core.Add, core.Sub, core.Mul, core.Neg:
		for i, a := range e.Args {
			e.Args[i] = c.wrapped(a)
		}
	case core.Shl:
		e.Type = long
		e.Args[0], e.Args[1] = c.wrapped(e.Args[0]), c.value(e.Args[1], word64)
		c.shifted(e, true)
	default:
		return c.value(e, long)
	}
	e.Type, e.Wraps = long, true
	return e
}

func arity(e *core.Expr, n int) {
	if len(e.Args) != n {
		core.Fail(e.Pos, "type", "expected %d arguments, found %d", n, len(e.Args))
	}
}

// look checks an expression that is only read, so nothing moves.
func (c *checker) look(e *core.Expr) *core.Expr {
	if c.passing(e); c.fleeting(e) {
		return e
	}
	if e.Kind == core.Var && e.Move { // a chain ended with it, and whoever reads it has to free it
		held := *e
		return behind(c.hoist(&held))
	}
	return c.lookAs(e, nil)
}

// passing checks the call that a chain of fields begins with, or that is all of
// e, and leaves its result where it is if nothing has to free it or can look
// into it. Such a call may stand where it runs again or not at all.
func (c *checker) passing(e *core.Expr) {
	root := e
	for root.Type == nil && (root.Kind == core.Field || root.Kind == core.Index) {
		root = root.Args[0]
	}
	_, method := operator(root) // it may turn out to be a call
	if root.Type != nil || root.Kind != core.Call && root.Kind != core.Method && method == "" {
		return
	}
	v := c.value(root, nil)
	if v != root {
		*root = *v
	}
	if root != e && !c.fleeting(root) {
		held := *root
		*root = *c.hoist(&held)
	}
}

// fleeting says that e is the result of a call that lives in registers alone.
func (c *checker) fleeting(e *core.Expr) bool {
	return (e.Kind == core.Call || e.Kind == core.Make) && e.Type != nil && e.Type.Kind == core.Named && !c.prog.Owns(e.Type) && !c.prog.Views(e.Type)
}

func (c *checker) lookAs(e *core.Expr, want *core.Type) *core.Expr {
	c.named(e, true)
	switch e.Kind {
	case core.Var, core.Field, core.Index:
		return c.place(e)
	case core.Shown:
		return e // it was found to be a place already
	}
	if isString(want) && c.wording(e, true) && !joins(e) { // a view does, so nothing is copied
		want = c.beheld(want)
	}
	c.looks = true
	e = c.value(e, want)
	if c.prog.Owns(e.Type) || e.Type.Kind == core.Named || e.Type.Kind == core.Lent {
		return behind(c.hoist(e))
	}
	return e
}

func (c *checker) test(e *core.Expr) {
	e.Variant, e.Type = c.variant(e.Pos, e.Args[0].Type, e.Name), boolean
}

// builtins are the methods that values have by themselves.
var builtins = map[string]bool{"push": true, "pop": true, "append": true, "clear": true, "truncate": true, "reserve": true, "clone": true, "replace": true, "swap": true, core.Turned: true, core.Taken: true}

// everyValue has the methods that values of all types have, and how many
// arguments these take, the value itself among them.
var everyValue = map[string]int{"clone": 1, "replace": 2}

// commonly says that e is a call of one of these.
func commonly(e *core.Expr) bool { return everyValue[e.Name] == len(e.Args) }

// unknown says that the code at hand has a type parameter in the place of t.
func (c *checker) unknown(t *core.Type) bool {
	return t.Given && slices.ContainsFunc(slices.Collect(maps.Values(c.at.args)), func(a *core.Type) bool { return core.Same(a, t) })
}

// former has methods that values had once.
var former = map[string]string{"cut": "; truncate leaves the first elements of a list", "own": "; clone gives a value of its own", "twin": "; clone gives the same end for another owner"}

// execMethod turns a method call in code that runs into a call or a builtin. A value of
// type want is to come from it, or of any type if that is nil.
func (c *checker) execMethod(e *core.Expr, want *core.Type) {
	r, fresh := c.methodOn(e, want)
	c.goesOn(e, r, fresh)
}

// methodOn does so, and gives what the method is called on, and the name of that if it is a
// value that nobody owns yet.
func (c *checker) methodOn(e *core.Expr, want *core.Type) (r *core.Expr, fresh *binding) {
	if name, given, ok := c.method(e); ok {
		e.Kind, e.Name, e.Targs, e.Args = core.Call, name, given, e.Args[1:]
		return r, fresh
	}
	r = e.Args[0]
	if t := c.at.args[r.Name]; t != nil && r.Kind == core.Var && c.scope[r.Name] == nil {
		c.ofType(e, t)
		return r, fresh
	}
	if k := r.Kind; k == core.Var || k == core.Field || k == core.Index {
		c.named(r, true)
	}
	if k := r.Kind; k == core.Var || k == core.Field || k == core.Index {
		r = c.place(r)
	} else if e.Name == "clone" {
		r = c.look(r)
	} else if r = c.value(r, c.begins(e, want)); r.Type.Kind != core.Slice {
		r = c.hoist(r)
		if fresh = c.byID(r.Name); r.Type.Kind == core.Lent {
			fresh = nil
		}
		r = behind(r)
	}
	t := r.Type
	if !commonly(e) && c.functionField(t, e.Name, true) {
		f := node(core.Field, e.Pos, r)
		f.Name, e.Name = e.Name, applies
		c.field(f, true)
		r, t = f, f.Type
	}
	c.calledHere(e, t)
	e.Args[0] = r
	if t.Kind == core.Coroutine || t.IsEnd() || t.Kind == core.Atomic {
		unnamed(e)
	}
	if t.Kind == core.Coroutine && e.Name != "replace" {
		c.wait(e)
		return r, fresh
	}
	if t.IsEnd() && e.Name != "replace" {
		c.talk(e)
		return r, fresh
	}
	if t.Kind == core.Atomic && e.Name != "replace" {
		c.publish(e)
		return r, fresh
	}
	if name := c.atHome(e, t, true); name != "" {
		d := c.fns[name]
		ordered(e, c.asks(d))
		f := c.fn(d, c.solve(e, d.decl, c.targs(e, true), d.Params, e.Args, d.Result, want, true))
		c.callOn(e, r, f)
		return r, fresh
	}
	if of, args := c.ownerOf(t, e.Name, true); !commonly(e) && (t.Kind == core.Named || c.awayFromHome(of+"."+e.Name)) {
		var f *core.Fn
		if t.Kind != core.Named {
			if d := c.fns[of+"."+e.Name]; !d.Proof {
				f = c.fn(d, args)
			}
		} else if c.prog.Type(t.Name).Opaque {
			if f = c.promisedFn(t, e.Name); f != nil && f.Proof {
				core.Fail(e.Pos, "ghost", "%s is a law, so only proof can use it", e.Name)
			}
		} else if d := c.methodOf(c.made[t.Name].of, e.Name); d != nil && !d.Proof {
			ordered(e, c.asks(d))
			f = c.fn(d, c.solve(e, d.decl, c.targs(e, true), d.Params, e.Args, d.Result, want, true))
		}
		if f != nil {
			c.offered(e.Pos, t, e.Name, true)
			if len(f.Params) == 0 || f.Params[0].Name != "self" {
				core.Fail(e.Pos, "type", "%s has no self; call it as %s.%s(...)", f.Name, f.Self, e.Name)
			}
			c.callOn(e, r, f)
			return r, fresh
		}
	}
	if !commonly(e) {
		c.noText(e, t)
	}
	if word := c.takesIt(e, t); word != "" && !builtins[e.Name] {
		c.joinsViews(e, t, word)
	}
	if !builtins[e.Name] {
		core.Fail(e.Pos, "unknown-name", "%s has no method %s%s%s", t, e.Name, former[e.Name], c.nowOf(t, e.Name)+c.behind(e))
	}
	unnamed(e)
	e.Kind = core.Builtin
	return r, fresh
}

// begins gives the type of numbers that a list written out ahead of a method has because
// of what is wanted, if the method makes a list of what it is given: [0].repeat(n) as a
// List[u64] begins with one. Otherwise it gives nil.
func (c *checker) begins(e *core.Expr, want *core.Type) *core.Type {
	if want == nil || want.Kind != core.Vec || !want.Elem.IsInt() || !startsByHand(e.Args[0]) {
		return nil
	}
	m, _ := c.atHomeOf(listWord, e.Name)
	if m == nil {
		return nil
	}
	if d := c.fns[m.full(e.Name)]; d == nil || len(d.Params) == 0 || d.Result == nil || !core.Same(d.Params[0].Type, d.Result) {
		return nil
	}
	return want
}

// startsByHand says that e is a list written out, or what methods make of one.
func startsByHand(e *core.Expr) bool {
	for e.Kind == core.Method && len(e.Args) > 0 {
		e = e.Args[0]
	}
	return e.Type == nil && handmade(e)
}

// goesOn lets a method that changes a value stand within an expression if nobody owns the
// value yet: people.filter(f).sortBy(g).map(h) is
//
//	held = people.filter(f)
//	held.sortBy(g)
//	held.map(h)
//
// as it reads in promises, where sortBy gives the list in its order. What stands there for
// the verifier is these statements, and no more is known of the value than of a name that a
// program gives it. A value that somebody owns would change behind their back, so there the
// method still stands alone.
func (c *checker) goesOn(e, r *core.Expr, fresh *binding) {
	if fresh == nil || r.Kind != core.Var {
		return
	}
	switch e.Kind {
	case core.Call:
		if f := c.prog.Fn(e.Name); f == nil || len(f.Params) == 0 || f.Params[0].Mode != core.MutRef || f.Result.Kind != core.Unit {
			return
		}
	case core.Builtin:
		if !builtins[e.Name] || commonly(e) || e.Name == "pop" {
			return
		}
	default:
		return
	}
	change := *e
	fresh.mut = true
	s := &core.Stmt{Kind: core.Do, Pos: e.Pos, Expr: &change}
	c.stmt(s)
	fresh.mut = false
	c.hoisted = append(c.hoisted, s)
	*e = core.Expr{Kind: core.Var, Pos: e.Pos, Name: r.Name}
}

// callOn makes the call of a method that e is one of the function f, which takes r first.
func (c *checker) callOn(e, r *core.Expr, f *core.Fn) {
	switch f.Params[0].Mode {
	case core.MutRef:
		if r.Kind == core.Var && strings.HasPrefix(r.Name, ".held") {
			if c.changed == nil {
				c.changed = map[string]bool{}
			}
			c.changed[r.Name] = true
		}
		if k := r.Kind; k != core.Var && k != core.Field && k != core.Index && k != core.Shown {
			core.Fail(e.Pos, "immutable", "%s changes what it is called on, and this is only a view of what somebody owns; clone it first, as in x.clone().%s(...)", e.Name, e.Name)
		}
		if root := core.Root(r); f.Result.Kind == core.Unit && root.Kind == core.Var && root.Name != "self" {
			if b := c.byID(root.Name); !b.mut && !b.ghost && !strings.HasPrefix(root.Name, ".") {
				core.Fail(e.Pos, "immutable", "%s is not declared mut%s", root.Name, changesIt(e.Name))
			}
		}
		e.Args[0] = &core.Expr{Kind: core.Borrow, Pos: r.Pos, Mut: true, Args: []*core.Expr{r}}
	case core.Own:
		c.moves(r) // it was checked as a place, which does not move it
	}
	e.Kind, e.Name, e.Index = core.Call, f.Name, resolved
}

// changesIt says what to write where a method was meant to give a new value.
func changesIt(name string) string {
	return fmt.Sprintf("; %s changes what it is called on and gives nothing, and x.clone().%s(...) gives a changed copy", name, name)
}

// noValue ends the message that a call gives none, if it changes what it is called on.
func (c *checker) noValue(e *core.Expr) string {
	if e.Kind != core.Call || len(e.Args) == 0 || e.Args[0].Kind != core.Borrow {
		return ""
	}
	of, _, _ := strings.Cut(e.Name, "[")
	if f := c.prog.Fn(e.Name); f == nil || len(f.Params) == 0 || f.Params[0].Mode != core.MutRef {
		return ""
	}
	if _, name, ok := cutLast(of); ok {
		return changesIt(name)
	}
	return ""
}

// ofType resolves T.name(...), where T is a type parameter: a function that
// the interface of T has and that takes no self.
func (c *checker) ofType(e *core.Expr, t *core.Type) {
	var f *core.Fn
	if t.Kind == core.Named && c.prog.Type(t.Name).Opaque {
		f = c.promisedFn(t, e.Name)
	} else if m := c.made[t.Name]; t.Kind == core.Named && m.of != nil {
		if d := c.methodOf(m.of, e.Name); d != nil {
			f = c.fn(d, m.args)
		}
	} else if of, args := c.ownerOf(t, e.Name, true); c.fns[of+"."+e.Name] != nil {
		f = c.fn(c.fns[of+"."+e.Name], args)
	}
	if f == nil || f.Proof || len(f.Params) > 0 && f.Params[0].Name == "self" {
		core.Fail(e.Pos, "unknown-name", "%s has no fn %s to call without a value%s", e.Args[0].Name, e.Name, c.nowOf(t, e.Name))
	}
	e.Kind, e.Name, e.Index, e.Args = core.Call, f.Name, resolved, e.Args[1:]
}

// called finds the function that a call names and settles its type arguments.
func (c *checker) runs(e *core.Expr, want *core.Type) *core.Fn {
	if e.Index == resolved {
		return c.prog.Fn(e.Name)
	}
	c.here = e.Pos
	t := c.fns[c.absolute(e.Name)]
	if of, short, ok := cutLast(c.absolute(e.Name)); ok && c.fns[of+stored+"."+short] != nil {
		t = c.fns[of+stored+"."+short]
	}
	if t == nil || t.Proof {
		if c.defs[c.absolute(e.Name)] != nil {
			core.Fail(e.Pos, "unknown-name", "%s says what a value is, but nothing makes it when the program runs; it needs an impl", e.Name)
		}
		if t != nil && t.implements == nil {
			core.Fail(e.Pos, "not-executable", "%s is a lemma, which only a proof can call: write it in a block that begins with proof:", e.Name)
		} else if t != nil {
			core.Fail(e.Pos, "not-executable", "%s is a law, which only a proof can call: write it in a block that begins with proof:", e.Name)
		}
		core.Fail(e.Pos, "unknown-name", "there is no fn named %s%s", e.Name, c.nowOfCall(e)+languageNow(e.Name))
	}
	if e.Index != spelled {
		c.callable(t.mod, t.Name)
	}
	ordered(e, c.asks(t))
	return c.fn(t, c.solve(e, t.decl, c.targs(e, true), t.Params, e.Args, t.Result, want, true))
}

func (c *checker) call(e *core.Expr, want *core.Type, top bool) {
	f := c.runs(e, want)
	if f.Private && c.owner != f.Self {
		core.Fail(e.Pos, "private", "%s is private", f.Name)
	}
	e.Name = f.Name
	c.called = append(c.called, f.Name)
	ordered(e, f.Params)
	arity(e, len(f.Params))
	for i, p := range f.Params {
		a := e.Args[i]
		if p.Mode != core.MutRef && a.Kind == core.Borrow && a.Type == nil {
			core.Fail(a.Pos, "reference", "%s does not change %s, so the argument has no mut", f.Name, p.Name)
		}
		switch {
		case p.Ghost:
			e.Args[i] = c.ghost(a, p.Type)
		case p.Mode == core.Own:
			e.Args[i] = c.value(a, p.Type)
		case p.Mode == core.Ref:
			e.Args[i] = c.lend(a, p.Type)
		default:
			if a.Kind != core.Borrow || !a.Mut {
				core.Fail(a.Pos, "reference", "%s changes %s, so write mut before the argument", f.Name, p.Name)
			}
			c.borrow(a, p.Type)
			if !top {
				core.Fail(e.Pos, "nested-call", "a call that changes an argument stands alone, as in x = %s(...)", f.Name)
			}
		}
	}
	for i, p := range f.Params {
		if p.Mode != core.Own {
			c.alive(e.Args[i])
		}
	}
	e.Type = f.Result
}

func mentions(e *core.Expr, name string) bool {
	return e.Kind == core.Var && e.Name == name || slices.ContainsFunc(e.Args, func(a *core.Expr) bool { return mentions(a, name) })
}

// lend checks an argument that a call only reads.
func (c *checker) lend(a *core.Expr, want *core.Type) *core.Expr {
	if a.Kind == core.Borrow && a.Type != nil {
		return a // an operator did so already
	}
	if want.Kind == core.Lent {
		return c.value(a, want)
	}
	if want.Kind == core.Slice {
		if a.Kind == core.ListOf {
			a = c.value(a, &core.Type{Kind: core.Vec, Elem: want.Elem})
			if a.Table() {
				a.Type = want
				return a
			}
			a = c.hoist(a)
			return c.value(&core.Expr{Kind: core.Var, Pos: a.Pos, Name: a.Name}, want)
		}
		if a.Type == nil {
			c.named(a, true)
		}
		if views := c.asViews(a, want); views != nil {
			return views
		}
		if a.Kind == core.Var || a.Kind == core.Field || a.Kind == core.Index || a.Kind == core.Text {
			return c.value(a, want)
		}
		if a.Kind == core.Each && a.Type == nil && c.prog.Views(want.Elem) && c.copies {
			a = c.hoist(c.value(a, nil))
			return c.lend(&core.Expr{Kind: core.Var, Pos: a.Pos, Name: a.Name}, want)
		}
		var as *core.Type
		if a.Kind == core.Each && c.prog.Views(want.Elem) {
			as = &core.Type{Kind: core.Vec, Elem: want.Elem}
		}
		if isBytes(want) && c.wording(a, true) {
			if as = ownBytes; !formats(a) {
				as = want
			}
		}
		if a = c.value(a, as); a.Type.Kind == core.Vec {
			a = c.hoist(a)
			return c.lend(&core.Expr{Kind: core.Var, Pos: a.Pos, Name: a.Name}, want)
		}
		return c.fit(a, want)
	}
	if a.Type == nil && c.functional(want) {
		if c.eta(a, len(c.function(want).takes)); a.Kind == core.Lambda {
			a = c.hoist(c.value(a, want))
		}
	}
	a = c.lookAs(a, want)
	if m := c.mixes[want.Name]; want.Kind == core.Named && m != nil && c.fulfils(a.Type, m.of) {
		core.Fail(a.Pos, "type", "this lends a %s where a %s is wanted, and only a value of its own can become one; give it a name first, as in x: %s = ...", a.Type, want, want)
	}
	if !core.Same(a.Type, want) {
		core.Fail(a.Pos, "type", "expected %s, found %s", want, a.Type)
	}
	return &core.Expr{Kind: core.Borrow, Pos: a.Pos, Type: want, Args: []*core.Expr{a}}
}

// listOfViews is the function of the library that makes a list of views.
const listOfViews = "List.views"

// asViews lends a list of values where a list of views of them is wanted, which has other words
// in memory. List.views makes that ahead of the statement.
func (c *checker) asViews(a *core.Expr, want *core.Type) *core.Expr {
	if !want.Elem.IsView() || a.Kind != core.Var && a.Kind != core.Field && a.Kind != core.Index {
		return nil
	}
	of := behind(c.spot(a))
	t := of.Type
	if !t.IsSeq() || t.Elem.IsView() || !core.Same(viewed(t.Elem), want.Elem) {
		return nil
	}
	f := c.fn(c.fns[listOfViews], []*core.Type{t.Elem})
	from := &core.Expr{Kind: core.Borrow, Pos: a.Pos, Type: &core.Type{Kind: core.Slice, Elem: t.Elem}, Args: []*core.Expr{of}}
	if t.Kind == core.Slice {
		from = of
	}
	c.alive(from)
	c.called = append(c.called, f.Name)
	made := c.hoist(&core.Expr{Kind: core.Call, Pos: a.Pos, Name: f.Name, Index: resolved, Type: f.Result, Args: []*core.Expr{from}})
	return &core.Expr{Kind: core.Borrow, Pos: a.Pos, Type: want, Args: []*core.Expr{made}}
}

// viewed is the type of a view of one value of type t.
func viewed(t *core.Type) *core.Type {
	if t.Kind == core.Vec {
		return &core.Type{Kind: core.Slice, Elem: t.Elem}
	}
	return &core.Type{Kind: core.Lent, Elem: t}
}

// borrow checks mut place against a parameter type.
func (c *checker) borrow(a *core.Expr, want *core.Type) {
	a.Args[0] = c.spot(a.Args[0])
	t := a.Args[0].Type
	a.Type = t
	if want != nil {
		ok := core.Same(t, want) || want.Kind == core.Slice && t.Kind == core.Vec && core.Same(t.Elem, want.Elem)
		if !ok {
			c.changes(a.Args[0]) // that it cannot change says more than its type
			core.Fail(a.Pos, "type", "expected %s, found %s", want, t)
		}
		a.Type = want
	}
	c.changes(a.Args[0])
}

// builtin checks an operation on Args[0], which it wraps in a Borrow.
func (c *checker) builtin(e *core.Expr, top bool) {
	r := e.Args[0]
	t := r.Type
	if e.Name == waits {
		e.Type = t.Elem
		return
	}
	if e.Name == results && t.Kind == core.Coroutine {
		c.asked(e, t.Elem)
		return
	}
	if e.Type != nil {
		return // talk has checked it
	}
	mut := e.Name != "clone"
	if mut && !top {
		core.Fail(e.Pos, "nested-call", "%s stands alone, as in x = v.%s(...)", e.Name, e.Name)
	}
	if mut {
		e.Args[0] = &core.Expr{Kind: core.Borrow, Pos: r.Pos, Mut: true, Args: []*core.Expr{r}}
		if core.Root(r) == nil {
			core.Fail(e.Pos, "type", "%s changes a variable, a field or an element", e.Name)
		}
		c.borrow(e.Args[0], nil)
		if e.Name == "swap" {
			if !t.IsSeq() {
				core.Fail(e.Pos, "type", "swap changes two elements of a sequence, found %s", t)
			}
		} else if e.Name != "replace" && t.Kind != core.Vec {
			core.Fail(e.Pos, "type", "%s changes the length, so it needs a sequence of its own, found %s", e.Name, t)
		}
	} else {
		e.Args[0] = &core.Expr{Kind: core.Borrow, Pos: r.Pos, Type: t, Args: []*core.Expr{r}}
	}
	args := 1
	e.Type = nothing
	switch e.Name {
	case "push", "append", "truncate", "reserve", "replace", core.Taken:
		args = 2
	case "swap":
		args = 3
	}
	if len(e.Args) != args {
		core.Fail(e.Pos, "type", "%s takes %d arguments, found %d", e.Name, args-1, len(e.Args)-1)
	}
	switch e.Name {
	case "push":
		e.Args[1] = c.value(e.Args[1], t.Elem)
	case "append":
		still(e.Pos, t)
		c.single(e.Pos, t.Elem, "copied")
		c.needsClone(e.Pos, t.Elem, "copied")
		if a := e.Args[1]; a.Kind == core.ListOf && len(a.Args) > 0 {
			// The elements go straight to their places.
			e.Args[1] = c.value(a, &core.Type{Kind: core.Vec, Elem: t.Elem})
		} else {
			e.Args[1] = c.lend(a, &core.Type{Kind: core.Slice, Elem: t.Elem})
		}
	case "truncate", "reserve":
		e.Args[1] = c.value(e.Args[1], word64)
	case "swap":
		e.Args[1], e.Args[2] = c.value(e.Args[1], word64), c.value(e.Args[2], word64)
	case "pop":
		e.Type = t.Elem
	case core.Taken:
		e.Type, e.Args[1] = t.Elem, c.value(e.Args[1], word64)
	case "replace":
		if t.Kind == core.Slice && c.byID(core.Root(r).Name).mode == core.MutRef {
			core.Fail(e.Pos, "reference", "a mut view cannot be replaced")
		}
		e.Type = t
		e.Args[1] = c.value(e.Args[1], t)
	case "clone":
		still(e.Pos, t)
		c.single(e.Pos, t, "copied")
		c.needsClone(e.Pos, t, "copied")
		// What a view shows is copied to a list. For a T of generic code, the copy
		// is a T, also where that is a view.
		if e.Type = t; t.Kind == core.Slice && !c.unknown(t) {
			e.Type = &core.Type{Kind: core.Vec, Elem: t.Elem}
		}
		if r.Kind == core.Shown && c.unknown(r.Args[0].Type) {
			e.Type = r.Args[0].Type
			e.Args[0] = &core.Expr{Kind: core.Borrow, Pos: r.Pos, Type: e.Type, Args: r.Args}
		}
	}
	c.alive(r)
}
